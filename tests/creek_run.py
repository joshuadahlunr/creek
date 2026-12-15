#!/usr/bin/env python3
"""End-to-end test runner for `bin/creek` executing standalone fixture files under `tests/`.

Discovers and runs:
	- `tests/c23/*.c`: single-file ISO C23 native ELF execution and host-CC parity tests.
	- `tests/creek/*.ck`: single-file Creek extension native ELF execution tests.
	- `tests/negative/*.{c,ck}`: expected compile-time diagnostic tests.
	- Multi-file suites in `tests/c23/headers/`, `tests/c23/multi_tu/`, `tests/c23/abi/`, and `tests/c23/cli/`.

Usage:
	python3 tests/creek_run.py
	python3 tests/creek_run.py --filter expr_loops
"""

import argparse
import os
import pathlib
import shlex
import shutil
import subprocess
import sys
import tempfile


ROOT = pathlib.Path(__file__).resolve().parent.parent
TESTS_DIR = ROOT / "tests"
CREEK = ROOT / "bin" / ("creek.exe" if os.name == "nt" else "creek")


def run_checked(command, cwd, description):
	"""Runs `command` in `cwd`, raising `RuntimeError` with stdout/stderr on non-zero exit."""
	completed = subprocess.run(
		command,
		cwd=cwd,
		stdout=subprocess.PIPE,
		stderr=subprocess.PIPE,
		text=True,
		timeout=180,
	)
	if completed.returncode != 0:
		raise RuntimeError(
			f"{description} failed (exit {completed.returncode})\n"
			f"cmd: {' '.join(str(part) for part in command)}\n"
			f"stdout:\n{completed.stdout}\n"
			f"stderr:\n{completed.stderr}"
		)
	return completed


def find_c_compiler():
	"""Returns the host C compiler path (`cc`, `gcc`, or `clang`), or `None` if absent."""
	for candidate in ("cc", "gcc", "clang"):
		found = shutil.which(candidate)
		if found is not None:
			return found
	return None


def parse_directives(source_path):
	"""Reads leading `// key: value` test metadata directives from `source_path`."""
	directives = {"expect": [], "error": [], "parity": None, "flags": [], "hdet": False}
	for raw_line in source_path.read_text(encoding="utf-8").splitlines():
		stripped = raw_line.strip()
		if not stripped.startswith("//"):
			break
		body = stripped[2:].strip()
		if body.startswith("expect:"):
			directives["expect"].append(body[len("expect:"):].strip())
		elif body.startswith("error:"):
			directives["error"].append(body[len("error:"):].strip())
		elif body.startswith("parity:"):
			directives["parity"] = body[len("parity:"):].strip()
		elif body.startswith("flags:"):
			directives["flags"].extend(shlex.split(body[len("flags:"):].strip()))
		elif body.startswith("hdet:"):
			directives["hdet"] = body[len("hdet:"):].strip().lower() in ("1", "true", "yes")
	return directives


def parse_header_stats(stderr_text):
	"""Parses `creek-header-stats:` key-value counters from compiler stderr."""
	for line in stderr_text.splitlines():
		if line.startswith("creek-header-stats:"):
			stats = {}
			for token in line.split()[1:]:
				key, value = token.split("=", 1)
				stats[key] = int(value)
			return stats
	raise RuntimeError(f"missing creek-header-stats line in stderr: {stderr_text!r}")


def run_single_file_case(source_path, work_dir, cache_dir):
	"""Compiles and runs a standalone `.c` or `.ck` fixture, checking `expect:` and optional `parity:` directives."""
	directives = parse_directives(source_path)
	stem = source_path.stem
	binary_path = work_dir / f"{source_path.parent.name}_{stem}"
	command = [
		str(CREEK),
		"--module-root", str(cache_dir),
		"-I", str(source_path.parent),
		*directives["flags"],
		str(source_path),
		"-o", str(binary_path),
	]
	run_checked(command, source_path.parent, f"compile {source_path.name}")
	output = run_checked([str(binary_path)], work_dir, f"run {source_path.name}").stdout
	if directives["expect"]:
		expected = "\n".join(directives["expect"]) + "\n"
		if output != expected:
			raise RuntimeError(f"{source_path.name} output mismatch:\n  expected: {expected!r}\n  got:      {output!r}")

	if directives["hdet"]:
		for host in ("jit", "mizu"):
			host_bin = work_dir / f"{source_path.parent.name}_{stem}_{host}"
			host_cmd = [
				str(CREEK),
				"--module-root", str(cache_dir),
				f"--comptime-host={host}",
				"-I", str(source_path.parent),
				*directives["flags"],
				str(source_path),
				"-o", str(host_bin),
			]
			run_checked(host_cmd, source_path.parent, f"compile {source_path.name} ({host})")
			host_out = run_checked([str(host_bin)], work_dir, f"run {source_path.name} ({host})").stdout
			if host_out != output:
				raise RuntimeError(
					f"{source_path.name} H-Det mismatch ({host} vs default):\n  default: {output!r}\n  {host}: {host_out!r}"
				)

	parity_std = directives["parity"]
	if parity_std is not None:
		cc = find_c_compiler()
		if cc is not None:
			ref_binary = work_dir / f"{source_path.parent.name}_{stem}_ref"
			run_checked(
				[cc, f"-std={parity_std}", "-O2", "-Wall", "-Wextra", "-I", str(source_path.parent), str(source_path), "-o", str(ref_binary)],
				source_path.parent,
				f"compile {source_path.name} with {cc}",
			)
			ref_output = run_checked([str(ref_binary)], work_dir, f"run {source_path.name} reference").stdout
			if ref_output != output:
				raise RuntimeError(f"{source_path.name} host CC parity mismatch:\n  creek: {output!r}\n  cc:    {ref_output!r}")


def run_negative_case(source_path, work_dir):
	"""Runs `creek --emit-doir` on a negative fixture and checks non-zero exit plus every `error:` substring."""
	directives = parse_directives(source_path)
	if not directives["error"]:
		raise RuntimeError(f"negative fixture {source_path.name} has no `// error:` directive")
	command = [str(CREEK), "--emit-doir", *directives["flags"], str(source_path)]
	completed = subprocess.run(command, cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=60)
	if completed.returncode == 0:
		raise RuntimeError(f"negative fixture {source_path.name} unexpectedly succeeded")
	for needle in directives["error"]:
		if needle not in completed.stderr:
			raise RuntimeError(
				f"negative fixture {source_path.name} stderr missing {needle!r}:\n{completed.stderr}"
			)


def test_header_promotion_and_fallback(work_dir, cache_dir):
	"""Verifies opportunistic header-to-DOIR-module promotion, Tier 1 constant export, and `--no-header-modules` parity."""
	headers_dir = TESTS_DIR / "c23" / "headers"
	source_path = headers_dir / "headers_case.c"
	doir_promoted = run_checked(
		[str(CREEK), "--emit-doir", "-I", str(headers_dir), str(source_path)],
		work_dir,
		"emit-doir with header promotion",
	).stdout
	if "creek_mod_stdio_h_" not in doir_promoted or "creek_mod_user_math_h_" not in doir_promoted:
		raise RuntimeError("expected promoted `creek_mod_stdio_h_*` and `creek_mod_user_math_h_*` namespaces in DOIR")
	if "export USER_MAGIC" not in doir_promoted or "export EOF" not in doir_promoted:
		raise RuntimeError("expected promoted Tier 1 constants `USER_MAGIC` and `EOF` in DOIR")

	doir_textual = run_checked(
		[str(CREEK), "--emit-doir", "--no-header-modules", "-I", str(headers_dir), str(source_path)],
		work_dir,
		"emit-doir with --no-header-modules",
	).stdout
	if "creek_mod_" in doir_textual:
		raise RuntimeError("unexpected `creek_mod_` namespace when `--no-header-modules` is set")

	bin_promoted = work_dir / "headers_promoted"
	bin_textual = work_dir / "headers_textual"
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), "-I", str(headers_dir), str(source_path), "-o", str(bin_promoted)],
		work_dir,
		"compile headers_case promoted",
	)
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), "--no-header-modules", "-I", str(headers_dir), str(source_path), "-o", str(bin_textual)],
		work_dir,
		"compile headers_case textual",
	)
	out_promoted = run_checked([str(bin_promoted)], work_dir, "run headers_case promoted").stdout
	out_textual = run_checked([str(bin_textual)], work_dir, "run headers_case textual").stdout
	expected = "promoted=2461 eof=-1\n"
	if out_promoted != expected or out_textual != expected:
		raise RuntimeError(f"header promotion parity mismatch: promoted={out_promoted!r}, textual={out_textual!r}")


def test_tier34_macro_promotion(work_dir, cache_dir):
	"""Tests Tier 1-4 automatic macro promotion in emitted DOIR and native ELF execution."""
	headers_dir = TESTS_DIR / "c23" / "headers"
	source_path = headers_dir / "tier34_macros.c"
	bin_path = work_dir / "tier34_macros"
	ir_text = run_checked(
		[str(CREEK), "--emit-doir", "-I", str(headers_dir), str(source_path)],
		work_dir,
		"emit DOIR for Tier 3/4 macro promotion",
	).stdout
	for expected_export in (
		"export SCALE :",
		"export MY_U32 :",
		"export MAKE_U64 :",
		"export SQUARE :",
		"export MAX2 :",
		"export CLAMP :",
		"export SIZEOF_T :",
		"export ALIGNOF_T :",
		"export UINT64_C :",
		"export errno :",
	):
		if expected_export not in ir_text:
			raise RuntimeError(f"missing promoted DOIR export `{expected_export}`")

	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), "-I", str(headers_dir), str(source_path), "-o", str(bin_path)],
		work_dir,
		"compile tier34_macros",
	)
	output = run_checked([str(bin_path)], work_dir, "run tier34_macros").stdout
	expected = "a=36 b=25 c=100 u=50 sz=8 al=8 e=22\n"
	if output != expected:
		raise RuntimeError(f"tier34_macros mismatch: got {output!r}, expected {expected!r}")


def test_disk_header_cache_and_invalidation(work_dir):
	"""Tests cross-invocation `.creekhdr` cache reuse, `-c` reuse, `-D` invalidation, and transitive header edit invalidation."""
	src_dir = work_dir / "disk_headers_copy"
	shutil.copytree(TESTS_DIR / "c23" / "headers", src_dir)
	disk_root = work_dir / "hdr_disk_cache"
	disk_root.mkdir(parents=True, exist_ok=True)
	leaf_hdr = src_dir / "leaf_cfg.h"
	app_src = src_dir / "disk_app.c"
	obj_src = src_dir / "disk_obj.c"

	app1 = work_dir / "disk_app1"
	cold = run_checked([str(CREEK), "--module-root", str(disk_root), "--header-stats", str(app_src), "-o", str(app1)], src_dir, "cold disk cache compile")
	cold_stats = parse_header_stats(cold.stderr)
	if cold_stats["promoted"] < 4 or cold_stats["disk_hits"] != 0:
		raise RuntimeError(f"unexpected cold header stats: {cold_stats}")
	if len(list((disk_root / "_creek_headers").glob("*.creekhdr"))) < 4:
		raise RuntimeError("expected >= 4 cached .creekhdr files")
	if run_checked([str(app1)], work_dir, "run disk_app1").stdout != "v=107 e=22\n":
		raise RuntimeError("unexpected disk_app1 output")

	app2 = work_dir / "disk_app2"
	warm = run_checked([str(CREEK), "--module-root", str(disk_root), "--header-stats", str(app_src), "-o", str(app2)], src_dir, "warm disk cache compile")
	warm_stats = parse_header_stats(warm.stderr)
	if warm_stats["promoted"] != 0 or warm_stats["disk_hits"] < 3:
		raise RuntimeError(f"expected warm disk cache hits with 0 promotions, got {warm_stats}")
	if run_checked([str(app2)], work_dir, "run disk_app2").stdout != "v=107 e=22\n":
		raise RuntimeError("unexpected disk_app2 output")

	obj_out = work_dir / "disk_obj.o"
	warm_obj = run_checked([str(CREEK), "-c", "--module-root", str(disk_root), "--header-stats", str(obj_src), "-o", str(obj_out)], src_dir, "warm disk cache -c compile")
	obj_stats = parse_header_stats(warm_obj.stderr)
	if obj_stats["promoted"] != 0 or obj_stats["disk_hits"] < 2:
		raise RuntimeError(f"expected warm -c disk hits, got {obj_stats}")

	app_boost = work_dir / "disk_app_boost"
	boosted = run_checked([str(CREEK), "--module-root", str(disk_root), "--header-stats", "-DBOOST_MODE=1", str(app_src), "-o", str(app_boost)], src_dir, "boost macro invalidation compile")
	boost_stats = parse_header_stats(boosted.stderr)
	if boost_stats["promoted"] < 1 or boost_stats["disk_hits"] < 2:
		raise RuntimeError(f"expected partial invalidation on -DBOOST_MODE=1, got {boost_stats}")
	if run_checked([str(app_boost)], work_dir, "run disk_app_boost").stdout != "v=507 e=22\n":
		raise RuntimeError("unexpected disk_app_boost output")

	leaf_hdr.write_text("#ifndef LEAF_CFG_H\n#define LEAF_CFG_H\n#define LEAF_K 250\n#endif\n", encoding="utf-8")
	app_edited = work_dir / "disk_app_edited"
	edited = run_checked([str(CREEK), "--module-root", str(disk_root), "--header-stats", str(app_src), "-o", str(app_edited)], src_dir, "transitive edit invalidation compile")
	edited_stats = parse_header_stats(edited.stderr)
	if edited_stats["promoted"] < 1 or edited_stats["disk_hits"] < 2:
		raise RuntimeError(f"expected transitive edit invalidation, got {edited_stats}")
	if run_checked([str(app_edited)], work_dir, "run disk_app_edited").stdout != "v=257 e=22\n":
		raise RuntimeError("unexpected disk_app_edited output")


def test_multi_tu_compilation(work_dir, cache_dir):
	"""Compiles and links multiple `.c` translation units in both argument orders with per-TU `static` isolation."""
	multi_dir = TESTS_DIR / "c23" / "multi_tu"
	main_tu = multi_dir / "main_tu.c"
	helper_tu = multi_dir / "helper_tu.c"
	bin_ab = work_dir / "multi_ab"
	bin_ba = work_dir / "multi_ba"
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(main_tu), str(helper_tu), "-o", str(bin_ab)], work_dir, "compile main_tu + helper_tu")
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(helper_tu), str(main_tu), "-o", str(bin_ba)], work_dir, "compile helper_tu + main_tu")
	expected = "m=105 a=90 s=10\n"
	out_ab = run_checked([str(bin_ab)], work_dir, "run multi_ab").stdout
	out_ba = run_checked([str(bin_ba)], work_dir, "run multi_ba").stdout
	if out_ab != expected or out_ba != expected:
		raise RuntimeError(f"multi-TU output mismatch: ab={out_ab!r}, ba={out_ba!r}")


def test_relocatable_object_abi(work_dir, cache_dir):
	"""Compiles `.c` libraries with `-c` and links them against host `cc`, checking basic and wide/complex/variadic SysV ABI parity."""
	abi_dir = TESTS_DIR / "c23" / "abi"
	cc = find_c_compiler()

	math_obj = work_dir / "mathlib.o"
	run_checked([str(CREEK), "--module-root", str(cache_dir), "-c", str(abi_dir / "mathlib.c"), "-o", str(math_obj)], work_dir, "compile mathlib.c to .o")
	if not math_obj.is_file() or math_obj.stat().st_size == 0:
		raise RuntimeError("mathlib.o was not produced")
	if cc is not None:
		linked = work_dir / "linked_host"
		run_checked([cc, str(abi_dir / "host.c"), str(math_obj), "-o", str(linked)], work_dir, "link host.c + mathlib.o")
		if run_checked([str(linked)], work_dir, "run linked_host").stdout != "add=42 fact=720\n":
			raise RuntimeError("linked_host output mismatch")

	wide_obj = work_dir / "parity_abi_lib.o"
	run_checked([str(CREEK), "-c", "--module-root", str(cache_dir), str(abi_dir / "parity_abi_lib.c"), "-o", str(wide_obj)], work_dir, "compile parity_abi_lib.c to .o")
	if cc is not None:
		wide_bin = work_dir / "parity_abi_bin"
		run_checked([cc, "-std=c23", "-O2", "-Wall", "-Wextra", str(abi_dir / "parity_abi_host.c"), str(wide_obj), "-o", str(wide_bin)], work_dir, "link parity_abi with cc")
		wide_out = run_checked([str(wide_bin)], work_dir, "run parity_abi_bin").stdout
		if wide_out != "ptr=77 i128=14 ld=11.25 z=11.0,10.0 va=150\n":
			raise RuntimeError(f"cross-ABI parity mismatch: got {wide_out!r}")


def test_cxx_abi_crosslink(work_dir, cache_dir):
	"""Compiles Creek namespaces, `[[creek::method]]`, `[[creek::cxx_class]]`, and specializations via `-c` under `jit` and `mizu` (`H-Det`) and links directly against host `g++`."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	jit_obj = work_dir / "cxx_lib_jit.o"
	mizu_obj = work_dir / "cxx_lib_mizu.o"
	run_checked(
		[str(CREEK), "-c", "--comptime-host=jit", "--module-root", str(cache_dir), str(cxx_dir / "cxx_lib.ck"), "-o", str(jit_obj)],
		work_dir,
		"compile cxx_lib.ck (jit)",
	)
	run_checked(
		[str(CREEK), "-c", "--comptime-host=mizu", "--module-root", str(cache_dir), str(cxx_dir / "cxx_lib.ck"), "-o", str(mizu_obj)],
		work_dir,
		"compile cxx_lib.ck (mizu)",
	)
	if jit_obj.read_bytes() != mizu_obj.read_bytes():
		raise RuntimeError("cxx_lib.o H-Det mismatch between --comptime-host=jit and --comptime-host=mizu")

	nm = shutil.which("nm")
	if nm is not None:
		syms = run_checked([nm, str(jit_obj)], work_dir, "nm cxx_lib_jit.o").stdout
		for expected_sym in (
			"_ZN4math3addEii",
			"_ZN4math5inner3subEii",
			"_ZN4math7counterE",
			"_ZNK4math4Vec25norm2Ev",
			"_ZN4math4Vec25scaleEd",
			"_ZN4math3dotEPKNS_4Vec2ES2_",
			"_ZNK4math3Box3getEv",
			"_ZN4math7box_sumEPKNS_3BoxES2_",
			"_ZN4math4pickIiEET_S1_S1_",
			"_ZN4math4pickIdEET_S1_S1_",
			"_ZN4math5add_nILi5EEEii",
			"plain_c_api",
			"custom_creek_symbol",
		):
			if expected_sym not in syms:
				raise RuntimeError(f"missing expected C++ ABI symbol {expected_sym!r} in nm output:\n{syms}")

	cxx = shutil.which("g++") or shutil.which("clang++")
	if cxx is not None:
		linked = work_dir / "cxx_abi_host_bin"
		run_checked(
			[cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", str(cxx_dir / "cxx_host.cpp"), str(jit_obj), "-o", str(linked)],
			work_dir,
			"link cxx_host.cpp + cxx_lib_jit.o",
		)
		output = run_checked([str(linked)], work_dir, "run cxx_abi_host_bin").stdout
		expected = "42 42 42 25 100 22 17 42 19 4.5 42 42 1023\n"
		if output != expected:
			raise RuntimeError(f"C++ cross-link output mismatch: got {output!r}, expected {expected!r}")


def test_import_and_emit_doir_module(work_dir, cache_dir):
	"""Exercises `import "mod.doir"`, macro-free `import <stdio.h>` / `import "hdr.h"`, and `--emit-doir-module` round-tripping."""
	interop_dir = TESTS_DIR / "creek" / "import_interop"
	imp_bin_jit = work_dir / "import_case_jit"
	imp_bin_mizu = work_dir / "import_case_mizu"
	run_checked(
		[str(CREEK), "--comptime-host=jit", "--module-root", str(cache_dir), str(interop_dir / "import_case.ck"), "-o", str(imp_bin_jit)],
		work_dir,
		"compile import_case.ck (jit)",
	)
	run_checked(
		[str(CREEK), "--comptime-host=mizu", "--module-root", str(cache_dir), str(interop_dir / "import_case.ck"), "-o", str(imp_bin_mizu)],
		work_dir,
		"compile import_case.ck (mizu)",
	)
	if imp_bin_jit.read_bytes() != imp_bin_mizu.read_bytes():
		raise RuntimeError("import_case H-Det mismatch between jit and mizu")
	imp_out = run_checked([str(imp_bin_jit)], work_dir, "run import_case").stdout
	if imp_out != "42 7 99 5 -1\n":
		raise RuntimeError(f"import_case output mismatch: got {imp_out!r}")

	gen_doir = work_dir / "generated_hdr.doir"
	run_checked(
		[str(CREEK), "--emit-doir-module", str(interop_dir / "clean_hdr.h"), "-o", str(gen_doir)],
		work_dir,
		"emit-doir-module clean_hdr.h",
	)
	gen_text = gen_doir.read_text(encoding="utf-8")
	for token in ("export SECRET_MACRO", "export MODE_OK", "export hdr_add_one"):
		if token not in gen_text:
			raise RuntimeError(f"missing {token!r} in --emit-doir-module output:\n{gen_text}")

	consumer_bin = work_dir / "doir_consumer_bin"
	run_checked(
		[str(CREEK), "-I", str(work_dir), "--module-root", str(cache_dir), str(interop_dir / "doir_consumer.ck"), "-o", str(consumer_bin)],
		work_dir,
		"compile doir_consumer.ck importing generated_hdr.doir",
	)
	consumer_out = run_checked([str(consumer_bin)], work_dir, "run doir_consumer").stdout
	if consumer_out != "99 5 42\n":
		raise RuntimeError(f"doir_consumer output mismatch: got {consumer_out!r}")


def test_foreign_language_block(work_dir):
	"""Verifies foreign `language \"glsl\" { ... }` blocks are preserved as `LanguageBlock` entities in `--emit-doir` output and reach DOIR's `I-Language` frontend lookup."""
	foreign_src = TESTS_DIR / "creek" / "import_interop" / "foreign_lang.ck"
	ir_out = run_checked([str(CREEK), "--emit-doir", str(foreign_src)], work_dir, "emit-doir foreign_lang.ck").stdout
	if 'language "glsl"' not in ir_out or "vec4 shade(vec2 uv)" not in ir_out:
		raise RuntimeError(f"foreign language block missing from DOIR IR:\n{ir_out}")
	no_fe = subprocess.run([str(CREEK), str(foreign_src), "-o", str(work_dir / "foreign_bin")], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if no_fe.returncode == 0 or "glsl" not in (no_fe.stdout + no_fe.stderr):
		raise RuntimeError(f"expected DOIR missing-frontend diagnostic for language \"glsl\": rc={no_fe.returncode} err={no_fe.stderr!r}")


def test_creek_test_runner(work_dir, cache_dir):
	"""Exercises `creek test` for passing, runtime-failing, and comptime-failing suites across both `jit` and `mizu`, plus production omission."""
	ut_dir = TESTS_DIR / "creek" / "unittests"
	pass_src = ut_dir / "pass_suite.ck"

	for host in ("jit", "mizu"):
		run_out = run_checked(
			[str(CREEK), "test", f"--comptime-host={host}", "--module-root", str(cache_dir), str(pass_src)],
			work_dir,
			f"creek test pass_suite ({host})",
		)
		for line in ("PASS runtime math", "PASS [comptime] comptime math", "creek test: 2 passed, 0 failed"):
			if line not in run_out.stdout:
				raise RuntimeError(f"missing {line!r} in creek test ({host}) output:\n{run_out.stdout}")

	# Production build must omit unittest blocks completely and run `main`.
	prod_ir = run_checked([str(CREEK), "--emit-doir", str(pass_src)], work_dir, "emit-doir pass_suite production").stdout
	if "_c_ut_" in prod_ir:
		raise RuntimeError("production build leaked unittest declarations into DOIR IR")
	prod_bin = work_dir / "pass_suite_prod"
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(pass_src), "-o", str(prod_bin)], work_dir, "compile pass_suite prod")
	if run_checked([str(prod_bin)], work_dir, "run pass_suite_prod").stdout != "42\n":
		raise RuntimeError("unexpected pass_suite production output")

	fail_rt = subprocess.run(
		[str(CREEK), "test", "--comptime-host=mizu", "--module-root", str(cache_dir), str(ut_dir / "fail_runtime.ck")],
		cwd=work_dir,
		stdout=subprocess.PIPE,
		stderr=subprocess.PIPE,
		text=True,
	)
	if fail_rt.returncode == 0 or "FAIL failing" not in fail_rt.stdout or "1 passed, 1 failed" not in fail_rt.stdout:
		raise RuntimeError(f"unexpected fail_runtime result: rc={fail_rt.returncode} out={fail_rt.stdout!r} err={fail_rt.stderr!r}")

	fail_ct = subprocess.run(
		[str(CREEK), "test", "--comptime-host=mizu", "--module-root", str(cache_dir), str(ut_dir / "fail_comptime.ck")],
		cwd=work_dir,
		stdout=subprocess.PIPE,
		stderr=subprocess.PIPE,
		text=True,
	)
	if fail_ct.returncode == 0:
		raise RuntimeError(f"expected comptime unittest failure to exit non-zero: out={fail_ct.stdout!r}")


def test_attr_header_cache(work_dir):
	"""Verifies `[[creek::attribute]]` definitions in `.hk` headers persist across cold and warm `.creekhdr` cache runs, and exercises attributed `unittest` blocks."""
	hdr_dir = TESTS_DIR / "creek" / "attr_header"
	attr_src = hdr_dir / "attr_user.ck"
	disk_root = work_dir / "attr_hdr_cache"
	disk_root.mkdir(parents=True, exist_ok=True)

	bin_cold = work_dir / "attr_hdr_cold"
	cold = run_checked(
		[str(CREEK), "--module-root", str(disk_root), "--header-stats", "-I", str(hdr_dir), str(attr_src), "-o", str(bin_cold)],
		hdr_dir,
		"compile attr_user.ck (cold .creekhdr)",
	)
	cold_stats = parse_header_stats(cold.stderr)
	if cold_stats["promoted"] < 1:
		raise RuntimeError(f"expected attr_defs.hk promotion on cold compile, got {cold_stats}")
	if run_checked([str(bin_cold)], work_dir, "run attr_hdr_cold").stdout != "hdr_attr=1,10,25\n":
		raise RuntimeError("unexpected attr_hdr_cold output")

	bin_warm = work_dir / "attr_hdr_warm"
	warm = run_checked(
		[str(CREEK), "--module-root", str(disk_root), "--header-stats", "-I", str(hdr_dir), str(attr_src), "-o", str(bin_warm)],
		hdr_dir,
		"compile attr_user.ck (warm .creekhdr)",
	)
	warm_stats = parse_header_stats(warm.stderr)
	if warm_stats["promoted"] != 0 or warm_stats["disk_hits"] < 1:
		raise RuntimeError(f"expected warm .creekhdr disk hit for attr_defs.hk, got {warm_stats}")
	if run_checked([str(bin_warm)], work_dir, "run attr_hdr_warm").stdout != "hdr_attr=1,10,25\n":
		raise RuntimeError("unexpected attr_hdr_warm output")

	ut_out = run_checked(
		[str(CREEK), "test", "--module-root", str(disk_root), str(TESTS_DIR / "creek" / "custom_attrs.ck")],
		work_dir,
		"creek test custom_attrs.ck",
	).stdout
	if "PASS custom attr unittest" not in ut_out:
		raise RuntimeError(f"expected attributed unittest to pass in custom_attrs.ck:\n{ut_out}")


def test_cli_modes(work_dir):
	"""Exercises `-E`, `-D`, `--syntax`, `--std=c23`, `--std=creek`, `__CREEK__` macros, and syntax failure exit codes."""
	cli_dir = TESTS_DIR / "c23" / "cli"
	source_path = cli_dir / "cli_case.c"
	pre_out = run_checked([str(CREEK), "-E", "-DANSWER=42", str(source_path)], work_dir, "preprocess -E -D").stdout
	if "int type = 42;" not in pre_out or "dialect_flag" in pre_out:
		raise RuntimeError(f"unexpected -E output: {pre_out!r}")

	creek_pre = run_checked([str(CREEK), "-E", "--std=creek", "-DANSWER=42", str(source_path)], work_dir, "preprocess --std=creek").stdout
	if "int dialect_flag = 1;" not in creek_pre:
		raise RuntimeError(f"expected __CREEK_DIALECT__ under --std=creek: {creek_pre!r}")

	run_checked([str(CREEK), "--syntax", "--std=c23", "-DANSWER=42", str(source_path)], work_dir, "strict C23 --syntax")

	failed = subprocess.run([str(CREEK), "--syntax", str(cli_dir / "bad_syntax.c")], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if failed.returncode == 0:
		raise RuntimeError("expected syntax error on bad_syntax.c to exit non-zero")


def collect_cases():
	"""Builds the ordered list of `(label, callable)` test cases discovered from `tests/`."""
	cases = []
	for path in sorted((TESTS_DIR / "c23").glob("*.c")):
		cases.append((f"c23/{path.name}", lambda work_dir, cache_dir, fixture_path=path: run_single_file_case(fixture_path, work_dir, cache_dir)))
	cases.extend([
		("c23/header_promotion_and_fallback", lambda work_dir, cache_dir: test_header_promotion_and_fallback(work_dir, cache_dir)),
		("c23/tier34_macro_promotion", lambda work_dir, cache_dir: test_tier34_macro_promotion(work_dir, cache_dir)),
		("c23/disk_header_cache_and_invalidation", lambda work_dir, _cache_dir: test_disk_header_cache_and_invalidation(work_dir)),
		("c23/multi_tu_compilation", lambda work_dir, cache_dir: test_multi_tu_compilation(work_dir, cache_dir)),
		("c23/relocatable_object_abi", lambda work_dir, cache_dir: test_relocatable_object_abi(work_dir, cache_dir)),
		("c23/cli_modes", lambda work_dir, _cache_dir: test_cli_modes(work_dir)),
	])
	creek_dir = TESTS_DIR / "creek"
	if creek_dir.is_dir():
		for path in sorted(creek_dir.glob("*.ck")):
			cases.append((f"creek/{path.name}", lambda work_dir, cache_dir, fixture_path=path: run_single_file_case(fixture_path, work_dir, cache_dir)))
	cases.append(("creek/cxx_abi_crosslink", lambda work_dir, cache_dir: test_cxx_abi_crosslink(work_dir, cache_dir)))
	cases.append(("creek/import_and_emit_doir_module", lambda work_dir, cache_dir: test_import_and_emit_doir_module(work_dir, cache_dir)))
	cases.append(("creek/foreign_language_block", lambda work_dir, _cache_dir: test_foreign_language_block(work_dir)))
	cases.append(("creek/creek_test_runner", lambda work_dir, cache_dir: test_creek_test_runner(work_dir, cache_dir)))
	cases.append(("creek/attr_header_cache", lambda work_dir, _cache_dir: test_attr_header_cache(work_dir)))
	neg_dir = TESTS_DIR / "negative"
	if neg_dir.is_dir():
		for path in sorted(list(neg_dir.glob("*.c")) + list(neg_dir.glob("*.ck"))):
			cases.append((f"negative/{path.name}", lambda work_dir, _cache_dir, fixture_path=path: run_negative_case(fixture_path, work_dir)))
	return cases


def main():
	"""Runs all discovered Creek end-to-end integration tests, exiting non-zero on failure."""
	parser = argparse.ArgumentParser(description="Run Creek end-to-end tests from tests/ folders.")
	parser.add_argument("--filter", default="", help="Only run cases whose name contains this substring.")
	parsed_args = parser.parse_args()

	if not CREEK.is_file():
		print(f"creek_run: binary not found at {CREEK}; build with `dub build --config=creek --compiler=ldc2`", file=sys.stderr)
		return 1

	cases = collect_cases()
	if parsed_args.filter:
		cases = [(name, runner) for name, runner in cases if parsed_args.filter in name]
		if not cases:
			print(f"creek_run: no test cases matched filter {parsed_args.filter!r}", file=sys.stderr)
			return 1

	with tempfile.TemporaryDirectory(prefix="creek-run-") as raw_dir:
		work_dir = pathlib.Path(raw_dir)
		cache_dir = work_dir / "doir_cache"
		cache_dir.mkdir(parents=True, exist_ok=True)
		for name, runner in cases:
			try:
				runner(work_dir, cache_dir)
				print(f"creek_run: {name}: ok", flush=True)
			except Exception as error:
				print(f"creek_run: {name}: FAIL: {error}", file=sys.stderr, flush=True)
				return 1

	print(f"creek_run: all {len(cases)}/{len(cases)} integration checks passed.", flush=True)
	return 0


if __name__ == "__main__":
	sys.exit(main())
