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
# Seconds one comptime evaluation may run; the debug build of creek runs them far slower than DOIR's size-based guess allows.
COMPTIME_TIMEOUT_SECONDS = "120"


def run_process(command, **options):
	"""Runs `command` like `subprocess.run`, giving `bin/creek` the suite's `--comptime-timeout`."""
	if command and str(command[0]) == str(CREEK):
		# `creek test` is recognised only as the first argument.
		options_start = 2 if len(command) > 1 and command[1] == "test" else 1
		command = [*command[:options_start], "--comptime-timeout", COMPTIME_TIMEOUT_SECONDS, *command[options_start:]]
	return subprocess.run(command, **options)


def run_checked(command, cwd, description):
	"""Runs `command` in `cwd`, raising `RuntimeError` with stdout/stderr on non-zero exit."""
	completed = run_process(
		command,
		cwd=cwd,
		stdout=subprocess.PIPE,
		stderr=subprocess.PIPE,
		text=True,
		timeout=600,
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


def extract_defined_symbols(nm_tool, object_path, work_dir):
	"""Runs `nm --defined-only -g` on `object_path` and returns the set of defined global symbol names."""
	output = run_checked([nm_tool, "--defined-only", "-g", str(object_path)], work_dir, f"nm {object_path.name}").stdout
	symbols = set()
	for line in output.splitlines():
		parts = line.split()
		if len(parts) >= 3:
			symbols.add(parts[2])
	return symbols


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
	completed = run_process(command, cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=60)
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
	"""Tests cross-invocation pure-ECRS `.bin.doir` header cache reuse, `-c` reuse, `-D` invalidation, and transitive header edit invalidation."""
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
	if len(list((disk_root / "_creek_headers").glob("*.bin.doir"))) < 4:
		raise RuntimeError("expected >= 4 cached .bin.doir header files")
	if len(list((disk_root / "_creek_headers").glob("*.creekhdr"))) != 0:
		raise RuntimeError("expected zero legacy .creekhdr sidecar files")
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
	"""Compiles Creek namespaces, `[[creek::cxx::method]]`, `[[creek::cxx::class]]`, and specializations via `-c` under `jit` and `mizu` (`H-Det`) and links directly against host `g++`."""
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


def test_cxx_abi_bidirectional(work_dir, cache_dir):
	"""Verifies Creek calling C++ definitions (namespaces, UFCS `struct`/`class` methods, globals, sret structs, enums, function pointers, variadics, and `[[creek::link_name]]` template calls) with `H-Det` parity."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	ck_jit = work_dir / "creek_calls_cpp_jit.o"
	ck_mizu = work_dir / "creek_calls_cpp_mizu.o"
	run_checked(
		[str(CREEK), "-c", "--comptime-host=jit", "--module-root", str(cache_dir), str(cxx_dir / "creek_calls_cpp.ck"), "-o", str(ck_jit)],
		work_dir,
		"compile creek_calls_cpp.ck (jit)",
	)
	run_checked(
		[str(CREEK), "-c", "--comptime-host=mizu", "--module-root", str(cache_dir), str(cxx_dir / "creek_calls_cpp.ck"), "-o", str(ck_mizu)],
		work_dir,
		"compile creek_calls_cpp.ck (mizu)",
	)
	if ck_jit.read_bytes() != ck_mizu.read_bytes():
		raise RuntimeError("creek_calls_cpp.o H-Det mismatch between jit and mizu")

	cxx = shutil.which("g++") or shutil.which("clang++")
	if cxx is not None:
		cpp_obj = work_dir / "cpp_provider.o"
		linked = work_dir / "creek_calls_cpp_bin"
		run_checked(
			[cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", "-c", str(cxx_dir / "cpp_provider.cpp"), "-o", str(cpp_obj)],
			work_dir,
			"compile cpp_provider.cpp",
		)
		run_checked([cxx, str(ck_jit), str(cpp_obj), "-o", str(linked)], work_dir, "link creek_calls_cpp + cpp_provider")
		output = run_checked([str(linked)], work_dir, "run creek_calls_cpp_bin").stdout
		expected = "12 27 25 4,6 25 26 25 18 60 42\n"
		if output != expected:
			raise RuntimeError(f"bidirectional C++ output mismatch: got {output!r}, expected {expected!r}")


def test_cxx_abi_extended_matrix(work_dir, cache_dir):
	"""Tests the full Itanium C++ ABI matrix (composite-`T` templates, member templates, deep/cross-namespace substitutions, enums, function pointers, variadics, `const volatile` methods, `thread_local`, `alignas(32)`, bitfields, sret structs) with `H-Det` and `g++` linking."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	jit_obj = work_dir / "cxx_matrix_jit.o"
	mizu_obj = work_dir / "cxx_matrix_mizu.o"
	run_checked(
		[str(CREEK), "-c", "--comptime-host=jit", "--module-root", str(cache_dir), str(cxx_dir / "cxx_matrix_lib.ck"), "-o", str(jit_obj)],
		work_dir,
		"compile cxx_matrix_lib.ck (jit)",
	)
	run_checked(
		[str(CREEK), "-c", "--comptime-host=mizu", "--module-root", str(cache_dir), str(cxx_dir / "cxx_matrix_lib.ck"), "-o", str(mizu_obj)],
		work_dir,
		"compile cxx_matrix_lib.ck (mizu)",
	)
	if jit_obj.read_bytes() != mizu_obj.read_bytes():
		raise RuntimeError("cxx_matrix_lib.o H-Det mismatch between jit and mizu")

	nm = shutil.which("nm")
	if nm is not None:
		syms = extract_defined_symbols(nm, jit_obj, work_dir)
		for expected_sym in (
			"_Z6top_idIiET_S0_S0_",
			"_ZNK3Top3cmpEPKS_",
			"_ZNK6TopCls6get_cvEv",
			"_ZN4tpl27sum_ptrIiEET_PKS1_i",
			"_ZN4tpl211sum_ptr_revIiEET_iPKS1_",
			"_ZN4tpl28pair_ptrIiEET_PKS1_S3_",
			"_ZN4tpl27ret_ptrIiEEPKT_S3_",
			"_ZN4tpl26id_boxINS_3BoxEEET_S2_",
			"_ZNK4tpl26Holder8echo_boxINS_3BoxEEET_S3_",
			"_ZN4beta5gamma7combineEPKN5alpha3TagEPKNS0_4ItemES4_S7_",
			"_ZN4beta5gamma12combine_deepEPKN5alpha3sub7DeepTagEPKNS0_4ItemES5_S8_",
			"_ZN4beta5gamma9take_itemENS0_4ItemEPKS1_",
			"_ZN5extra8use_enumENS_4ModeE",
			"_ZN5extra9use_enum2ENS_4ModeES0_",
			"_ZN5extra9apply_cb2EPFiiES1_i",
			"_ZN5extra14two_fn_same_nsEPFvPNS_4Vec2EES3_S1_",
			"_ZN5extra6sum_vaEiz",
			"_ZNVK5extra3Reg6read_vEv",
			"_ZN7abi_ext11tls_counterE",
		):
			if expected_sym not in syms:
				raise RuntimeError(f"missing expected Itanium symbol {expected_sym!r} in cxx_matrix_lib.o")

	cxx = shutil.which("g++") or shutil.which("clang++")
	if cxx is not None:
		linked = work_dir / "cxx_matrix_host_bin"
		run_checked(
			[cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", str(cxx_dir / "cxx_matrix_host.cpp"), str(jit_obj), "-o", str(linked)],
			work_dir,
			"link cxx_matrix_host.cpp + cxx_matrix_jit.o",
		)
		output = run_checked([str(linked)], work_dir, "run cxx_matrix_host_bin").stdout
		expected = "42 55 42 42 | 10 7.5 10 6 3 88 5.5 55 7.5 15 12.5 99 | 77 33 37 30 22 11 10000000023 | 8 12 46 21 78 43 14 100 181 9 | 120 10 3125\n"
		if output != expected:
			raise RuntimeError(f"extended C++ matrix output mismatch:\n  got:      {output!r}\n  expected: {expected!r}")


def test_cxx_abi_type_namespace(work_dir, cache_dir):
	"""Cross-links Creek `struct` type-namespaces (non-static/static methods, `[[creek::cxx::static_method]]`, static data members, nested classes) against `g++`."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	jit_obj = work_dir / "type_ns_lib_jit.o"
	mizu_obj = work_dir / "type_ns_lib_mizu.o"
	run_checked(
		[str(CREEK), "-c", "--comptime-host=jit", "--module-root", str(cache_dir), str(cxx_dir / "type_ns_lib.ck"), "-o", str(jit_obj)],
		work_dir,
		"compile type_ns_lib.ck (jit)",
	)
	run_checked(
		[str(CREEK), "-c", "--comptime-host=mizu", "--module-root", str(cache_dir), str(cxx_dir / "type_ns_lib.ck"), "-o", str(mizu_obj)],
		work_dir,
		"compile type_ns_lib.ck (mizu)",
	)
	if jit_obj.read_bytes() != mizu_obj.read_bytes():
		raise RuntimeError("type_ns_lib.o H-Det mismatch between jit and mizu")

	nm = shutil.which("nm")
	if nm is not None:
		syms = extract_defined_symbols(nm, jit_obj, work_dir)
		for expected_sym in (
			"_ZNK4geom4Vec23dotEPKS0_",
			"_ZN4geom4Vec25scaleEd",
			"_ZN4geom4Vec24zeroEv",
			"_ZN4geom4Vec28sum_pairEPKS0_S2_",
			"_ZN4geom4Vec25totalE",
			"_ZN4geom4Vec25magicE",
			"_ZNK4geom5Outer7combineEPKNS0_5InnerE",
		):
			if expected_sym not in syms:
				raise RuntimeError(f"missing expected Itanium type-namespace symbol {expected_sym!r} in {sorted(syms)}")

	cxx = shutil.which("g++") or shutil.which("clang++")
	if cxx is not None:
		linked = work_dir / "type_ns_host_bin"
		run_checked(
			[cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", str(cxx_dir / "type_ns_host.cpp"), str(jit_obj), "-o", str(linked)],
			work_dir,
			"link type_ns_host.cpp + type_ns_lib_jit.o",
		)
		output = run_checked([str(linked)], work_dir, "run type_ns_host_bin").stdout
		expected = "11 6,8 0 17 20 99 42\n"
		if output != expected:
			raise RuntimeError(f"type-namespace C++ cross-link mismatch: got {output!r}, expected {expected!r}")


def test_cxx_abi_overloads(work_dir, cache_dir):
	"""Cross-links Creek overloaded global/namespace/struct functions with `g++` and checks `--emit-doir-module`."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	lib_src = cxx_dir / "overload_lib.ck"

	mod_ir = work_dir / "overload_lib.doir"
	run_checked(
		[str(CREEK), "--emit-doir-module", str(lib_src), "-o", str(mod_ir)],
		work_dir,
		"emit-doir-module overload_lib.ck",
	)
	mod_text = mod_ir.read_text(encoding="utf-8")
	for token in ("std.functions.overload_set", "std.functions.create_overload_set", "std.functions.add_overload"):
		if token not in mod_text:
			raise RuntimeError(f"missing {token!r} in --emit-doir-module overload_lib.doir:\n{mod_text}")

	object_path = work_dir / "overload_lib.o"
	run_checked(
		[str(CREEK), "-c", "--module-root", str(cache_dir), str(lib_src), "-o", str(object_path)],
		work_dir,
		"compile overload_lib.ck",
	)
	nm_tool = shutil.which("nm")
	if nm_tool is not None:
		syms = extract_defined_symbols(nm_tool, object_path, work_dir)
		expected_itanium = {
			"_Z7computei",
			"_Z7computed",
			"hybrid",
			"_Z6hybridd",
			"_ZN4math3mixEi",
			"_ZN4math3mixEii",
			"_ZN7Counter4readEv",
			"_ZNK7Counter4readEv",
			"_ZN7Counter4bumpEi",
			"_ZN7Counter4bumpEii",
		}
		missing = sorted(expected_itanium - syms)
		if missing:
			raise RuntimeError(f"overload Itanium mangling mismatch: missing={missing}, got={sorted(syms)}")

	gxx = shutil.which("g++")
	if gxx is not None:
		host_bin = work_dir / "overload_host"
		run_checked(
			[gxx, "-std=c++20", "-O2", str(cxx_dir / "overload_host.cpp"), str(object_path), "-o", str(host_bin)],
			work_dir,
			"link overload_host.cpp + overload_lib.o with g++",
		)
		output = run_checked([str(host_bin)], work_dir, "run overload_host").stdout
		expected = "12 4.00 12 6.50 17 49 11 22 15 22\n"
		if output != expected:
			raise RuntimeError(f"overload C++ cross-link mismatch: got {output!r}, expected {expected!r}")


def test_cxx_abi_operators(work_dir, cache_dir):
	"""Cross-links Creek member/free/conversion operators with `g++`."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	lib_src = cxx_dir / "operator_lib.ck"

	object_path = work_dir / "operator_lib.o"
	run_checked(
		[str(CREEK), "-c", "--module-root", str(cache_dir), str(lib_src), "-o", str(object_path)],
		work_dir,
		"compile operator_lib.ck",
	)
	nm_tool = shutil.which("nm")
	if nm_tool is not None:
		syms = extract_defined_symbols(nm_tool, object_path, work_dir)
		expected_itanium = {
			"_ZNK3VecplES_",
			"_ZNK3VecngEv",
			"_ZN3VecpLEi",
			"_ZN3VecppEv",
			"_ZN3VecppEi",
			"_ZNK3VeceqES_",
			"_ZNK3VecssES_",
			"_ZNK3VecclEii",
			"_ZNK3VecixEi",
			"_ZNK3VecptEv",
			"_ZNK3VeccvdEv",
			"_ZNK3VeccvbEv",
			"_Zpli3Vec",
			"_ZN4geommiE3VecS0_",
		}
		missing = sorted(expected_itanium - syms)
		if missing:
			raise RuntimeError(f"operator Itanium mangling mismatch: missing={missing}, got={sorted(syms)}")

	gxx = shutil.which("g++")
	if gxx is not None:
		host_bin = work_dir / "operator_host"
		run_checked(
			[gxx, "-std=c++20", "-O2", str(cxx_dir / "operator_host.cpp"), str(object_path), "-o", str(host_bin)],
			work_dir,
			"link operator_host.cpp + operator_lib.o with g++",
		)
		output = run_checked([str(host_bin)], work_dir, "run operator_host").stdout
		expected = "5 9 -3 -5 12 14 1 1 12 6 6 1 8 22 4 4 3.00 1\n"
		if output != expected:
			raise RuntimeError(f"operator C++ cross-link mismatch: got {output!r}, expected {expected!r}")


def test_cxx_abi_lambdas(work_dir):
	"""Verifies Itanium §5.1.7 (`Ul...E_` + `cl`) weak/COMDAT lambda mangling against `g++` (`CK-Lambda`)."""
	nm_tool = shutil.which("nm")
	gxx = shutil.which("g++")
	if nm_tool is None:
		return
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	lib_src = cxx_dir / "lambda_lib.ck"
	ref_src = cxx_dir / "lambda_msvc_ref.cpp"

	itanium_obj = work_dir / "lambda_itanium.o"
	run_checked([str(CREEK), "-c", str(lib_src), "-o", str(itanium_obj)], work_dir, "compile lambda_lib.ck (Itanium)")
	nm_lines = run_checked([nm_tool, "--defined-only", str(itanium_obj)], work_dir, "nm lambda_itanium.o").stdout.splitlines()
	creek_weak_syms = {}
	for line in nm_lines:
		parts = line.split()
		if len(parts) >= 3:
			creek_weak_syms[parts[-1]] = parts[-2]
	expected_itanium = {
		"_ZZ7test_fniENKUliE_clEi",
		"_ZZ7test_fniENUliE0_clEi",
		"_ZZ13test_explicitiENUliE_clEi",
		"_ZNK2ns10make_adderMUliiE_clEii",
	}
	missing_it = sorted(expected_itanium - set(creek_weak_syms.keys()))
	if missing_it:
		raise RuntimeError(f"Itanium lambda mangling missing symbols: {missing_it}; got={sorted(creek_weak_syms.keys())}")
	for sym in sorted(expected_itanium):
		if creek_weak_syms[sym] not in ("W", "w"):
			raise RuntimeError(f"expected weak binding ('W') for Itanium lambda {sym}, got {creek_weak_syms[sym]!r}")

	if gxx is not None:
		gxx_obj = work_dir / "lambda_gxx_ref.o"
		run_checked([gxx, "-std=c++20", "-O0", "-c", str(ref_src), "-o", str(gxx_obj)], work_dir, "compile lambda_msvc_ref.cpp with g++")
		gxx_syms = extract_defined_symbols(nm_tool, gxx_obj, work_dir)
		missing_gxx = sorted(expected_itanium - gxx_syms)
		if missing_gxx:
			raise RuntimeError(f"g++ reference did not emit expected Itanium lambda symbols {missing_gxx}; got={sorted(gxx_syms)}")


def test_cxx_abi_interop_v2(work_dir, cache_dir):
	"""Cross-links `[[creek::cxx::*]]` references, ref-qualified methods, split ctors/dtors (`C1`/`C2`/`D1`/`D2`), non-trivial ABI, `[[creek::cxx::template]]`, and `[[creek::cxx::virtual]]`/`[[creek::cxx::vtable]]` with `g++`."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	lib_src = cxx_dir / "cxx_interop_v2_lib.ck"
	object_path = work_dir / "cxx_interop_v2_lib.o"
	compile_result = run_checked(
		[str(CREEK), "-c", "--module-root", str(cache_dir), str(lib_src), "-o", str(object_path)],
		work_dir,
		"compile cxx_interop_v2_lib.ck",
	)
	if compile_result.stderr.strip():
		raise RuntimeError(f"unexpected warning compiling cxx_interop_v2_lib.ck: {compile_result.stderr!r}")

	nm_tool = shutil.which("nm")
	if nm_tool is not None:
		syms = extract_defined_symbols(nm_tool, object_path, work_dir)
		expected_itanium = {
			"_ZN7interop8pick_refERi",
			"_ZN7interop8pick_refERKi",
			"_ZN7interop8pick_refEOi",
			"_ZN7interop7at_slotEPii",
			"_ZNR7interop6RefBox3tagEv",
			"_ZNKR7interop6RefBox3tagEv",
			"_ZNO7interop6RefBox3tagEv",
			"_ZNKO7interop6RefBox3tagEv",
			"_ZN7interop10TrackedBufC1Ei",
			"_ZN7interop10TrackedBufC2Ei",
			"_ZN7interop10TrackedBufC1ERKS0_",
			"_ZN7interop10TrackedBufC2ERKS0_",
			"_ZN7interop10TrackedBufC1EOS0_",
			"_ZN7interop10TrackedBufC2EOS0_",
			"_ZN7interop10TrackedBufD1Ev",
			"_ZN7interop10TrackedBufD2Ev",
			"_ZN7interop8make_bufEi",
			"_ZN7interop11consume_bufENS_10TrackedBufE",
			"_ZN7interop8sum_vec4ERKNS_8FixedVecIiLi4EEE",
			"_ZNK7interop8FixedVecIiLi4EE5countEv",
			"_ZN7interop5ShapeC1Ei",
			"_ZN7interop5ShapeC2Ei",
			"_ZNK7interop5Shape4areaEv",
			"_ZNK7interop5Shape5bonusEi",
			"_ZTVN7interop5ShapeE",
			"_ZTIN7interop5ShapeE",
			"_ZTSN7interop5ShapeE",
		}
		missing = sorted(expected_itanium - syms)
		if missing:
			raise RuntimeError(f"cxx_interop_v2 Itanium mangling missing: {missing}; got={sorted(syms)}")

	gxx = shutil.which("g++")
	if gxx is not None:
		host_bin = work_dir / "cxx_interop_v2_host"
		run_checked(
			[gxx, "-std=c++20", "-O2", str(cxx_dir / "cxx_interop_v2_host.cpp"), str(object_path), "-o", str(host_bin)],
			work_dir,
			"link cxx_interop_v2_host.cpp + cxx_interop_v2_lib.o with g++",
		)
		output = run_checked([str(host_bin)], work_dir, "run cxx_interop_v2_host").stdout
		expected = "refs=15,5,29,41,0,77 qual=101,202,103,204 buf=1408 live=0 counts=3,2,1,6 vec=104 shape=24,24,45 int=181\n"
		if output != expected:
			raise RuntimeError(f"cxx_interop_v2 output mismatch: got {output!r}, expected {expected!r}")


def test_cxx_unwind_defer(work_dir, cache_dir):
	"""Verifies Creek explicit RAII `defer` unwinding across C++ exceptions (`CppGuard` ctor/dtor, nested/loop/transitive/indirect throws, `[[cxx::noexcept]]` elision, `H-Det`, PIE + `-shared` `.so`)."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	lib_src = cxx_dir / "cxx_unwind_defer_lib.ck"
	jit_obj = work_dir / "cxx_unwind_defer_jit.o"
	mizu_obj = work_dir / "cxx_unwind_defer_mizu.o"

	jit_res = run_checked(
		[str(CREEK), "-c", "--comptime-host=jit", "--module-root", str(cache_dir), str(lib_src), "-o", str(jit_obj)],
		work_dir,
		"compile cxx_unwind_defer_lib.ck (jit)",
	)
	if jit_res.stderr.strip():
		raise RuntimeError(f"unexpected warning compiling cxx_unwind_defer_lib.ck: {jit_res.stderr!r}")
	run_checked(
		[str(CREEK), "-c", "--comptime-host=mizu", "--module-root", str(cache_dir), str(lib_src), "-o", str(mizu_obj)],
		work_dir,
		"compile cxx_unwind_defer_lib.ck (mizu)",
	)
	if jit_obj.read_bytes() != mizu_obj.read_bytes():
		raise RuntimeError("cxx_unwind_defer_lib.o H-Det mismatch between jit and mizu")

	readelf = shutil.which("readelf")
	if readelf is not None:
		wf_out = run_checked([readelf, "-wf", str(jit_obj)], work_dir, "readelf -wf cxx_unwind_defer_jit.o").stdout
		for token in ('"zR"', '"zPLR"', "DW_CFA_offset: r6 (rbp)"):
			if token not in wf_out:
				raise RuntimeError(f"cxx_unwind_defer_jit.o: readelf -wf missing {token!r}")
		rel_out = run_checked([readelf, "-SW", "-rW", str(jit_obj)], work_dir, "readelf -SW -rW cxx_unwind_defer_jit.o").stdout
		for token in (".gcc_except_table", ".rela.eh_frame", "R_X86_64_GOTPCREL", "__gcc_personality_v0", "_Unwind_Resume"):
			if token not in rel_out:
				raise RuntimeError(f"cxx_unwind_defer_jit.o: readelf missing {token!r}")
		noex_hdr = "Relocation section '.rela.text._ZN11unwind_demo17run_noexcept_onlyEi'"
		if noex_hdr in rel_out:
			noex_chunk = rel_out.split(noex_hdr, 1)[1].split("Relocation section ", 1)[0]
			if "_Unwind_Resume" in noex_chunk:
				raise RuntimeError(f"run_noexcept_only unexpectedly calls _Unwind_Resume:\n{noex_chunk}")

	gxx = shutil.which("g++") or shutil.which("clang++")
	if gxx is not None:
		host_cpp = cxx_dir / "cxx_unwind_defer_host.cpp"
		pie_bin = work_dir / "cxx_unwind_defer_pie"
		run_checked(
			[gxx, "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror", str(host_cpp), str(jit_obj), "-o", str(pie_bin)],
			work_dir,
			"link cxx_unwind_defer PIE",
		)
		pie_out = run_checked([str(pie_bin)], work_dir, "run cxx_unwind_defer PIE").stdout
		if pie_out != "cxx_unwind_defer_host ok\n":
			raise RuntimeError(f"cxx_unwind_defer PIE output mismatch: {pie_out!r}")

		so_path = work_dir / "libcxx_unwind_defer.so"
		run_checked(
			[gxx, "-shared", str(jit_obj), "-o", str(so_path)],
			work_dir,
			"link libcxx_unwind_defer.so",
		)
		so_bin = work_dir / "cxx_unwind_defer_so"
		run_checked(
			[gxx, "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror", "-Wl,--export-dynamic", str(host_cpp), str(so_path), f"-Wl,-rpath,{work_dir}", "-o", str(so_bin)],
			work_dir,
			"link cxx_unwind_defer .so host",
		)
		so_out = run_checked([str(so_bin)], work_dir, "run cxx_unwind_defer .so").stdout
		if so_out != "cxx_unwind_defer_host ok\n":
			raise RuntimeError(f"cxx_unwind_defer .so output mismatch: {so_out!r}")


def test_raii_static_warnings(work_dir, cache_dir):
	"""Verifies explicit-RAII missing-`defer`, early-exit, unnamed-temporary, and bitwise copy/assign warnings (and zero warnings when discharged)."""
	raii_dir = TESTS_DIR / "creek" / "raii_warnings"

	clean_bin = work_dir / "raii_clean"
	clean_res = run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(raii_dir / "raii_clean.ck"), "-o", str(clean_bin)],
		work_dir,
		"compile raii_clean.ck",
	)
	if clean_res.stderr.strip():
		raise RuntimeError(f"raii_clean.ck produced unexpected warnings: {clean_res.stderr!r}")
	clean_out = run_checked([str(clean_bin)], work_dir, "run raii_clean").stdout
	if clean_out != "sum=61 destroyed=120\n":
		raise RuntimeError(f"raii_clean output mismatch: got {clean_out!r}")

	warning_cases = [
		("raii_warn_missing_defer.ck", ["raii_warn_missing_defer.ck:", ": warning:", "defer h->destroy()"]),
		("raii_warn_early_exit.ck", ["raii_warn_early_exit.ck:", ": warning:", "not destroyed on early scope exit"]),
		("raii_warn_unnamed_temp.ck", ["raii_warn_unnamed_temp.ck:", ": warning:", "unnamed temporary of RAII type"]),
		("raii_warn_bitwise_copy.ck", ["bitwise copy of RAII type", "bitwise assignment to RAII type"]),
	]
	for filename, expected_subs in warning_cases:
		out_bin = work_dir / pathlib.Path(filename).stem
		warn_result = run_checked(
			[str(CREEK), "--module-root", str(cache_dir), str(raii_dir / filename), "-o", str(out_bin)],
			work_dir,
			f"compile {filename}",
		)
		for sub in expected_subs:
			if sub not in warn_result.stderr:
				raise RuntimeError(f"{filename}: expected warning containing {sub!r}, got stderr={warn_result.stderr!r}")
		run_checked([str(out_bin)], work_dir, f"run {filename}")


def test_errno_in_defer_warnings(work_dir, cache_dir):
	"""Verifies `CK-ErrnoDefer`: reading `errno` in a `defer` body warns unless the function preserves `errno` across its defers, and `-Wno-errno-in-defer` silences it."""
	source = work_dir / "errno_in_defer.ck"
	source.write_text(
		"#include <errno.h>\n"
		"#include <stdio.h>\n"
		"creek::Result(int, int) unprotected(int fail) {\n"
		"	defer { if (errno != 0) printf(\"cleanup saw errno\\n\"); }\n"
		"	if (fail) return .Error(1);\n"
		"	return .Ok(2);\n"
		"}\n"
		"int protected_c_shape(int fail) {\n"
		"	error defer (auto rc) if (rc < 0) { if (errno == ENOENT) printf(\"reported\\n\"); }\n"
		"	return fail ? -1 : 0;\n"
		"}\n"
		"int main(void) {\n"
		"	errno = 0;\n"
		"	int value = unprotected(0) or -1;\n"
		"	return value + protected_c_shape(0) == 2 ? 0 : 1;\n"
		"}\n",
		encoding="utf-8",
	)
	needle = "[-Werrno-in-defer]"
	binary = work_dir / "errno_in_defer"
	result = run_checked([str(CREEK), "--module-root", str(cache_dir), str(source), "-o", str(binary)], work_dir, "compile errno_in_defer.ck")
	if result.stderr.count(needle) != 1 or "errno_in_defer.ck:4:" not in result.stderr:
		raise RuntimeError(f"expected exactly one `errno` warning, on line 4: {result.stderr!r}")
	run_checked([str(binary)], work_dir, "run errno_in_defer")
	quiet = run_checked(
		[str(CREEK), "--module-root", str(cache_dir), "-Wno-errno-in-defer", str(source), "-o", str(binary)],
		work_dir,
		"compile errno_in_defer.ck with -Wno-errno-in-defer",
	)
	if needle in quiet.stderr:
		raise RuntimeError(f"-Wno-errno-in-defer did not silence the warning: {quiet.stderr!r}")


def test_comptime_timeout_flag(work_dir, cache_dir):
	"""Verifies `--comptime-timeout`: a limit that is not a number above zero is refused, and a limit too short to finish stops evaluation with `IL-Steps` naming it."""
	source = work_dir / "comptime_timeout.c"
	source.write_text("int main(void) { return 0; }\n", encoding="utf-8")
	binary = work_dir / "comptime_timeout"
	for bad in ("--comptime-timeout=0", "--comptime-timeout=-1", "--comptime-timeout=nan", "--comptime-timeout=seconds"):
		refused = run_process([str(CREEK), bad, str(source), "-o", str(binary)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=60)
		if refused.returncode == 0 or "--comptime-timeout needs a number of seconds above zero" not in refused.stderr:
			raise RuntimeError(f"{bad}: expected refusal, got exit {refused.returncode}: {refused.stderr!r}")
	stopped = run_process([str(CREEK), "--module-root", str(cache_dir), "--comptime-timeout", "0.001", str(source), "-o", str(binary)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=180)
	if stopped.returncode == 0 or "IL-Steps" not in stopped.stderr or "0.001 s" not in stopped.stderr:
		raise RuntimeError(f"expected `IL-Steps` at a 0.001 s limit, got exit {stopped.returncode}: {stopped.stderr!r}")
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(source), "-o", str(binary)], work_dir, "compile comptime_timeout.c with the suite's limit")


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
	"""Verifies foreign `language "glsl" { ... }` and `language "glsl" \"\"\"...\"\"\"` blocks are preserved as `LanguageBlock` entities in `--emit-doir` output and reach DOIR's `I-Language` frontend lookup."""
	foreign_src = TESTS_DIR / "creek" / "import_interop" / "foreign_lang.ck"
	ir_out = run_checked([str(CREEK), "--emit-doir", str(foreign_src)], work_dir, "emit-doir foreign_lang.ck").stdout
	if 'language "glsl"' not in ir_out or "vec4 shade(vec2 uv)" not in ir_out:
		raise RuntimeError(f"foreign language block missing from DOIR IR:\n{ir_out}")
	no_fe = run_process([str(CREEK), str(foreign_src), "-o", str(work_dir / "foreign_bin")], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if no_fe.returncode == 0 or "glsl" not in (no_fe.stdout + no_fe.stderr):
		raise RuntimeError(f"expected DOIR missing-frontend diagnostic for language \"glsl\": rc={no_fe.returncode} err={no_fe.stderr!r}")

	foreign_raw = TESTS_DIR / "creek" / "import_interop" / "foreign_lang_raw.ck"
	raw_ir = run_checked([str(CREEK), "--emit-doir", str(foreign_raw)], work_dir, "emit-doir foreign_lang_raw.ck").stdout
	if 'language "glsl" """' not in raw_ir or "unbalanced brace }" not in raw_ir:
		raise RuntimeError(f"raw foreign language block missing raw delimiters in DOIR IR:\n{raw_ir}")
	no_fe_raw = run_process([str(CREEK), str(foreign_raw), "-o", str(work_dir / "foreign_raw_bin")], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if no_fe_raw.returncode == 0 or "glsl" not in (no_fe_raw.stdout + no_fe_raw.stderr):
		raise RuntimeError(f"expected DOIR missing-frontend diagnostic for raw language \"glsl\": rc={no_fe_raw.returncode} err={no_fe_raw.stderr!r}")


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

	fail_rt = run_process(
		[str(CREEK), "test", "--comptime-host=mizu", "--module-root", str(cache_dir), str(ut_dir / "fail_runtime.ck")],
		cwd=work_dir,
		stdout=subprocess.PIPE,
		stderr=subprocess.PIPE,
		text=True,
	)
	if fail_rt.returncode == 0 or "FAIL failing" not in fail_rt.stdout or "1 passed, 1 failed" not in fail_rt.stdout:
		raise RuntimeError(f"unexpected fail_runtime result: rc={fail_rt.returncode} out={fail_rt.stdout!r} err={fail_rt.stderr!r}")

	fail_ct = run_process(
		[str(CREEK), "test", "--comptime-host=mizu", "--module-root", str(cache_dir), str(ut_dir / "fail_comptime.ck")],
		cwd=work_dir,
		stdout=subprocess.PIPE,
		stderr=subprocess.PIPE,
		text=True,
	)
	if fail_ct.returncode == 0:
		raise RuntimeError(f"expected comptime unittest failure to exit non-zero: out={fail_ct.stdout!r}")


def test_attr_header_cache(work_dir):
	"""Verifies `[[creek::attribute]]` definitions in `.hk` headers persist across cold and warm `.bin.doir` cache runs, and exercises attributed `unittest` blocks."""
	hdr_dir = TESTS_DIR / "creek" / "attr_header"
	attr_src = hdr_dir / "attr_user.ck"
	disk_root = work_dir / "attr_hdr_cache"
	disk_root.mkdir(parents=True, exist_ok=True)

	bin_cold = work_dir / "attr_hdr_cold"
	cold = run_checked(
		[str(CREEK), "--module-root", str(disk_root), "--header-stats", "-I", str(hdr_dir), str(attr_src), "-o", str(bin_cold)],
		hdr_dir,
		"compile attr_user.ck (cold .bin.doir)",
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
		"compile attr_user.ck (warm .bin.doir)",
	)
	warm_stats = parse_header_stats(warm.stderr)
	if warm_stats["promoted"] != 0 or warm_stats["disk_hits"] < 1:
		raise RuntimeError(f"expected warm .bin.doir disk hit for attr_defs.hk, got {warm_stats}")
	if run_checked([str(bin_warm)], work_dir, "run attr_hdr_warm").stdout != "hdr_attr=1,10,25\n":
		raise RuntimeError("unexpected attr_hdr_warm output")

	ut_out = run_checked(
		[str(CREEK), "test", "--module-root", str(disk_root), str(TESTS_DIR / "creek" / "custom_attrs.ck")],
		work_dir,
		"creek test custom_attrs.ck",
	).stdout
	if "PASS custom attr unittest" not in ut_out:
		raise RuntimeError(f"expected attributed unittest to pass in custom_attrs.ck:\n{ut_out}")


def test_using_field_header_cache(work_dir):
	"""Verifies `using` struct fields in `.hk` headers persist `isUsing` across cold and warm `.bin.doir` cache runs."""
	hdr_dir = TESTS_DIR / "creek" / "using_header"
	user_src = hdr_dir / "using_user.ck"
	disk_root = work_dir / "using_hdr_cache"
	disk_root.mkdir(parents=True, exist_ok=True)

	bin_cold = work_dir / "using_hdr_cold"
	cold = run_checked(
		[str(CREEK), "--module-root", str(disk_root), "--header-stats", "-I", str(hdr_dir), str(user_src), "-o", str(bin_cold)],
		hdr_dir,
		"compile using_user.ck (cold .bin.doir)",
	)
	cold_stats = parse_header_stats(cold.stderr)
	if cold_stats["promoted"] < 1:
		raise RuntimeError(f"expected using_defs.hk promotion on cold compile, got {cold_stats}")
	if run_checked([str(bin_cold)], work_dir, "run using_hdr_cold").stdout != "hdr_using=5,9,100,2,14\n":
		raise RuntimeError("unexpected using_hdr_cold output")

	bin_warm = work_dir / "using_hdr_warm"
	warm = run_checked(
		[str(CREEK), "--module-root", str(disk_root), "--header-stats", "-I", str(hdr_dir), str(user_src), "-o", str(bin_warm)],
		hdr_dir,
		"compile using_user.ck (warm .bin.doir)",
	)
	warm_stats = parse_header_stats(warm.stderr)
	if warm_stats["promoted"] != 0 or warm_stats["disk_hits"] < 1:
		raise RuntimeError(f"expected warm .bin.doir disk hit for using_defs.hk, got {warm_stats}")
	if run_checked([str(bin_warm)], work_dir, "run using_hdr_warm").stdout != "hdr_using=5,9,100,2,14\n":
		raise RuntimeError("unexpected using_hdr_warm output")


def test_phase1_module_and_warnings(work_dir):
	"""Verifies `enum union` & slice `.bin.doir` cold/warm persistence, `.ck` module `export enum union`, and `auto`-return semicolon warnings."""
	mod_dir = TESTS_DIR / "creek" / "phase1_mod"
	user_src = mod_dir / "shapes_user.ck"
	disk_root = work_dir / "phase1_hdr_cache"
	disk_root.mkdir(parents=True, exist_ok=True)

	bin_cold = work_dir / "phase1_mod_cold"
	cold = run_checked(
		[str(CREEK), "--module-root", str(disk_root), "--header-stats", "-I", str(mod_dir), str(user_src), "-o", str(bin_cold)],
		mod_dir,
		"compile shapes_user.ck (cold .bin.doir)",
	)
	cold_stats = parse_header_stats(cold.stderr)
	if cold_stats["promoted"] < 1:
		raise RuntimeError(f"expected shapes_hdr.hk promotion on cold compile, got {cold_stats}")
	if run_checked([str(bin_cold)], work_dir, "run phase1_mod_cold").stdout != "mod=20,7 hdr=9,13 slice=12\n":
		raise RuntimeError("unexpected phase1_mod_cold output")

	bin_warm = work_dir / "phase1_mod_warm"
	warm = run_checked(
		[str(CREEK), "--module-root", str(disk_root), "--header-stats", "-I", str(mod_dir), str(user_src), "-o", str(bin_warm)],
		mod_dir,
		"compile shapes_user.ck (warm .bin.doir)",
	)
	warm_stats = parse_header_stats(warm.stderr)
	if warm_stats["promoted"] != 0 or warm_stats["disk_hits"] < 1:
		raise RuntimeError(f"expected warm .bin.doir disk hit for shapes_hdr.hk, got {warm_stats}")
	if run_checked([str(bin_warm)], work_dir, "run phase1_mod_warm").stdout != "mod=20,7 hdr=9,13 slice=12\n":
		raise RuntimeError("unexpected phase1_mod_warm output")


def test_phase4_diagnostics_and_warnings(work_dir, cache_dir):
	"""Verifies Phase 4 static warnings (dangling local-array slice return, unbraced `defer`), `creek::panic` stderr output, and `creek::assert` vs `creek::debug_assert` under `-DNDEBUG`."""
	warn_slice_src = work_dir / "warn_local_slice.ck"
	warn_slice_src.write_text(
		"const int[] bad_arr(void) { int a[3] = { 1, 2, 3 }; return a; }\n"
		"const int[] bad_sub(void) { int a[3] = { 1, 2, 3 }; const int[] s = a; return s; }\n"
		"const int[] bad_braced(void) { return { 1, 2, 3 }; }\n"
		"const int[] ok_static(void) { static int a[3] = { 1, 2, 3 }; return a; }\n"
		"const int[] ok_param(const int[] p) { return p; }\n"
		"const char[] ok_str(void) { return \"ok\"; }\n"
		"int main(void) { (void)ok_static(); (void)ok_str(); return 0; }\n",
		encoding="utf-8",
	)
	warn_slice_bin = work_dir / "warn_local_slice"
	slice_res = run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(warn_slice_src), "-o", str(warn_slice_bin)],
		work_dir,
		"compile warn_local_slice.ck",
	)
	slice_warns = slice_res.stderr.count("returning a slice backed by local stack storage")
	if slice_warns != 3:
		raise RuntimeError(f"expected exactly 3 local-slice return warnings, got {slice_warns}: {slice_res.stderr!r}")

	warn_defer_src = work_dir / "warn_unbraced_defer.ck"
	warn_defer_src.write_text(
		"int counter = 0;\n"
		"void bump(void) { counter += 1; }\n"
		"int main(void) {\n"
		"	if (1) defer bump();\n"
		"	if (1) { defer bump(); }\n"
		"	for (int i = 0; i < 1; ++i) defer bump();\n"
		"	return counter == 3 ? 0 : 1;\n"
		"}\n",
		encoding="utf-8",
	)
	warn_defer_bin = work_dir / "warn_unbraced_defer"
	defer_res = run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(warn_defer_src), "-o", str(warn_defer_bin)],
		work_dir,
		"compile warn_unbraced_defer.ck",
	)
	defer_warns = defer_res.stderr.count("unbraced `defer` executes immediately")
	if defer_warns != 2:
		raise RuntimeError(f"expected exactly 2 unbraced defer warnings, got {defer_warns}: {defer_res.stderr!r}")
	run_checked([str(warn_defer_bin)], work_dir, "run warn_unbraced_defer")

	panic_src = work_dir / "panic_stderr.ck"
	panic_src.write_text(
		"int main(void) {\n"
		"	creek::panic(\"boom phase4\");\n"
		"}\n",
		encoding="utf-8",
	)
	panic_bin = work_dir / "panic_stderr"
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(panic_src), "-o", str(panic_bin)], work_dir, "compile panic_stderr.ck")
	panic_run = run_process([str(panic_bin)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if panic_run.returncode == 0 or "boom phase4" not in panic_run.stderr:
		raise RuntimeError(f"expected non-zero exit with 'boom phase4' on stderr, got rc={panic_run.returncode} stderr={panic_run.stderr!r}")

	dbg_src = work_dir / "debug_assert_ndebug.ck"
	dbg_src.write_text(
		"#include <stdio.h>\n"
		"int side_effect = 0;\n"
		"bool touch(void) { side_effect += 1; return false; }\n"
		"int main(void) {\n"
		"	creek::debug_assert(touch(), \"dbg boom\");\n"
		"	printf(\"ndebug_ok=%d\\n\", side_effect);\n"
		"	return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	dbg_on_bin = work_dir / "dbg_assert_on"
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(dbg_src), "-o", str(dbg_on_bin)], work_dir, "compile debug_assert (active)")
	dbg_on_run = run_process([str(dbg_on_bin)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if dbg_on_run.returncode == 0 or "dbg boom" not in dbg_on_run.stderr:
		raise RuntimeError(f"expected active debug_assert trap with 'dbg boom', got rc={dbg_on_run.returncode} stderr={dbg_on_run.stderr!r}")

	dbg_off_bin = work_dir / "dbg_assert_off"
	run_checked([str(CREEK), "-DNDEBUG", "--module-root", str(cache_dir), str(dbg_src), "-o", str(dbg_off_bin)], work_dir, "compile debug_assert (-DNDEBUG)")
	dbg_off_out = run_checked([str(dbg_off_bin)], work_dir, "run debug_assert (-DNDEBUG)").stdout
	if dbg_off_out != "ndebug_ok=0\n":
		raise RuntimeError(f"expected debug_assert stripped under -DNDEBUG (side_effect=0), got {dbg_off_out!r}")

	always_src = work_dir / "assert_always_ndebug.ck"
	always_src.write_text(
		"int main(void) {\n"
		"	creek::assert(false, \"always boom\");\n"
		"	return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	always_bin = work_dir / "assert_always_ndebug"
	run_checked([str(CREEK), "-DNDEBUG", "--module-root", str(cache_dir), str(always_src), "-o", str(always_bin)], work_dir, "compile assert (-DNDEBUG)")
	always_run = run_process([str(always_bin)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if always_run.returncode == 0 or "always boom" not in always_run.stderr:
		raise RuntimeError(f"expected creek::assert to remain active under -DNDEBUG, got rc={always_run.returncode} stderr={always_run.stderr!r}")


def test_export_import_reexport(work_dir, cache_dir):
	"""Verifies `export import` transitively re-exports `.ck` modules and headers while plain `import` stays module-private."""
	reexp_dir = work_dir / "reexp_mod"
	reexp_dir.mkdir(parents=True, exist_ok=True)
	(reexp_dir / "leaf.ck").write_text(
		"export constexpr int LEAF_K = 7;\n"
		"export int leaf_add(int a, int b) { return a + b + LEAF_K; }\n",
		encoding="utf-8",
	)
	(reexp_dir / "priv.ck").write_text(
		"export int priv_val(void) { return 99; }\n",
		encoding="utf-8",
	)
	(reexp_dir / "re_hdr.h").write_text(
		"#pragma once\n"
		"#define RE_HDR_NUM 13\n"
		"enum ReHdrMode { RE_HDR_SCALE = 2 };\n",
		encoding="utf-8",
	)
	(reexp_dir / "facade.ck").write_text(
		"export import \"leaf.ck\";\n"
		"export import \"re_hdr.h\" as hdr;\n"
		"import \"priv.ck\";\n"
		"export int facade_val(int x) { return priv::priv_val() + x; }\n",
		encoding="utf-8",
	)
	user_src = reexp_dir / "user.ck"
	user_src.write_text(
		"#include <stdio.h>\n"
		"import \"facade.ck\";\n"
		"static_assert(facade::leaf::LEAF_K == 7);\n"
		"static_assert(!compiles(facade::priv::priv_val()));\n"
		"int main(void) {\n"
		"	int a = facade::leaf::leaf_add(10, 20);\n"
		"	int b = facade::hdr::RE_HDR_NUM * facade::hdr::RE_HDR_SCALE;\n"
		"	int c = facade::facade_val(1);\n"
		"	printf(\"reexp=%d,%d,%d\\n\", a, b, c);\n"
		"	return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	user_bin = work_dir / "reexp_user"
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(user_src), "-o", str(user_bin)],
		reexp_dir,
		"compile export import facade user",
	)
	user_out = run_checked([str(user_bin)], work_dir, "run export import facade user").stdout
	if user_out != "reexp=37,26,100\n":
		raise RuntimeError(f"export import output mismatch: got {user_out!r}")


def test_diamond_creek_module_import(work_dir, cache_dir):
	"""Verifies canonical `..` diamond `.ck` imports and hidden referenced type namespaces."""
	dia_dir = work_dir / "diamond_mod"
	sub_dir = dia_dir / "sub"
	sub_dir.mkdir(parents=True, exist_ok=True)
	(dia_dir / "common.ck").write_text(
		"export struct Box {\n"
		"	int v;\n"
		"	int get(const Self *self) { return self->v; }\n"
		"};\n",
		encoding="utf-8",
	)
	(sub_dir / "a.ck").write_text(
		"import \"../common.ck\";\n"
		"export common::Box make_box(int x) {\n"
		"	common::Box b = { .v = x };\n"
		"	return b;\n"
		"}\n",
		encoding="utf-8",
	)
	(dia_dir / "b.ck").write_text(
		"import \"common.ck\";\n"
		"export int read_box(common::Box b) { return b.get() * 2; }\n",
		encoding="utf-8",
	)
	user_src = dia_dir / "main.ck"
	user_src.write_text(
		"#include <stdio.h>\n"
		"import \"sub/a.ck\";\n"
		"import \"b.ck\";\n"
		"int main(void) {\n"
		"	auto box = a::make_box(7);\n"
		"	printf(\"diamond=%d,%d\\n\", box.get(), b::read_box(box));\n"
		"	return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	user_bin = work_dir / "diamond_user"
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(user_src), "-o", str(user_bin)],
		dia_dir,
		"compile diamond .ck import",
	)
	user_out = run_checked([str(user_bin)], work_dir, "run diamond .ck import").stdout
	if user_out != "diamond=7,14\n":
		raise RuntimeError(f"diamond .ck output mismatch: got {user_out!r}")


def test_cli_modes(work_dir):
	"""Exercises `-E`, `-D`, `--syntax`, `--std=c23`, `--std=creek`, `__CREEK__` macros, removed flags, and syntax failure exit codes."""
	cli_dir = TESTS_DIR / "c23" / "cli"
	source_path = cli_dir / "cli_case.c"
	pre_out = run_checked([str(CREEK), "-E", "-DANSWER=42", str(source_path)], work_dir, "preprocess -E -D").stdout
	if "int type = 42;" not in pre_out or "dialect_flag" in pre_out:
		raise RuntimeError(f"unexpected -E output: {pre_out!r}")

	creek_pre = run_checked([str(CREEK), "-E", "--std=creek", "-DANSWER=42", str(source_path)], work_dir, "preprocess --std=creek").stdout
	if "int dialect_flag = 1;" not in creek_pre:
		raise RuntimeError(f"expected __CREEK_DIALECT__ under --std=creek: {creek_pre!r}")

	run_checked([str(CREEK), "--syntax", "--std=c23", "-DANSWER=42", str(source_path)], work_dir, "strict C23 --syntax")

	for removed_flag in ("--always-const", "--no-implicit-overloading"):
		bad_flag = run_process([str(CREEK), removed_flag, "--syntax", str(source_path)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
		if bad_flag.returncode == 0 or "unknown option" not in bad_flag.stderr:
			raise RuntimeError(f"expected removed flag {removed_flag!r} to be rejected: rc={bad_flag.returncode} err={bad_flag.stderr!r}")

	failed = run_process([str(CREEK), "--syntax", str(cli_dir / "bad_syntax.c")], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if failed.returncode == 0:
		raise RuntimeError("expected syntax error on bad_syntax.c to exit non-zero")


def test_main_argc_argv_envp(work_dir, cache_dir):
	"""Verifies real runtime `argc`, `argv`, and `envp` delivery to `main(int argc, char **argv, char **envp)`."""
	src_path = work_dir / "main_args_envp.c"
	src_path.write_text(
		"#include <stdio.h>\n"
		"#include <string.h>\n"
		"int main(int argc, char **argv, char **envp) {\n"
		"	int found_env = 0;\n"
		"	for (int i = 0; envp && envp[i] != NULL; ++i) {\n"
		"		if (strcmp(envp[i], \"CREEK_TEST_ENV=ok42\") == 0) found_env = 1;\n"
		"	}\n"
		"	printf(\"argc=%d a1=%s a2=%s end=%d env=%d\\n\", argc, argc > 1 ? argv[1] : \"\", argc > 2 ? argv[2] : \"\", argv[argc] == NULL ? 1 : 0, found_env);\n"
		"	return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	out_bin = work_dir / "main_args_envp"
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(src_path), "-o", str(out_bin)],
		work_dir,
		"compile main_args_envp.c",
	)
	run_env = dict(os.environ)
	run_env["CREEK_TEST_ENV"] = "ok42"
	run_result = run_process([str(out_bin), "alpha", "beta"], cwd=work_dir, env=run_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if run_result.returncode != 0:
		raise RuntimeError(f"run main_args_envp failed (exit {run_result.returncode}): {run_result.stderr!r}")
	if run_result.stdout != "argc=3 a1=alpha a2=beta end=1 env=1\n":
		raise RuntimeError(f"main_args_envp output mismatch: got {run_result.stdout!r}")


def test_phase0b_slice5_driver_and_warnings(work_dir, cache_dir):
	"""Verifies Phase 0B Slice 5 multi-TU `.c`+`.ck` dialect isolation, private `.ck` TU-mangling, C99 `inline` linkage, `-lm`, `-shared`, external `.o` linking, CLI flags, `-Wsuggest-const`, `[[nodiscard]]`/`[[deprecated]]`, and DOIR hook IR."""
	s5_dir = work_dir / "phase0b_slice5"
	s5_dir.mkdir(parents=True, exist_ok=True)

	# 1. Mixed `.c` + `.ck` multi-TU + private `.ck` TU-mangling.
	(s5_dir / "tu_a.ck").write_text(
		"int helper(void) { return 10; }\n"
		"export int from_a(void) { return helper() + 1; }\n",
		encoding="utf-8",
	)
	(s5_dir / "tu_b.ck").write_text(
		"int helper(void) { return 20; }\n"
		"export int from_b(void) { return helper() + 2; }\n",
		encoding="utf-8",
	)
	(s5_dir / "tu_main.c").write_text(
		"#include <stdio.h>\n"
		"extern int from_a(void);\n"
		"extern int from_b(void);\n"
		"int main(void) {\n"
		"	int type = 5;\n"
		"	printf(\"mix=%d\\n\", from_a() + from_b() + type);\n"
		"	return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	mix_bin = s5_dir / "mix_tu_bin"
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(s5_dir / "tu_a.ck"), str(s5_dir / "tu_b.ck"), str(s5_dir / "tu_main.c"), "-o", str(mix_bin)],
		s5_dir,
		"compile mixed .c + .ck multi-TU",
	)
	if run_checked([str(mix_bin)], s5_dir, "run mix_tu_bin").stdout != "mix=38\n":
		raise RuntimeError("mixed .c + .ck multi-TU output mismatch")

	# 2. C99 `inline` linkage across two `.c` TUs.
	(s5_dir / "inl.h").write_text(
		"#pragma once\n"
		"inline int sq(int x) { return x * x; }\n",
		encoding="utf-8",
	)
	(s5_dir / "inl_a.c").write_text(
		"#include \"inl.h\"\n"
		"extern inline int sq(int x);\n"
		"int use_sq_a(int n) { return sq(n) + 1; }\n",
		encoding="utf-8",
	)
	(s5_dir / "inl_b.c").write_text(
		"#include <stdio.h>\n"
		"#include \"inl.h\"\n"
		"extern int use_sq_a(int n);\n"
		"int main(void) {\n"
		"	printf(\"inl=%d,%d\\n\", sq(4), use_sq_a(5));\n"
		"	return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	inl_bin = s5_dir / "inl_bin"
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), "-I", str(s5_dir), str(s5_dir / "inl_a.c"), str(s5_dir / "inl_b.c"), "-o", str(inl_bin)],
		s5_dir,
		"compile C99 inline multi-TU",
	)
	if run_checked([str(inl_bin)], s5_dir, "run inl_bin").stdout != "inl=16,26\n":
		raise RuntimeError("C99 inline multi-TU output mismatch")

	# 3. `-lm` native executable calling `sqrt` from libm.
	math_src = s5_dir / "math_lm.c"
	math_src.write_text(
		"#include <stdio.h>\n"
		"extern double sqrt(double x);\n"
		"int main(void) {\n"
		"	printf(\"sqrt=%.1f\\n\", sqrt(9.0));\n"
		"	return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	math_bin = s5_dir / "math_lm_bin"
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(math_src), "-lm", "-o", str(math_bin)],
		s5_dir,
		"compile math_lm.c with -lm",
	)
	if run_checked([str(math_bin)], s5_dir, "run math_lm_bin").stdout != "sqrt=3.0\n":
		raise RuntimeError("-lm executable output mismatch")

	# 4. `-shared` `.so` + external `.o` linking via host linker.
	lib_src = s5_dir / "shared_lib.c"
	lib_src.write_text("int shared_mul(int a, int b) { return a * b; }\n", encoding="utf-8")
	so_out = s5_dir / "libshared_mul.so"
	run_checked(
		[str(CREEK), "-shared", "-fPIC", "--module-root", str(cache_dir), str(lib_src), "-o", str(so_out)],
		s5_dir,
		"compile libshared_mul.so with -shared",
	)
	if not so_out.is_file() or so_out.stat().st_size == 0:
		raise RuntimeError("libshared_mul.so was not produced")
	cc = find_c_compiler()
	if cc is not None:
		ext_c = s5_dir / "ext_helper.c"
		ext_c.write_text("int ext_add(int a, int b) { return a + b + 100; }\n", encoding="utf-8")
		ext_o = s5_dir / "ext_helper.o"
		run_checked([cc, "-c", str(ext_c), "-o", str(ext_o)], s5_dir, "compile ext_helper.o with host cc")
		app_c = s5_dir / "app_ext.c"
		app_c.write_text(
			"#include <stdio.h>\n"
			"extern int ext_add(int a, int b);\n"
			"int main(void) { printf(\"ext=%d\\n\", ext_add(7, 8)); return 0; }\n",
			encoding="utf-8",
		)
		app_bin = s5_dir / "app_ext_bin"
		run_checked(
			[str(CREEK), "--module-root", str(cache_dir), str(app_c), str(ext_o), "-o", str(app_bin)],
			s5_dir,
			"link app_ext.c + ext_helper.o via creek",
		)
		if run_checked([str(app_bin)], s5_dir, "run app_ext_bin").stdout != "ext=115\n":
			raise RuntimeError("external .o linking output mismatch")

	# 5. CLI flags: `-isystem`, `-include`, `-MD`/`-MF`/`-MT`/`-MP`, `@rspfile`, `-ffreestanding`, `-pthread`.
	sys_inc = s5_dir / "sys_inc"
	sys_inc.mkdir(parents=True, exist_ok=True)
	(sys_inc / "sys_hdr.h").write_text("#pragma once\n#define SYS_K 19\n", encoding="utf-8")
	(s5_dir / "force_inc.h").write_text("#define FORCED_K 23\n", encoding="utf-8")
	cli_src = s5_dir / "cli_flags.c"
	cli_src.write_text(
		"#include <sys_hdr.h>\n"
		"int vals[4] = { SYS_K, FORCED_K, __STDC_HOSTED__, _REENTRANT };\n",
		encoding="utf-8",
	)
	dep_out = s5_dir / "cli_flags.d"
	rsp_file = s5_dir / "flags.rsp"
	rsp_file.write_text(f"-isystem \"{sys_inc}\" -include \"{s5_dir / 'force_inc.h'}\" -ffreestanding -pthread\n", encoding="utf-8")
	pre_cli = run_checked(
		[str(CREEK), "-E", f"@{rsp_file}", "-MD", "-MF", str(dep_out), "-MT", "custom.o", "-MP", str(cli_src)],
		s5_dir,
		"preprocess with @rspfile, -isystem, -include, -ffreestanding, -pthread, -MD",
	).stdout
	if "int vals[4] = { 19, 23, 0, 1 };" not in pre_cli:
		raise RuntimeError(f"unexpected CLI flag expansion: {pre_cli!r}")
	dep_text = dep_out.read_text(encoding="utf-8")
	if "custom.o:" not in dep_text or "sys_hdr.h" not in dep_text or "sys_hdr.h:\n" not in dep_text:
		raise RuntimeError(f"unexpected Make dependency file: {dep_text!r}")

	# 6. `-Wsuggest-const`, `[[nodiscard]]`, `[[deprecated]]`, and `-Werror`.
	warn_src = s5_dir / "slice5_warnings.ck"
	warn_src.write_text(
		"void mutate_int(int *p) { *p += 1; }\n"
		"struct Acc {\n"
		"	int v;\n"
		"	int read_only_bug(Self *self) { return self->v; }\n"
		"	void mut_field(Self *self) { self->v = 1; }\n"
		"	void mut_inc(Self *self) { self->v++; }\n"
		"	void mut_call(Self *self) { self->mut_field(); }\n"
		"	int *escape_ptr(Self *self) { return &self->v; }\n"
		"	void pass_mut(Self *self) { mutate_int(&self->v); }\n"
		"	int unused_ok([[maybe_unused]] Self *self) { return 0; }\n"
		"};\n"
		"[[nodiscard]] int must_use(void) { return 7; }\n"
		"[[deprecated]] int legacy_fn(void) { return 3; }\n"
		"int main(void) {\n"
		"	Acc a = { .v = 1 };\n"
		"	(void) a->read_only_bug();\n"
		"	must_use();\n"
		"	(void) must_use();\n"
		"	int r = legacy_fn();\n"
		"	return r - 3;\n"
		"}\n",
		encoding="utf-8",
	)
	def_res = run_checked([str(CREEK), "--emit-doir", str(warn_src)], s5_dir, "emit-doir slice5_warnings (default)")
	if "[-Wsuggest-const]" in def_res.stderr:
		raise RuntimeError(f"-Wsuggest-const should be opt-in, but fired by default: {def_res.stderr!r}")
	if def_res.stderr.count("[-Wunused-result]") != 1:
		raise RuntimeError(f"expected exactly 1 [[nodiscard]] warning, got: {def_res.stderr!r}")
	if def_res.stderr.count("[-Wdeprecated-declarations]") != 1:
		raise RuntimeError(f"expected exactly 1 [[deprecated]] warning, got: {def_res.stderr!r}")

	sc_res = run_checked([str(CREEK), "--emit-doir", "-Wsuggest-const", "-Wno-unused-result", "-Wno-deprecated-declarations", str(warn_src)], s5_dir, "emit-doir with -Wsuggest-const")
	if sc_res.stderr.count("[-Wsuggest-const]") != 1 or "read_only_bug" not in sc_res.stderr:
		raise RuntimeError(f"expected exactly 1 -Wsuggest-const warning for read_only_bug, got: {sc_res.stderr!r}")
	if "[-Wunused-result]" in sc_res.stderr or "[-Wdeprecated-declarations]" in sc_res.stderr:
		raise RuntimeError(f"-Wno-* did not silence warnings: {sc_res.stderr!r}")

	werr = run_process([str(CREEK), "--emit-doir", "-Werror", str(warn_src)], cwd=s5_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if werr.returncode == 0:
		raise RuntimeError("expected -Werror to turn warnings into a non-zero exit")

	# 7. Verify DOIR hooks (`std.jump_table`, `creek.symbols.set_func_section`, `mark_noalias`) in emitted IR.
	hooks_ir = run_checked(
		[str(CREEK), "--emit-doir", str(TESTS_DIR / "creek" / "phase0b_slice5_syntax_and_hooks.ck")],
		s5_dir,
		"emit-doir phase0b_slice5_syntax_and_hooks.ck",
	).stdout
	for token in ("std.jump_table", "creek.symbols.set_func_section", "creek.symbols.set_data_section", "creek.symbols.mark_noalias", "std.functions.always_inline", "std.functions.never_inline"):
		if token not in hooks_ir:
			raise RuntimeError(f"expected DOIR hook {token!r} in emitted IR")


def test_real_linux_system_headers(work_dir, cache_dir):
	"""Compiles and runs real host Linux/glibc/OpenSSL system headers end-to-end (Phase 1 Slice 2)."""
	if sys.platform != "linux":
		return
	hdr_dir = work_dir / "sys_headers"
	hdr_dir.mkdir(parents=True, exist_ok=True)
	core_headers = (
		"signal.h",
		"fcntl.h",
		"math.h",
		"pthread.h",
		"sys/socket.h",
		"setjmp.h",
		"sys/epoll.h",
		"dlfcn.h",
	)
	optional_headers = (
		"linux/io_uring.h",
		"openssl/ssl.h",
	)
	tested = 0
	for header in core_headers + optional_headers:
		header_path = pathlib.Path("/usr/include") / header
		if not header_path.is_file():
			if header in core_headers:
				raise RuntimeError(f"expected core Linux header {header_path} to exist")
			continue
		slug = header.replace("/", "_").replace(".", "_")
		src_path = hdr_dir / f"{slug}.c"
		out_bin = hdr_dir / slug
		src_path.write_text(
			f"#define _GNU_SOURCE\n#include <{header}>\nint main(void) {{ return 0; }}\n",
			encoding="utf-8",
		)
		run_checked(
			[str(CREEK), "--module-root", str(cache_dir), str(src_path), "-o", str(out_bin)],
			hdr_dir,
			f"compile real system header <{header}>",
		)
		run_checked([str(out_bin)], hdr_dir, f"run real system header <{header}>")
		tested += 1
	if tested < len(core_headers):
		raise RuntimeError(f"expected at least {len(core_headers)} real system headers tested, got {tested}")


def test_fixits_and_origin_diagnostics(work_dir):
	"""Verifies declarative `@fixit` CLI output (CK001..CK005) and `OriginMap` diagnostics inside `#include`d headers."""
	case_dir = work_dir / "fixits_and_origin"
	case_dir.mkdir(parents=True, exist_ok=True)
	fixit_cases = [
		("ck001.ck", "class Box { int value; };\n", "CK001", "Replace `class` with `struct`"),
		("ck002.ck", "let count : int = 42;\n", "CK002", "Rewrite as C/Creek declaration"),
		("ck003.ck", "fn add(int a, int b) -> int { return a + b; }\n", "CK003", "Rewrite as C/Creek function definition"),
		("ck004.ck", "void f(void) { errdefer { cleanup(); } }\n", "CK004", "Replace `errdefer` with `error defer`"),
		("ck005.ck", "int f(void) { return 1 }\n", "CK005", "Insert `;`"),
	]
	for filename, source, expected_code, expected_fix in fixit_cases:
		src_path = case_dir / filename
		src_path.write_text(source, encoding="utf-8")
		ran = run_process([str(CREEK), "--syntax", str(src_path)], cwd=case_dir, capture_output=True, text=True, timeout=30)
		if ran.returncode == 0:
			raise RuntimeError(f"{filename}: expected syntax failure, succeeded")
		if expected_code not in ran.stderr or expected_fix not in ran.stderr:
			raise RuntimeError(f"{filename}: expected {expected_code!r} and {expected_fix!r} in stderr:\n{ran.stderr}")

	hdr_path = case_dir / "bad_header.h"
	hdr_path.write_text("int header_ok = 1;\nint header_fail(void) { return undeclared_xyz; }\n", encoding="utf-8")
	main_path = case_dir / "use_bad_header.c"
	main_path.write_text('#include "bad_header.h"\nint main(void) { return 0; }\n', encoding="utf-8")
	ran_hdr = run_process(
		[str(CREEK), "--no-header-modules", str(main_path), "-o", str(case_dir / "bad_out")],
		cwd=case_dir,
		capture_output=True,
		text=True,
		timeout=30,
	)
	if ran_hdr.returncode == 0:
		raise RuntimeError("expected #include header error to fail compilation")
	for token in ("bad_header.h", "2:", "undeclared_xyz"):
		if token not in ran_hdr.stderr:
			raise RuntimeError(f"OriginMap header diagnostic missing {token!r}:\n{ran_hdr.stderr}")


def test_dwarf_debug_info(work_dir, cache_dir):
	"""Verifies `-g` DWARF v4 emission on both standalone executables and `-c` relocatable `.o` objects."""
	case_dir = work_dir / "dwarf_debug"
	case_dir.mkdir(parents=True, exist_ok=True)
	src_path = case_dir / "debug_sample.c"
	src_path.write_text(
		"struct Node {\n"
		"    int val;\n"
		"    struct Node *next;\n"
		"};\n"
		"\n"
		"union Payload {\n"
		"    int as_int;\n"
		"    double as_dbl;\n"
		"};\n"
		"\n"
		"int sum_node(struct Node *head, int scale) {\n"
		"    int total = 0;\n"
		"    int items[4] = { 1, 2, 3, 4 };\n"
		"    union Payload p;\n"
		"    p.as_int = items[2];\n"
		"    total = head->val * scale + p.as_int;\n"
		"    return total;\n"
		"}\n"
		"\n"
		"int main(void) {\n"
		"    struct Node n = { 10, 0 };\n"
		"    int ans = sum_node(&n, 4);\n"
		"    return ans == 43 ? 0 : 1;\n"
		"}\n",
		encoding="utf-8",
	)
	exe_path = case_dir / "debug_sample"
	obj_path = case_dir / "debug_sample.o"
	run_checked([str(CREEK), "-g", "--module-root", str(cache_dir), str(src_path), "-o", str(exe_path)], case_dir, "compile -g executable")
	run_checked([str(exe_path)], case_dir, "run -g executable")
	run_checked([str(CREEK), "-g", "-c", "--module-root", str(cache_dir), str(src_path), "-o", str(obj_path)], case_dir, "compile -g -c object")

	dwarfdump = shutil.which("llvm-dwarfdump")
	readelf = shutil.which("readelf")
	required_wi = ("debug_sample.c", "DW_TAG_structure_type", "Node", "DW_TAG_union_type", "Payload", "DW_TAG_array_type", "sum_node", "scale", "total", "items")
	for label, artifact in (("exe", exe_path), ("obj", obj_path)):
		if dwarfdump:
			verified = run_process([dwarfdump, "--verify", str(artifact)], capture_output=True, text=True, timeout=30)
			if verified.returncode != 0 or "No errors." not in verified.stdout:
				raise RuntimeError(f"{label}: llvm-dwarfdump --verify failed:\n{verified.stdout}\n{verified.stderr}")
		if readelf:
			wi = run_process([readelf, "-wi", str(artifact)], capture_output=True, text=True, timeout=30)
			if wi.returncode != 0:
				raise RuntimeError(f"{label}: readelf -wi failed: {wi.stderr}")
			for token in required_wi:
				if token not in wi.stdout:
					raise RuntimeError(f"{label}: readelf -wi missing {token!r}")
			wl = run_process([readelf, "-wl", str(artifact)], capture_output=True, text=True, timeout=30)
			if wl.returncode != 0 or "debug_sample.c" not in wl.stdout:
				raise RuntimeError(f"{label}: readelf -wl missing debug_sample.c")

	gdb = shutil.which("gdb")
	if gdb:
		dbg = run_process(
			[
				gdb, "-nx", "-batch",
				"-ex", "break debug_sample.c:17",
				"-ex", "run",
				"-ex", "print scale",
				"-ex", "print total",
				"-ex", "print head->val",
				"-ex", "continue",
				str(exe_path),
			],
			capture_output=True,
			text=True,
			timeout=30,
		)
		if dbg.returncode != 0:
			raise RuntimeError(f"gdb -batch failed:\n{dbg.stderr}\n{dbg.stdout}")
		for expected in ("sum_node", "debug_sample.c:17", "$1 = 4", "$2 = 43", "$3 = 10"):
			if expected not in dbg.stdout:
				raise RuntimeError(f"gdb -batch missing {expected!r}:\n{dbg.stdout}")


def test_phase3_abi_comdat_and_cxx_closure(work_dir, cache_dir):
	"""Verifies canonical 1.0 mangling (`Slice`, `Option`, `Result`, `FunctionReference`), cross-TU ELF COMDAT deduplication (`inline`, `[[cxx::template]]`, `_ZTV`/`_ZTI`/`_ZTS`), `_ZTI` slot 0 RTTI/`dynamic_cast`, `D0` deleting destructor, and `operator=` against `g++`."""
	cxx_dir = TESTS_DIR / "creek" / "cxx_abi"
	tu1_obj = work_dir / "phase3_comdat_tu1.o"
	tu2_obj = work_dir / "phase3_comdat_tu2.o"
	run_checked(
		[str(CREEK), "-c", "--module-root", str(cache_dir), str(cxx_dir / "phase3_comdat_tu1.ck"), "-o", str(tu1_obj)],
		work_dir,
		"compile phase3_comdat_tu1.ck",
	)
	run_checked(
		[str(CREEK), "-c", "--module-root", str(cache_dir), str(cxx_dir / "phase3_comdat_tu2.ck"), "-o", str(tu2_obj)],
		work_dir,
		"compile phase3_comdat_tu2.ck",
	)

	nm_tool = shutil.which("nm")
	if nm_tool is not None:
		syms = extract_defined_symbols(nm_tool, tu1_obj, work_dir)
		expected_syms = {
			"shared_inline_add",
			"_ZN6p3test10take_sliceEN5creek5SliceIiEE",
			"_ZN6p3test11take_csliceEN5creek5SliceIKiEE",
			"_ZN6p3test8take_optEN5creek6OptionIiEE",
			"_ZN6p3test8take_resEN5creek6ResultIiNS_3ErrEEE",
			"_ZN6p3test7take_fnEN5creek17FunctionReferenceIFiiEEE",
			"_ZN6p3test8take_mfnEN5creek17FunctionReferenceIFiiELb1EEE",
			"_ZNK6p3test3BoxIiE3getEv",
			"_ZN6p3test8PolyBaseD1Ev",
			"_ZN6p3test8PolyBaseD2Ev",
			"_ZN6p3test8PolyBaseD0Ev",
			"_ZTVN6p3test8PolyBaseE",
			"_ZTIN6p3test8PolyBaseE",
			"_ZTSN6p3test8PolyBaseE",
			"_ZN6p3test10AssignPairaSERKS0_",
			"_ZN6p3test10AssignPairaSEOS0_",
		}
		missing = sorted(expected_syms - syms)
		if missing:
			raise RuntimeError(f"Phase 3 canonical mangling missing symbols {missing}; got={sorted(syms)}")

	readelf = shutil.which("readelf")
	if readelf is not None:
		groups = run_checked([readelf, "-g", str(tu1_obj)], work_dir, "readelf -g phase3_comdat_tu1.o").stdout
		for comdat_sym in (
			"[shared_inline_add]",
			"[_ZNK6p3test3BoxIiE3getEv]",
			"[_ZTVN6p3test8PolyBaseE]",
			"[_ZTIN6p3test8PolyBaseE]",
			"[_ZTSN6p3test8PolyBaseE]",
			"[_ZN6p3test8PolyBaseD0Ev]",
		):
			if comdat_sym not in groups:
				raise RuntimeError(f"missing ELF COMDAT group {comdat_sym} in readelf -g:\n{groups}")

	gxx = shutil.which("g++")
	if gxx is not None:
		host_bin = work_dir / "phase3_closure_host"
		run_checked(
			[gxx, "-std=c++20", "-O2", str(cxx_dir / "phase3_closure_host.cpp"), str(tu1_obj), str(tu2_obj), "-o", str(host_bin)],
			work_dir,
			"link phase3_closure_host.cpp + tu1.o + tu2.o with g++",
		)
		output = run_checked([str(host_bin)], work_dir, "run phase3_closure_host").stdout
		expected = "box=13,38,10 poly=30,30,49 rtti=1,1,1 dtors=2 assign=30,130,-7,116\n"
		if output != expected:
			raise RuntimeError(f"Phase 3 C++ closure output mismatch: got {output!r}, expected {expected!r}")


def test_phase3_multi_target_and_alias(work_dir, cache_dir):
	"""Verifies Slice 3C multi-target compilation (`c11`, `mizu`, `x86_32_linux`, `x86_freestanding`/`-ffreestanding`) and `[[gnu::alias]]`/`[[gnu::used]]` object symbols."""
	mt_dir = work_dir / "phase3_mt"
	mt_dir.mkdir(parents=True, exist_ok=True)

	# 1. Portable C11 target (`--target=c11`) with `[[gnu::alias]]` and `[[gnu::used]]`, compiled and run via host C11 compiler.
	c11_src = mt_dir / "t_c11.ck"
	c11_src.write_text(
		'export int real_mul(int a, int b) { return a * b; }\n'
		'[[gnu::alias("real_mul")]] export int alias_mul(int a, int b);\n'
		'[[gnu::used]] static int keep_c11(void) { return 99; }\n'
		'int main(void) { return alias_mul(6, 7) == 42 ? 0 : 1; }\n',
		encoding="utf-8",
	)
	c11_out = mt_dir / "t_c11.c"
	run_checked([str(CREEK), "--target=c11", str(c11_src), "-o", str(c11_out)], mt_dir, "compile --target=c11")
	c11_text = c11_out.read_text(encoding="utf-8")
	if "DOIR_ALIAS" not in c11_text or "DOIR_USED" not in c11_text:
		raise RuntimeError(f"C11 output missing DOIR_ALIAS/DOIR_USED:\n{c11_text[:1500]}")
	cc_tool = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
	if cc_tool is not None:
		c11_bin = mt_dir / "t_c11_bin"
		run_checked([cc_tool, "-std=c11", "-O2", str(c11_out), "-o", str(c11_bin)], mt_dir, "compile C11 artifact with host cc")
		run_checked([str(c11_bin)], mt_dir, "run host-compiled C11 artifact")

	# 2. Mizu bytecode target (`--target=mizu`).
	mizu_src = mt_dir / "t_mizu.ck"
	mizu_src.write_text(
		'export int sq(int x) { return x * x; }\n'
		'int main(void) { return sq(7) == 49 ? 0 : 1; }\n',
		encoding="utf-8",
	)
	mizu_out = mt_dir / "t_mizu.mizu"
	run_checked([str(CREEK), "--target=mizu", str(mizu_src), "-o", str(mizu_out)], mt_dir, "compile --target=mizu")
	if not mizu_out.is_file() or mizu_out.stat().st_size == 0:
		raise RuntimeError(f"missing or empty Mizu artifact at {mizu_out}")

	# 3. 32-bit ILP32 target (`--target=x86_32_linux`): verifies `__ILP32__`, `sizeof(long)==4`, `sizeof(void*)==4`, and ELF32 output.
	i32_src = mt_dir / "t_32.ck"
	i32_src.write_text(
		'#if !defined(__ILP32__)\n#error expected __ILP32__\n#endif\n'
		'static_assert(sizeof(long) == 4);\n'
		'static_assert(sizeof(void *) == 4);\n'
		'static_assert(sizeof(long long) == 8);\n'
		'export long add32(long a, long b) { return a + b; }\n',
		encoding="utf-8",
	)
	i32_obj = mt_dir / "t_32.o"
	run_checked([str(CREEK), "-c", "--target=x86_32_linux", str(i32_src), "-o", str(i32_obj)], mt_dir, "compile --target=x86_32_linux")
	readelf = shutil.which("readelf")
	if readelf is not None:
		hdr32 = run_checked([readelf, "-h", str(i32_obj)], mt_dir, "readelf -h t_32.o").stdout
		if "ELF32" not in hdr32 or "80386" not in hdr32:
			raise RuntimeError(f"expected ELF32 Intel 80386 object for x86_32_linux:\n{hdr32}")

	# 4. Freestanding target (`-ffreestanding` / `--target=x86_freestanding`): verifies zero `PT_INTERP`, zero `libc.so.6`, and `[[noreturn]] [[creek::panic_handler]]`.
	fs_src = mt_dir / "t_fs.ck"
	fs_src.write_text(
		'[[creek::panic_handler]]\n'
		'[[noreturn]] void kernel_panic(const char[] msg) { (void) msg; __builtin_trap(); }\n'
		'export int kernel_add(int a, int b) { creek::assert(a >= 0); return a + b; }\n'
		'int main(void) { return kernel_add(20, 22); }\n',
		encoding="utf-8",
	)
	fs_elf = mt_dir / "t_fs.elf"
	run_checked([str(CREEK), "-ffreestanding", str(fs_src), "-o", str(fs_elf)], mt_dir, "compile -ffreestanding")
	if readelf is not None:
		fs_info = run_checked([readelf, "-a", str(fs_elf)], mt_dir, "readelf -a t_fs.elf").stdout
		if "INTERP" in fs_info or "libc.so.6" in fs_info or "There is no dynamic section" not in fs_info:
			raise RuntimeError(f"freestanding ELF must have no PT_INTERP or dynamic/libc dependency:\n{fs_info}")

	# 5. Object-file symbol check for `[[gnu::alias]]` and `[[gnu::used]]`.
	al_obj = mt_dir / "phase3_alias_used.o"
	run_checked(
		[str(CREEK), "-c", "--module-root", str(cache_dir), str(TESTS_DIR / "creek" / "phase3_alias_used.ck"), "-o", str(al_obj)],
		mt_dir,
		"compile phase3_alias_used.ck -c",
	)
	nm_tool = shutil.which("nm")
	if nm_tool is not None:
		nm_out = run_checked([nm_tool, str(al_obj)], mt_dir, "nm phase3_alias_used.o").stdout
		all_defined = {parts[-1] for line in nm_out.splitlines() for parts in [line.split()] if len(parts) >= 3 and parts[-2] != "U"}
		for needed in ("aliased_add", "real_add", "retained_helper"):
			if needed not in all_defined:
				raise RuntimeError(f"missing expected symbol `{needed}` in phase3_alias_used.o; nm=\n{nm_out}")


def test_stage0_c11_sanitized(work_dir):
	"""Builds the Creek subset DOIR v2 is written in through `--target=c11`, with no warnings and no AddressSanitizer or UndefinedBehaviorSanitizer reports."""
	clang = shutil.which("clang")
	if clang is None:
		print("creek_run: creek/stage0_c11_sanitized: skipped, no clang", flush=True)
		return
	c11_dir = work_dir / "stage0_c11"
	c11_dir.mkdir(parents=True, exist_ok=True)
	flags = ["-std=c11", "-O2", "-g", "-Wall", "-Werror", "-fsanitize=address,undefined", "-fno-sanitize-recover=undefined"]
	# `errno_bridge` and `phase4_simd_distinct_stdlib` hold weak functions their module keeps to itself; `error_propagation_and_chaining` is the largest program here.
	for name in ("stage0_smoke", "stage0_arithmetic", "errno_bridge", "phase4_simd_distinct_stdlib", "error_propagation_and_chaining"):
		source = TESTS_DIR / "creek" / f"{name}.ck"
		generated = c11_dir / f"{name}.c"
		binary = c11_dir / name
		run_checked([str(CREEK), "--target=c11", str(source), "-o", str(generated)], c11_dir, f"compile {name}.ck --target=c11")
		run_checked([clang, *flags, str(generated), "-o", str(binary), "-lm", "-lpthread"], c11_dir, f"compile {name}.c with sanitizers")
		output = run_checked([str(binary)], c11_dir, f"run {name} with sanitizers").stdout
		expected = "\n".join(parse_directives(source)["expect"])
		if output.strip() != expected.strip():
			raise RuntimeError(f"{name} through C11: got {output!r}, expected {expected!r}")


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
		("c23/main_argc_argv_envp", lambda work_dir, cache_dir: test_main_argc_argv_envp(work_dir, cache_dir)),
	])
	creek_dir = TESTS_DIR / "creek"
	if creek_dir.is_dir():
		for path in sorted(creek_dir.glob("*.ck")):
			cases.append((f"creek/{path.name}", lambda work_dir, cache_dir, fixture_path=path: run_single_file_case(fixture_path, work_dir, cache_dir)))
	cases.append(("creek/cxx_abi_crosslink", lambda work_dir, cache_dir: test_cxx_abi_crosslink(work_dir, cache_dir)))
	cases.append(("creek/cxx_abi_bidirectional", lambda work_dir, cache_dir: test_cxx_abi_bidirectional(work_dir, cache_dir)))
	cases.append(("creek/cxx_abi_extended_matrix", lambda work_dir, cache_dir: test_cxx_abi_extended_matrix(work_dir, cache_dir)))
	cases.append(("creek/cxx_abi_type_namespace", lambda work_dir, cache_dir: test_cxx_abi_type_namespace(work_dir, cache_dir)))
	cases.append(("creek/cxx_abi_overloads", lambda work_dir, cache_dir: test_cxx_abi_overloads(work_dir, cache_dir)))
	cases.append(("creek/cxx_abi_operators", lambda work_dir, cache_dir: test_cxx_abi_operators(work_dir, cache_dir)))
	cases.append(("creek/cxx_abi_lambdas", lambda work_dir, _cache_dir: test_cxx_abi_lambdas(work_dir)))
	cases.append(("creek/cxx_abi_interop_v2", lambda work_dir, cache_dir: test_cxx_abi_interop_v2(work_dir, cache_dir)))
	cases.append(("creek/phase3_abi_comdat_and_cxx_closure", lambda work_dir, cache_dir: test_phase3_abi_comdat_and_cxx_closure(work_dir, cache_dir)))
	cases.append(("creek/phase3_multi_target_and_alias", lambda work_dir, cache_dir: test_phase3_multi_target_and_alias(work_dir, cache_dir)))
	cases.append(("creek/stage0_c11_sanitized", lambda work_dir, _cache_dir: test_stage0_c11_sanitized(work_dir)))
	cases.append(("creek/cxx_unwind_defer", lambda work_dir, cache_dir: test_cxx_unwind_defer(work_dir, cache_dir)))
	cases.append(("creek/raii_static_warnings", lambda work_dir, cache_dir: test_raii_static_warnings(work_dir, cache_dir)))
	cases.append(("creek/errno_in_defer_warnings", lambda work_dir, cache_dir: test_errno_in_defer_warnings(work_dir, cache_dir)))
	cases.append(("creek/comptime_timeout_flag", lambda work_dir, cache_dir: test_comptime_timeout_flag(work_dir, cache_dir)))
	cases.append(("creek/import_and_emit_doir_module", lambda work_dir, cache_dir: test_import_and_emit_doir_module(work_dir, cache_dir)))
	cases.append(("creek/foreign_language_block", lambda work_dir, _cache_dir: test_foreign_language_block(work_dir)))
	cases.append(("creek/creek_test_runner", lambda work_dir, cache_dir: test_creek_test_runner(work_dir, cache_dir)))
	cases.append(("creek/attr_header_cache", lambda work_dir, _cache_dir: test_attr_header_cache(work_dir)))
	cases.append(("creek/using_field_header_cache", lambda work_dir, _cache_dir: test_using_field_header_cache(work_dir)))
	cases.append(("creek/phase1_module_and_warnings", lambda work_dir, _cache_dir: test_phase1_module_and_warnings(work_dir)))
	cases.append(("creek/phase4_diagnostics_and_warnings", lambda work_dir, cache_dir: test_phase4_diagnostics_and_warnings(work_dir, cache_dir)))
	cases.append(("creek/export_import_reexport", lambda work_dir, cache_dir: test_export_import_reexport(work_dir, cache_dir)))
	cases.append(("creek/diamond_module_import", lambda work_dir, cache_dir: test_diamond_creek_module_import(work_dir, cache_dir)))
	cases.append(("creek/phase0b_slice5_driver_and_warnings", lambda work_dir, cache_dir: test_phase0b_slice5_driver_and_warnings(work_dir, cache_dir)))
	cases.append(("c23/real_linux_system_headers", lambda work_dir, cache_dir: test_real_linux_system_headers(work_dir, cache_dir)))
	cases.append(("creek/fixits_and_origin_diagnostics", lambda work_dir, _cache_dir: test_fixits_and_origin_diagnostics(work_dir)))
	cases.append(("creek/dwarf_debug_info", lambda work_dir, cache_dir: test_dwarf_debug_info(work_dir, cache_dir)))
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
