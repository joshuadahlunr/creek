#!/usr/bin/env python3
"""End-to-end native ELF, relocatable object, and header-promotion tests for `bin/creek`.

Runs `bin/creek` against real Linux `/usr/include` headers (`<stdio.h>`, `<stdint.h>`),
verifying standalone dynamic ELF executable emission and execution, `-c` relocatable `.o`
ABI interoperability with the host C compiler, opportunistic `#include`-to-DOIR-module
promotion with Tier 1 constant promotion, self-referential structs, and CLI modes.

Usage:
	python3 tests/creek_run.py
"""

import os
import pathlib
import shutil
import subprocess
import sys
import tempfile


ROOT = pathlib.Path(__file__).resolve().parent.parent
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


def test_hello_stdio(work_dir, cache_dir):
	"""Compiles and executes a real `<stdio.h>` ELF binary with `printf`, `stdout`, `EOF`, structs, loops, `sizeof`, and `SYN-Typedef`."""
	source_path = work_dir / "hello.c"
	binary_path = work_dir / "hello"
	source_path.write_text(
		"#include <stdio.h>\n"
		"typedef int my_int;\n"
		"struct Point { int x; int y; };\n"
		"int sum_to(int n) {\n"
		"\tint acc = 0;\n"
		"\tfor (int i = 1; i <= n; ++i) {\n"
		"\t\tacc += i;\n"
		"\t}\n"
		"\treturn acc;\n"
		"}\n"
		"int main(void) {\n"
		"\tmy_int a = 40;\n"
		"\tmy_int b = 2;\n"
		"\tmy_int *p = &a;\n"
		"\tstruct Point pt;\n"
		"\tpt.x = *p + b;\n"
		"\tpt.y = sum_to(10);\n"
		"\tint diff = (a) - b;\n"
		"\tprintf(\"hello creek: x=%d y=%d diff=%d eof=%d sizeof=%lu\\n\",\n"
		"\t\tpt.x, pt.y, diff, EOF, (unsigned long) sizeof(struct Point));\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(source_path), "-o", str(binary_path)],
		work_dir,
		"compile hello.c",
	)
	expected = "hello creek: x=42 y=55 diff=38 eof=-1 sizeof=8\n"
	output = run_checked([str(binary_path)], work_dir, "run hello").stdout
	if output != expected:
		raise RuntimeError(f"hello.c output mismatch: expected {expected!r}, got {output!r}")

	cc = find_c_compiler()
	if cc is not None:
		ref_binary = work_dir / "hello_ref"
		run_checked([cc, "-std=c11", str(source_path), "-o", str(ref_binary)], work_dir, "compile hello.c reference")
		ref_output = run_checked([str(ref_binary)], work_dir, "run hello reference").stdout
		if ref_output != output:
			raise RuntimeError(f"hello.c host CC parity mismatch: creek={output!r}, cc={ref_output!r}")


def test_header_promotion_and_fallback(work_dir, cache_dir):
	"""Verifies opportunistic header-to-DOIR-module promotion, Tier 1 constant export, cache reuse, and `--no-header-modules` parity."""
	header_path = work_dir / "user_math.h"
	header_path.write_text(
		"#ifndef USER_MATH_H\n"
		"#define USER_MATH_H\n"
		"#define USER_MAGIC 1234\n"
		"#define USER_NEG (-7)\n"
		"int double_value(int x);\n"
		"#endif\n",
		encoding="utf-8",
	)
	source_path = work_dir / "headers_case.c"
	source_path.write_text(
		"#include <stdio.h>\n"
		"#include <stdint.h>\n"
		"#include \"user_math.h\"\n"
		"#include \"user_math.h\"\n"
		"int double_value(int x) { return x * 2; }\n"
		"int main(void) {\n"
		"\tint32_t total = double_value(USER_MAGIC) + USER_NEG + SEEK_SET;\n"
		"\tprintf(\"promoted=%d eof=%d\\n\", (int) total, EOF);\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	doir_promoted = run_checked(
		[str(CREEK), "--emit-doir", "-I", str(work_dir), str(source_path)],
		work_dir,
		"emit-doir with header promotion",
	).stdout
	if "creek_mod_stdio_h_" not in doir_promoted or "creek_mod_user_math_h_" not in doir_promoted:
		raise RuntimeError("expected promoted `creek_mod_stdio_h_*` and `creek_mod_user_math_h_*` namespaces in DOIR")
	if doir_promoted.count("creek_mod_user_math_h_") < 1 or "export USER_MAGIC" not in doir_promoted:
		raise RuntimeError("expected promoted Tier 1 constant `export USER_MAGIC` in `user_math.h` DOIR module")
	if "export EOF" not in doir_promoted:
		raise RuntimeError("expected promoted Tier 1 constant `export EOF` in `<stdio.h>` DOIR module")

	doir_textual = run_checked(
		[str(CREEK), "--emit-doir", "--no-header-modules", "-I", str(work_dir), str(source_path)],
		work_dir,
		"emit-doir with --no-header-modules",
	).stdout
	if "creek_mod_" in doir_textual:
		raise RuntimeError("unexpected `creek_mod_` namespace when `--no-header-modules` is set")

	bin_promoted = work_dir / "headers_promoted"
	bin_textual = work_dir / "headers_textual"
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), "-I", str(work_dir), str(source_path), "-o", str(bin_promoted)],
		work_dir,
		"compile headers_case promoted",
	)
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), "--no-header-modules", "-I", str(work_dir), str(source_path), "-o", str(bin_textual)],
		work_dir,
		"compile headers_case textual",
	)
	out_promoted = run_checked([str(bin_promoted)], work_dir, "run headers_case promoted").stdout
	out_textual = run_checked([str(bin_textual)], work_dir, "run headers_case textual").stdout
	expected = "promoted=2461 eof=-1\n"
	if out_promoted != expected or out_textual != expected:
		raise RuntimeError(f"header promotion parity mismatch: promoted={out_promoted!r}, textual={out_textual!r}")


def test_recursive_struct(work_dir, cache_dir):
	"""Compiles and runs a self-referential linked list exercising erased recursive struct pointers."""
	source_path = work_dir / "list.c"
	binary_path = work_dir / "list"
	source_path.write_text(
		"#include <stdio.h>\n"
		"struct Node {\n"
		"\tint value;\n"
		"\tstruct Node *next;\n"
		"};\n"
		"int main(void) {\n"
		"\tstruct Node c;\n"
		"\tstruct Node b;\n"
		"\tstruct Node a;\n"
		"\tc.value = 30; c.next = 0;\n"
		"\tb.value = 20; b.next = &c;\n"
		"\ta.value = 10; a.next = &b;\n"
		"\tint sum = 0;\n"
		"\tstruct Node *cursor = &a;\n"
		"\twhile (cursor) {\n"
		"\t\tsum += cursor->value;\n"
		"\t\tcursor = cursor->next;\n"
		"\t}\n"
		"\tprintf(\"list_sum=%d\\n\", sum);\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), str(source_path), "-o", str(binary_path)],
		work_dir,
		"compile list.c",
	)
	output = run_checked([str(binary_path)], work_dir, "run list").stdout
	if output != "list_sum=60\n":
		raise RuntimeError(f"list.c output mismatch: {output!r}")


def test_relocatable_object_abi(work_dir, cache_dir):
	"""Compiles a C library to an ELF `.o` with `-c`, links it with host `cc`, and verifies SysV ABI parity."""
	lib_source = work_dir / "mathlib.c"
	obj_path = work_dir / "mathlib.o"
	host_source = work_dir / "host.c"
	linked_binary = work_dir / "linked_host"

	lib_source.write_text(
		"int creek_add(int a, int b) {\n"
		"\treturn a + b;\n"
		"}\n"
		"int creek_fact(int n) {\n"
		"\tint out = 1;\n"
		"\twhile (n > 1) {\n"
		"\t\tout *= n;\n"
		"\t\t--n;\n"
		"\t}\n"
		"\treturn out;\n"
		"}\n",
		encoding="utf-8",
	)
	host_source.write_text(
		"#include <stdio.h>\n"
		"extern int creek_add(int a, int b);\n"
		"extern int creek_fact(int n);\n"
		"int main(void) {\n"
		"\tprintf(\"add=%d fact=%d\\n\", creek_add(19, 23), creek_fact(6));\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked(
		[str(CREEK), "--module-root", str(cache_dir), "-c", str(lib_source), "-o", str(obj_path)],
		work_dir,
		"compile mathlib.c to .o",
	)
	if not obj_path.is_file() or obj_path.stat().st_size == 0:
		raise RuntimeError("mathlib.o was not produced")

	cc = find_c_compiler()
	if cc is None:
		return
	run_checked([cc, str(host_source), str(obj_path), "-o", str(linked_binary)], work_dir, "link host.c + mathlib.o")
	output = run_checked([str(linked_binary)], work_dir, "run linked_host").stdout
	if output != "add=42 fact=720\n":
		raise RuntimeError(f"linked_host output mismatch: {output!r}")


def test_cli_modes(work_dir):
	"""Exercises `-E`, `-D`, `--syntax`, `--std=c23`, and non-zero failure exit codes."""
	source_path = work_dir / "cli_case.c"
	source_path.write_text(
		"int type = ANSWER;\n"
		"int main(void) { return type; }\n",
		encoding="utf-8",
	)
	pre_out = run_checked([str(CREEK), "-E", "-DANSWER=42", str(source_path)], work_dir, "preprocess -E -D").stdout
	if "int type = 42;" not in pre_out:
		raise RuntimeError(f"unexpected -E output: {pre_out!r}")

	run_checked([str(CREEK), "--syntax", "--std=c23", "-DANSWER=42", str(source_path)], work_dir, "strict C23 --syntax")

	bad_path = work_dir / "bad.c"
	bad_path.write_text("int main( { return 0; }\n", encoding="utf-8")
	failed = subprocess.run([str(CREEK), "--syntax", str(bad_path)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if failed.returncode == 0:
		raise RuntimeError("expected syntax error on bad.c to exit non-zero")


def main():
	"""Runs all Creek end-to-end integration tests, exiting non-zero on the first failure."""
	if not CREEK.is_file():
		print(f"creek_run: binary not found at {CREEK}; build with `dub build --config=creek --compiler=ldc2`", file=sys.stderr)
		return 1

	tests = [
		("hello_stdio", True),
		("header_promotion_and_fallback", True),
		("recursive_struct", True),
		("relocatable_object_abi", True),
		("cli_modes", False),
	]
	handlers = {
		"hello_stdio": test_hello_stdio,
		"header_promotion_and_fallback": test_header_promotion_and_fallback,
		"recursive_struct": test_recursive_struct,
		"relocatable_object_abi": test_relocatable_object_abi,
		"cli_modes": test_cli_modes,
	}

	with tempfile.TemporaryDirectory(prefix="creek-run-") as raw_dir:
		work_dir = pathlib.Path(raw_dir)
		cache_dir = work_dir / "doir_cache"
		cache_dir.mkdir(parents=True, exist_ok=True)
		for name, needs_cache in tests:
			try:
				if needs_cache:
					handlers[name](work_dir, cache_dir)
				else:
					handlers[name](work_dir)
				print(f"creek_run: {name}: ok", flush=True)
			except Exception as error:
				print(f"creek_run: {name}: FAIL: {error}", file=sys.stderr, flush=True)
				return 1

	print(f"creek_run: all {len(tests)}/{len(tests)} integration checks passed.", flush=True)
	return 0


if __name__ == "__main__":
	sys.exit(main())
