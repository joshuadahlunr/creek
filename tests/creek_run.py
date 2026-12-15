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


def test_control_flow_and_fnptrs(work_dir, cache_dir):
	"""Exercises `switch` fallthrough, nested `switch`, `continue` in `switch`, `goto`, function pointers, and `const` vtables."""
	source_path = work_dir / "cf_fp.c"
	binary_path = work_dir / "cf_fp"
	source_path.write_text(
		"#include <stdio.h>\n"
		"int op_add(int a, int b) { return a + b; }\n"
		"int op_mul(int a, int b) { return a * b; }\n"
		"struct OpEntry { const char *name; int (*fn)(int, int); };\n"
		"static const struct OpEntry vtable[] = {\n"
		"\t{ .name = \"add\", .fn = op_add },\n"
		"\t{ .name = \"mul\", .fn = &op_mul },\n"
		"};\n"
		"int classify(int n) {\n"
		"\tint acc = 0;\n"
		"\tfor (int i = 0; i < n; ++i) {\n"
		"\t\tswitch (i) {\n"
		"\t\tcase 0:\n"
		"\t\tcase 1:\n"
		"\t\t\tacc += 10;\n"
		"\t\t\tbreak;\n"
		"\t\tcase 2:\n"
		"\t\t\tacc += 5;\n"
		"\t\t\tcontinue;\n"
		"\t\tdefault:\n"
		"\t\t\tswitch (i & 1) {\n"
		"\t\t\tcase 0: acc += 1; break;\n"
		"\t\t\tdefault: acc += 2; break;\n"
		"\t\t\t}\n"
		"\t\t\tbreak;\n"
		"\t\t}\n"
		"\t\tacc += 100;\n"
		"\t}\n"
		"\tif (acc > 0) goto finish;\n"
		"\tacc = -1;\n"
		"finish:\n"
		"\treturn acc;\n"
		"}\n"
		"int main(void) {\n"
		"\tint (*f0)(int, int) = vtable[0].fn;\n"
		"\tint (*f1)(int, int) = vtable[1].fn;\n"
		"\tint r = f0(3, 4) + (*f1)(5, 6);\n"
		"\tprintf(\"cf=%d r=%d names=%s,%s\\n\", classify(5), r, vtable[0].name, vtable[1].name);\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(source_path), "-o", str(binary_path)], work_dir, "compile cf_fp.c")
	expected = "cf=428 r=37 names=add,mul\n"
	output = run_checked([str(binary_path)], work_dir, "run cf_fp").stdout
	if output != expected:
		raise RuntimeError(f"cf_fp.c output mismatch: expected {expected!r}, got {output!r}")


def test_initializers_and_statics(work_dir, cache_dir):
	"""Exercises designated, nested, empty `{}`, `char[]`, 2D array, compound literal, `static` local, and relocated global initializers."""
	source_path = work_dir / "inits.c"
	binary_path = work_dir / "inits"
	source_path.write_text(
		"#include <stdio.h>\n"
		"struct Pair { int x; int y; };\n"
		"static int g_nums[4] = { 10, 20, 30, 40 };\n"
		"static int *const g_ptr2 = &g_nums[2];\n"
		"static const struct Pair g_pair = { .y = 9, .x = 4 };\n"
		"static const char g_tag[] = \"ok\";\n"
		"int next_id(void) {\n"
		"\tstatic int counter = 100;\n"
		"\tcounter += 1;\n"
		"\treturn counter;\n"
		"}\n"
		"int main(void) {\n"
		"\tint arr[] = { [2] = 5, 6 };\n"
		"\tint mat[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };\n"
		"\tint zeroed[3] = {};\n"
		"\tchar msg[] = \"hi\";\n"
		"\tstruct Pair p = (struct Pair){ .x = arr[2] + mat[1][2], .y = g_pair.x + g_pair.y };\n"
		"\tint c1 = next_id();\n"
		"\tint c2 = next_id();\n"
		"\tprintf(\"p=%d,%d a=%d,%d z=%d s=%s,%s g=%d c=%d,%d\\n\",\n"
		"\t\tp.x, p.y, arr[0], arr[3], zeroed[1], msg, g_tag, *g_ptr2, c1, c2);\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(source_path), "-o", str(binary_path)], work_dir, "compile inits.c")
	expected = "p=11,13 a=0,6 z=0 s=hi,ok g=30 c=101,102\n"
	output = run_checked([str(binary_path)], work_dir, "run inits").stdout
	if output != expected:
		raise RuntimeError(f"inits.c output mismatch: expected {expected!r}, got {output!r}")


def test_c23_types_qualifiers_and_bitfields(work_dir, cache_dir):
	"""Exercises `alignas`, `thread_local`, `volatile`, `<stdatomic.h>`, signed/unsigned bitfields, and runtime VLAs."""
	source_path = work_dir / "c23_types.c"
	binary_path = work_dir / "c23_types"
	source_path.write_text(
		"#include <stdio.h>\n"
		"#include <stdalign.h>\n"
		"#include <stdatomic.h>\n"
		"alignas(64) int g_aligned64 = 7;\n"
		"thread_local int g_tls = 41;\n"
		"struct Bits { unsigned int a : 3; int b : 5; unsigned int : 0; unsigned int c : 4; };\n"
		"struct SAlign { alignas(64) int v; };\n"
		"int sum_vla(int n) {\n"
		"\tint buf[n];\n"
		"\tfor (int i = 0; i < n; ++i) buf[i] = i + 1;\n"
		"\tint total = 0;\n"
		"\tfor (int i = 0; i < n; ++i) total += buf[i];\n"
		"\treturn total + (int) sizeof(buf);\n"
		"}\n"
		"int main(void) {\n"
		"\talignas(64) int loc64 = 9;\n"
		"\tint al_ok = (((unsigned long) &g_aligned64 % 64) == 0) && (((unsigned long) &loc64 % 64) == 0);\n"
		"\tg_tls += 1;\n"
		"\tvolatile int vol = 12;\n"
		"\tvolatile int *vp = &vol;\n"
		"\t*vp = *vp + 3;\n"
		"\tatomic_int atom = 10;\n"
		"\tint prev = atomic_fetch_add(&atom, 5);\n"
		"\tatom += 2;\n"
		"\t++atom;\n"
		"\tint expected = 18;\n"
		"\tint cas_ok = atomic_compare_exchange_strong(&atom, &expected, 25);\n"
		"\tstruct Bits bf = { .a = 5, .b = -3, .c = 11 };\n"
		"\tbf.a++;\n"
		"\tprintf(\"al=%d sz=%lu tls=%d vol=%d atom=%d,%d,%d bf=%u,%d,%u vla=%d\\n\",\n"
		"\t\tal_ok, (unsigned long) alignof(struct SAlign), g_tls, vol,\n"
		"\t\tprev, cas_ok, atomic_load(&atom), bf.a, bf.b, bf.c, sum_vla(5));\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(source_path), "-o", str(binary_path)], work_dir, "compile c23_types.c")
	expected = "al=1 sz=64 tls=42 vol=15 atom=10,1,25 bf=6,-3,11 vla=35\n"
	output = run_checked([str(binary_path)], work_dir, "run c23_types").stdout
	if output != expected:
		raise RuntimeError(f"c23_types.c output mismatch: expected {expected!r}, got {output!r}")


def test_wide_complex_and_variadics(work_dir, cache_dir):
	"""Exercises `__int128`, `long double` (`f80`), `<complex.h>` arithmetic, and C variadic functions with `va_copy` and `vsnprintf`."""
	source_path = work_dir / "wide_va.c"
	binary_path = work_dir / "wide_va"
	source_path.write_text(
		"#include <stdio.h>\n"
		"#include <stdarg.h>\n"
		"#include <stdint.h>\n"
		"#include <complex.h>\n"
		"long sum_va(int count, ...) {\n"
		"\tva_list ap;\n"
		"\tva_list ap2;\n"
		"\tva_start(ap, count);\n"
		"\tva_copy(ap2, ap);\n"
		"\tlong total = 0;\n"
		"\tfor (int i = 0; i < count; ++i) {\n"
		"\t\ttotal += va_arg(ap, int64_t);\n"
		"\t\ttotal += va_arg(ap2, int64_t);\n"
		"\t}\n"
		"\tva_end(ap2);\n"
		"\tva_end(ap);\n"
		"\treturn total;\n"
		"}\n"
		"int fmt_into(char *buf, size_t cap, const char *fmt, ...) {\n"
		"\tva_list ap;\n"
		"\tva_start(ap, fmt);\n"
		"\tint n = vsnprintf(buf, cap, fmt, ap);\n"
		"\tva_end(ap);\n"
		"\treturn n;\n"
		"}\n"
		"int main(void) {\n"
		"\tunsigned __int128 big = ((unsigned __int128) 1 << 70) + 99;\n"
		"\tunsigned long hi = (unsigned long) (big >> 64);\n"
		"\tunsigned long lo = (unsigned long) big;\n"
		"\tlong double ld_one = 1.0L;\n"
		"\tlong double ld_eps = 1e-18L;\n"
		"\tint f80_ok = (ld_one + ld_eps) > ld_one;\n"
		"\tdouble _Complex z1 = CMPLX(3.0, 4.0);\n"
		"\tdouble _Complex z2 = 1.0 + 2.0 * I;\n"
		"\tdouble _Complex zp = z1 * z2;\n"
		"\tlong va_total = sum_va(4, (int64_t) 10, (int64_t) 20, (int64_t) 30, (int64_t) 40);\n"
		"\tchar line[64];\n"
		"\tfmt_into(line, sizeof(line), \"v=%d:%s\", 7, \"ok\");\n"
		"\tprintf(\"u128=%lu:%lu f80=%d cx=%.0f,%.0f va=%ld fmt=%s\\n\",\n"
		"\t\thi, lo, f80_ok, creal(zp), cimag(zp), va_total, line);\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(source_path), "-o", str(binary_path)], work_dir, "compile wide_va.c")
	expected = "u128=64:99 f80=1 cx=-5,10 va=200 fmt=v=7:ok\n"
	output = run_checked([str(binary_path)], work_dir, "run wide_va").stdout
	if output != expected:
		raise RuntimeError(f"wide_va.c output mismatch: expected {expected!r}, got {output!r}")


def test_modern_c23_features(work_dir, cache_dir):
	"""Exercises `static_assert`, `constexpr`, `auto`, `typeof`/`typeof_unqual`, `_Generic`, `#embed`, and `__has_embed`."""
	data_path = work_dir / "payload.bin"
	data_path.write_bytes(bytes([10, 20, 30, 40, 50, 60]))
	empty_path = work_dir / "empty.bin"
	empty_path.write_bytes(b"")
	source_path = work_dir / "c23_modern.c"
	binary_path = work_dir / "c23_modern"
	source_path.write_text(
		"#include <stdio.h>\n"
		"#define EMBED_CAP 4\n"
		"constexpr int LIMIT = 4;\n"
		"static_assert(LIMIT == 4);\n"
		"static_assert(_Generic(1.0, double: 1, default: 0), \"double generic\");\n"
		"static_assert(sizeof(\"abc\") == 4, \"string literal sizeof\");\n"
		"struct Checked { int a; static_assert(sizeof(int) == 4); };\n"
		"static int side_effects = 0;\n"
		"int bump(void) { side_effects += 1; return 7; }\n"
		"#if __has_embed(\"payload.bin\") != __STDC_EMBED_FOUND__\n"
		"#error payload.bin missing\n"
		"#endif\n"
		"#if __has_embed(\"empty.bin\") != __STDC_EMBED_EMPTY__\n"
		"#error empty.bin not empty\n"
		"#endif\n"
		"#if __has_embed(\"no_such_file.bin\") != __STDC_EMBED_NOT_FOUND__\n"
		"#error missing file reported found\n"
		"#endif\n"
		"int main(void) {\n"
		"\tconstexpr int CASE_VAL = LIMIT * 2;\n"
		"\tint hit = 0;\n"
		"\tswitch (8) { case CASE_VAL: hit = 1; break; default: hit = 0; }\n"
		"\tauto d = 1 + 2.5;\n"
		"\tauto msg = \"ok\";\n"
		"\ttypeof(bump()) unused_val = 99;\n"
		"\tconst volatile int cv = 5;\n"
		"\ttypeof_unqual(cv) plain = cv + 1;\n"
		"\tint g_d = _Generic(d, double: 10, int: 20, default: 30);\n"
		"\tint g_s = _Generic(msg, char *: 40, default: 50);\n"
		"\tconst unsigned char raw[] = {\n"
		"#embed \"payload.bin\" limit(EMBED_CAP) prefix(1,) suffix(,2)\n"
		"\t};\n"
		"\tconst unsigned char empty_arr[] = {\n"
		"#embed \"empty.bin\" if_empty(77)\n"
		"\t};\n"
		"\tprintf(\"hit=%d se=%d uv=%d pl=%d g=%d,%d emb=%lu:%u,%u,%u,%u emp=%u\\n\",\n"
		"\t\thit, side_effects, unused_val, plain, g_d, g_s,\n"
		"\t\t(unsigned long) sizeof(raw), raw[0], raw[1], raw[4], raw[5], empty_arr[0]);\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(source_path), "-o", str(binary_path)], work_dir, "compile c23_modern.c")
	expected = "hit=1 se=0 uv=99 pl=6 g=10,40 emb=6:1,10,40,2 emp=77\n"
	output = run_checked([str(binary_path)], work_dir, "run c23_modern").stdout
	if output != expected:
		raise RuntimeError(f"c23_modern.c output mismatch: expected {expected!r}, got {output!r}")

	bad_assert = work_dir / "bad_sa.c"
	bad_assert.write_text("static_assert(1 == 2, \"expected failure\");\nint main(void) { return 0; }\n", encoding="utf-8")
	failed = subprocess.run([str(CREEK), "--emit-doir", str(bad_assert)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if failed.returncode == 0 or "expected failure" not in failed.stderr:
		raise RuntimeError(f"expected failing static_assert diagnostic, got rc={failed.returncode}, stderr={failed.stderr!r}")


def test_multi_tu_compilation(work_dir, cache_dir):
	"""Compiles and links multiple `.c` translation units in both argument orders with per-TU `static` isolation and shared `extern`s."""
	main_tu = work_dir / "main_tu.c"
	helper_tu = work_dir / "helper_tu.c"
	bin_ab = work_dir / "multi_ab"
	bin_ba = work_dir / "multi_ba"
	main_tu.write_text(
		"#include <stdio.h>\n"
		"extern int shared_state;\n"
		"extern int api_compute(int x);\n"
		"static int priv_val = 100;\n"
		"static int priv_fn(int x) { return x + priv_val; }\n"
		"int main(void) {\n"
		"\tshared_state += 3;\n"
		"\tprintf(\"m=%d a=%d s=%d\\n\", priv_fn(5), api_compute(4), shared_state);\n"
		"\tfflush(stdout);\n"
		"\treturn 0;\n"
		"}\n",
		encoding="utf-8",
	)
	helper_tu.write_text(
		"#include <stdio.h>\n"
		"int shared_state = 7;\n"
		"static int priv_val = 20;\n"
		"static int priv_fn(int x) { return x * priv_val; }\n"
		"int api_compute(int x) { return priv_fn(x) + shared_state; }\n",
		encoding="utf-8",
	)
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(main_tu), str(helper_tu), "-o", str(bin_ab)], work_dir, "compile main_tu + helper_tu")
	run_checked([str(CREEK), "--module-root", str(cache_dir), str(helper_tu), str(main_tu), "-o", str(bin_ba)], work_dir, "compile helper_tu + main_tu")
	expected = "m=105 a=90 s=10\n"
	out_ab = run_checked([str(bin_ab)], work_dir, "run multi_ab").stdout
	out_ba = run_checked([str(bin_ba)], work_dir, "run multi_ba").stdout
	if out_ab != expected or out_ba != expected:
		raise RuntimeError(f"multi-TU output mismatch: ab={out_ab!r}, ba={out_ba!r}")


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


def test_tier34_macro_promotion(work_dir, cache_dir):
	"""Tests Tier 1-4 automatic macro promotion (`constCastFn`, `exprMacroFn`, `runtimeAccessor`, `typeQueryFn`) in DOIR and ELF."""
	header_path = work_dir / "macros_api.h"
	header_path.write_text(
		"#ifndef MACROS_API_H\n"
		"#define MACROS_API_H\n"
		"#define SCALE 10\n"
		"#define MY_U32 unsigned int\n"
		"#define MAKE_U64(c) c ## UL\n"
		"#define SQUARE(x) ((x) * (x))\n"
		"#define MAX2(a, b) ((a) > (b) ? (a) : (b))\n"
		"#define CLAMP(v, lo, hi) ((v) < (lo) ? (lo) : ((v) > (hi) ? (hi) : (v)))\n"
		"#define SIZEOF_T(T) sizeof(T)\n"
		"#define ALIGNOF_T(T) alignof(T)\n"
		"#endif\n",
		encoding="utf-8",
	)
	source_path = work_dir / "tier34_macros.c"
	bin_path = work_dir / "tier34_macros"
	source_path.write_text(
		"#include <stdio.h>\n"
		"#include <stdint.h>\n"
		"#include <errno.h>\n"
		'#include "macros_api.h"\n'
		"int main(void) {\n"
		"    errno = EINVAL;\n"
		"    MY_U32 a = (MY_U32)SQUARE(6);\n"
		"    long b = MAX2(SCALE, 25);\n"
		"    long c = CLAMP(150, 0, 100);\n"
		"    uint64_t u = UINT64_C(42) + MAKE_U64(8);\n"
		'    printf("a=%u b=%ld c=%ld u=%lu sz=%zu al=%zu e=%d\\n",\n'
		"           a, b, c, (unsigned long)u, SIZEOF_T(double), ALIGNOF_T(double), errno);\n"
		"    return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	ir_text = run_checked([str(CREEK), "--emit-doir", str(source_path)], work_dir, "emit DOIR for Tier 3/4 macro promotion").stdout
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

	run_checked([str(CREEK), "--module-root", str(cache_dir), str(source_path), "-o", str(bin_path)], work_dir, "compile tier34_macros")
	output = run_checked([str(bin_path)], work_dir, "run tier34_macros").stdout
	expected = "a=36 b=25 c=100 u=50 sz=8 al=8 e=22\n"
	if output != expected:
		raise RuntimeError(f"tier34_macros mismatch: got {output!r}, expected {expected!r}")


def test_disk_header_cache_and_invalidation(work_dir):
	"""Tests cross-invocation `.creekhdr` header cache reuse, `-c` reuse, `-D` invalidation, and transitive header edit invalidation."""
	disk_root = work_dir / "hdr_disk_cache"
	disk_root.mkdir(parents=True, exist_ok=True)
	leaf_hdr = work_dir / "leaf_cfg.h"
	top_hdr = work_dir / "top_api.h"
	app_src = work_dir / "disk_app.c"
	obj_src = work_dir / "disk_obj.c"

	leaf_hdr.write_text(
		"#ifndef LEAF_CFG_H\n"
		"#define LEAF_CFG_H\n"
		"#ifdef BOOST_MODE\n"
		"#define LEAF_K 500\n"
		"#else\n"
		"#define LEAF_K 100\n"
		"#endif\n"
		"#endif\n",
		encoding="utf-8",
	)
	top_hdr.write_text(
		"#ifndef TOP_API_H\n"
		"#define TOP_API_H\n"
		'#include "leaf_cfg.h"\n'
		"#define COMBINED(x) ((x) + LEAF_K)\n"
		"#endif\n",
		encoding="utf-8",
	)
	app_src.write_text(
		"#include <stdio.h>\n"
		"#include <errno.h>\n"
		'#include "top_api.h"\n'
		"int main(void) {\n"
		"    errno = EINVAL;\n"
		'    printf("v=%d e=%d\\n", COMBINED(7), errno);\n'
		"    return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	obj_src.write_text(
		"#include <stdio.h>\n"
		"#include <errno.h>\n"
		'#include "top_api.h"\n'
		"int get_combined(int x) { return COMBINED(x) + (errno == 0 ? 0 : 1); }\n",
		encoding="utf-8",
	)

	# 1. Cold compilation populates `_creek_headers/*.creekhdr`.
	app1 = work_dir / "disk_app1"
	cold = run_checked([str(CREEK), "--module-root", str(disk_root), "--header-stats", str(app_src), "-o", str(app1)], work_dir, "cold disk cache compile")
	cold_stats = parse_header_stats(cold.stderr)
	if cold_stats["promoted"] < 4 or cold_stats["disk_hits"] != 0:
		raise RuntimeError(f"unexpected cold header stats: {cold_stats}")
	cached_files = list((disk_root / "_creek_headers").glob("*.creekhdr"))
	if len(cached_files) < 4:
		raise RuntimeError(f"expected >=4 .creekhdr files, found {len(cached_files)}")
	if run_checked([str(app1)], work_dir, "run disk_app1").stdout != "v=107 e=22\n":
		raise RuntimeError("unexpected disk_app1 output")

	# 2. Warm second process reuses `.creekhdr` files with zero fresh promotions.
	app2 = work_dir / "disk_app2"
	warm = run_checked([str(CREEK), "--module-root", str(disk_root), "--header-stats", str(app_src), "-o", str(app2)], work_dir, "warm disk cache compile")
	warm_stats = parse_header_stats(warm.stderr)
	if warm_stats["promoted"] != 0 or warm_stats["disk_hits"] < 3:
		raise RuntimeError(f"expected warm disk cache hits with 0 promotions, got {warm_stats}")
	if run_checked([str(app2)], work_dir, "run disk_app2").stdout != "v=107 e=22\n":
		raise RuntimeError("unexpected disk_app2 output")

	# 3. Warm `-c` object compilation reuses the exact same `.creekhdr` files cleanly.
	obj_out = work_dir / "disk_obj.o"
	warm_obj = run_checked([str(CREEK), "-c", "--module-root", str(disk_root), "--header-stats", str(obj_src), "-o", str(obj_out)], work_dir, "warm disk cache -c compile")
	obj_stats = parse_header_stats(warm_obj.stderr)
	if obj_stats["promoted"] != 0 or obj_stats["disk_hits"] < 2:
		raise RuntimeError(f"expected warm -c disk hits, got {obj_stats}")

	# 4. Changing `-DBOOST_MODE=1` invalidates `top_api.h` via propagated `queriedExternalMacros` while keeping `<stdio.h>`/`<errno.h>` warm.
	app_boost = work_dir / "disk_app_boost"
	boosted = run_checked([str(CREEK), "--module-root", str(disk_root), "--header-stats", "-DBOOST_MODE=1", str(app_src), "-o", str(app_boost)], work_dir, "boost macro invalidation compile")
	boost_stats = parse_header_stats(boosted.stderr)
	if boost_stats["promoted"] < 1 or boost_stats["disk_hits"] < 2:
		raise RuntimeError(f"expected partial invalidation on -DBOOST_MODE=1, got {boost_stats}")
	if run_checked([str(app_boost)], work_dir, "run disk_app_boost").stdout != "v=507 e=22\n":
		raise RuntimeError("unexpected disk_app_boost output")

	# 5. Editing transitive grandchild header `leaf_cfg.h` invalidates `top_api.h` cleanly.
	leaf_hdr.write_text(
		"#ifndef LEAF_CFG_H\n"
		"#define LEAF_CFG_H\n"
		"#define LEAF_K 250\n"
		"#endif\n",
		encoding="utf-8",
	)
	app_edited = work_dir / "disk_app_edited"
	edited = run_checked([str(CREEK), "--module-root", str(disk_root), "--header-stats", str(app_src), "-o", str(app_edited)], work_dir, "transitive edit invalidation compile")
	edited_stats = parse_header_stats(edited.stderr)
	if edited_stats["promoted"] < 1 or edited_stats["disk_hits"] < 2:
		raise RuntimeError(f"expected transitive edit invalidation, got {edited_stats}")
	if run_checked([str(app_edited)], work_dir, "run disk_app_edited").stdout != "v=257 e=22\n":
		raise RuntimeError("unexpected disk_app_edited output")


def test_c23_parity_against_gcc(work_dir, cache_dir):
	"""Compiles multi-feature C23 suites and cross-ABI `.o` objects with both Creek and `cc -std=c23`, verifying exact stdout parity."""
	embed_file = work_dir / "parity_payload.bin"
	embed_file.write_bytes(bytes([3, 1, 4, 1, 5, 9, 2, 6]))

	cases = [
		(
			"c_algorithms_control_flow",
			"#include <stdio.h>\n"
			"typedef int (*binop_fn)(int, int);\n"
			"static int op_add(int a, int b) { return a + b; }\n"
			"static int op_mul(int a, int b) { return a * b; }\n"
			"static int side_hits = 0;\n"
			"static int bump(int v) { side_hits += 1; return v; }\n"
			"static void sort_ints(int *arr, int n) {\n"
			"    for (int i = 0; i < n; ++i)\n"
			"        for (int j = i + 1; j < n; ++j)\n"
			"            if (arr[j] < arr[i]) { int t = arr[i]; arr[i] = arr[j]; arr[j] = t; }\n"
			"}\n"
			"static int classify(int x) {\n"
			"    int acc = 0;\n"
			"    switch (x) {\n"
			"        case 1: acc += 10;\n"
			"        case 2: acc += 20; break;\n"
			"        case 3: acc += 30; break;\n"
			"        default: acc = -1; break;\n"
			"    }\n"
			"    return acc;\n"
			"}\n"
			"int main(void) {\n"
			"    int data[6] = {42, -5, 17, 0, 99, 17};\n"
			"    sort_ints(data, 6);\n"
			"    binop_fn ops[2] = {op_add, op_mul};\n"
			"    int sc = (0 && bump(1)) + (1 || bump(2)) + (1 && bump(3));\n"
			"    int found = -1;\n"
			"    for (int r = 0; r < 4; ++r) {\n"
			"        for (int c = 0; c < 4; ++c) {\n"
			"            if (r * 4 + c == 11) { found = r * 10 + c; goto done; }\n"
			"        }\n"
			"    }\n"
			"done:\n"
			'    printf("sorted=%d,%d,%d,%d,%d,%d ops=%d,%d cls=%d,%d,%d sc=%d/%d goto=%d\\n",\n'
			"           data[0], data[1], data[2], data[3], data[4], data[5],\n"
			"           ops[0](7, 8), ops[1](7, 8), classify(1), classify(2), classify(9),\n"
			"           sc, side_hits, found);\n"
			"    return 0;\n"
			"}\n",
		),
		(
			"c_types_bitfields_unions_align",
			"#include <stdio.h>\n"
			"#include <stdalign.h>\n"
			"#include <stdatomic.h>\n"
			"struct Bits { signed int s : 5; unsigned int u : 6; int : 0; unsigned int hi : 4; };\n"
			"union U { int i; unsigned char b[4]; };\n"
			"struct AlignedRec { alignas(32) int tag; double val; };\n"
			"static int next_seq(void) { static int cur = 100; cur += 5; return cur; }\n"
			"static int sum_vla(int n) {\n"
			"    int buf[n];\n"
			"    int total = 0;\n"
			"    for (int i = 0; i < n; ++i) buf[i] = i * i;\n"
			"    for (int i = 0; i < n; ++i) total += buf[i];\n"
			"    return total + (int)(sizeof(buf) / sizeof(int));\n"
			"}\n"
			"int main(void) {\n"
			"    struct Bits bf = { .s = -7, .u = 45, .hi = 11 };\n"
			"    union U u = { .i = 0x01020304 };\n"
			"    alignas(32) struct AlignedRec rec = { .tag = 9, .val = 2.5 };\n"
			"    _Atomic int counter = 10;\n"
			"    int prev = atomic_fetch_add(&counter, 7);\n"
			"    int exp = 17;\n"
			"    bool swapped = atomic_compare_exchange_strong(&counter, &exp, 30);\n"
			"    int emp_arr[3] = {};\n"
			"    int s1 = next_seq();\n"
			"    int s2 = next_seq();\n"
			'    printf("bf=%d,%u,%u u=%u,%u al=%zu/%zu seq=%d,%d vla=%d at=%d,%d,%d emp=%d\\n",\n'
			"           bf.s, bf.u, bf.hi, (unsigned)u.b[0], (unsigned)u.b[3],\n"
			"           alignof(struct AlignedRec), (size_t)((unsigned long)&rec % 32),\n"
			"           s1, s2, sum_vla(6), prev, atomic_load(&counter), (int)swapped,\n"
			"           emp_arr[0] + emp_arr[2]);\n"
			"    return 0;\n"
			"}\n",
		),
		(
			"c_modern_c23_and_wide_abi",
			"#include <stdio.h>\n"
			"#include <stdint.h>\n"
			"#include <stdarg.h>\n"
			"#include <complex.h>\n"
			"#include <errno.h>\n"
			"constexpr int BASE = 12;\n"
			"static_assert(BASE * 3 == 36, \"constexpr math\");\n"
			"static const unsigned char embedded[] = {\n"
			'#embed "parity_payload.bin"\n'
			"};\n"
			"static int sum_va(int count, ...) {\n"
			"    va_list ap, cp;\n"
			"    va_start(ap, count);\n"
			"    va_copy(cp, ap);\n"
			"    int s1 = 0, s2 = 0;\n"
			"    for (int i = 0; i < count; ++i) s1 += va_arg(ap, int);\n"
			"    for (int i = 0; i < count; ++i) s2 += va_arg(cp, int);\n"
			"    va_end(cp);\n"
			"    va_end(ap);\n"
			"    return s1 + s2;\n"
			"}\n"
			"int main(void) {\n"
			"    auto x = BASE + 8;\n"
			"    typeof(x) y = x * 2;\n"
			"    int gen = _Generic(y, int: 1, double: 2, default: 3);\n"
			"    int esum = 0;\n"
			"    for (size_t i = 0; i < sizeof(embedded); ++i) esum += embedded[i];\n"
			"    __int128 big = ((__int128)1000000000LL) * ((__int128)1000000000LL) + 7;\n"
			"    long double ld = 1.5L + 2.25L;\n"
			"    double _Complex z = CMPLX(3.0, 4.0) * CMPLX(1.0, -2.0);\n"
			"    errno = EAGAIN;\n"
			'    printf("xy=%d,%d gen=%d emb=%zu/%d i128=%ld ld=%.2Lf z=%.1f,%.1f va=%d e=%d\\n",\n'
			"           x, y, gen, sizeof(embedded), esum,\n"
			"           (long)(big - ((__int128)1000000000LL) * ((__int128)1000000000LL)),\n"
			"           ld, creal(z), cimag(z), sum_va(4, 1, 2, 3, 4), errno);\n"
			"    return 0;\n"
			"}\n",
		),
	]

	for case_name, source in cases:
		src_path = work_dir / f"parity_{case_name}.c"
		creek_bin = work_dir / f"parity_{case_name}_creek"
		gcc_bin = work_dir / f"parity_{case_name}_gcc"
		src_path.write_text(source, encoding="utf-8")
		run_checked([str(CREEK), "--module-root", str(cache_dir), str(src_path), "-o", str(creek_bin)], work_dir, f"creek compile {case_name}")
		run_checked(["cc", "-std=c23", "-O2", "-Wall", "-Wextra", str(src_path), "-o", str(gcc_bin)], work_dir, f"gcc compile {case_name}")
		creek_out = run_checked([str(creek_bin)], work_dir, f"run creek {case_name}").stdout
		gcc_out = run_checked([str(gcc_bin)], work_dir, f"run gcc {case_name}").stdout
		if creek_out != gcc_out:
			raise RuntimeError(f"C23 parity mismatch in {case_name}: creek={creek_out!r} vs gcc={gcc_out!r}")

	# Cross-compiler `.o` ABI parity (`creek -c` linked with `cc -std=c23`) across wide, complex, variadic, and relocated const globals.
	abi_lib = work_dir / "parity_abi_lib.c"
	abi_obj = work_dir / "parity_abi_lib.o"
	abi_host = work_dir / "parity_abi_host.c"
	abi_bin = work_dir / "parity_abi_bin"
	abi_lib.write_text(
		"#include <stdarg.h>\n"
		"#include <complex.h>\n"
		"static int target_num = 77;\n"
		"int *const abi_target_ptr = &target_num;\n"
		"__int128 creek_add128(__int128 a, __int128 b) { return a + b; }\n"
		"long double creek_fma_ld(long double a, long double b, long double c) { return a * b + c; }\n"
		"double _Complex creek_mul_cd(double _Complex a, double _Complex b) { return a * b; }\n"
		"int creek_sum_va(int n, ...) {\n"
		"    va_list ap;\n"
		"    va_start(ap, n);\n"
		"    int sum = 0;\n"
		"    for (int i = 0; i < n; ++i) sum += va_arg(ap, int);\n"
		"    va_end(ap);\n"
		"    return sum;\n"
		"}\n",
		encoding="utf-8",
	)
	abi_host.write_text(
		"#include <stdio.h>\n"
		"#include <complex.h>\n"
		"extern int *const abi_target_ptr;\n"
		"extern __int128 creek_add128(__int128 a, __int128 b);\n"
		"extern long double creek_fma_ld(long double a, long double b, long double c);\n"
		"extern double _Complex creek_mul_cd(double _Complex a, double _Complex b);\n"
		"extern int creek_sum_va(int n, ...);\n"
		"int main(void) {\n"
		"    __int128 r128 = creek_add128(((__int128)1 << 70) + 5, ((__int128)1 << 70) + 9);\n"
		"    long double rld = creek_fma_ld(2.5L, 4.0L, 1.25L);\n"
		"    double _Complex rz = creek_mul_cd(CMPLX(2.0, 3.0), CMPLX(4.0, -1.0));\n"
		"    int rva = creek_sum_va(5, 10, 20, 30, 40, 50);\n"
		'    printf("ptr=%d i128=%ld ld=%.2Lf z=%.1f,%.1f va=%d\\n",\n'
		"           *abi_target_ptr, (long)(r128 - ((__int128)2 << 70)), rld, creal(rz), cimag(rz), rva);\n"
		"    return 0;\n"
		"}\n",
		encoding="utf-8",
	)
	run_checked([str(CREEK), "-c", "--module-root", str(cache_dir), str(abi_lib), "-o", str(abi_obj)], work_dir, "creek -c parity_abi_lib")
	run_checked(["cc", "-std=c23", "-O2", "-Wall", "-Wextra", str(abi_host), str(abi_obj), "-o", str(abi_bin)], work_dir, "link parity_abi with cc")
	abi_out = run_checked([str(abi_bin)], work_dir, "run parity_abi_bin").stdout
	if abi_out != "ptr=77 i128=14 ld=11.25 z=11.0,10.0 va=150\n":
		raise RuntimeError(f"cross-ABI parity mismatch: got {abi_out!r}")


def test_bitint_rejected(work_dir):
	"""Verifies `_BitInt(N)` types and `wb`/`WB` literal suffixes produce explicit compiler errors."""
	type_case = work_dir / "bitint_type.c"
	type_case.write_text("_BitInt(128) x = 0;\nint main(void) { return 0; }\n", encoding="utf-8")
	res_type = subprocess.run([str(CREEK), "--emit-doir", str(type_case)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if res_type.returncode == 0 or "_BitInt" not in res_type.stderr:
		raise RuntimeError(f"expected _BitInt type error, got rc={res_type.returncode}, stderr={res_type.stderr!r}")

	lit_case = work_dir / "bitint_lit.c"
	lit_case.write_text("int main(void) { return 123wb; }\n", encoding="utf-8")
	res_lit = subprocess.run([str(CREEK), "--emit-doir", str(lit_case)], cwd=work_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
	if res_lit.returncode == 0 or "_BitInt" not in res_lit.stderr:
		raise RuntimeError(f"expected _BitInt literal suffix error, got rc={res_lit.returncode}, stderr={res_lit.stderr!r}")


def test_cli_modes(work_dir):
	"""Exercises `-E`, `-D`, `--syntax`, `--std=c23`, and non-zero failure exit codes."""
	source_path = work_dir / "cli_case.c"
	source_path.write_text(
		"#if !defined(__CREEK__) || !defined(__CREEK_EXTENSIONS__)\n"
		"#error missing __CREEK__ predefined macro\n"
		"#endif\n"
		"int type = ANSWER;\n"
		"#ifdef __CREEK_DIALECT__\n"
		"int dialect_flag = __CREEK_DIALECT__;\n"
		"#endif\n"
		"int main(void) { return type; }\n",
		encoding="utf-8",
	)
	pre_out = run_checked([str(CREEK), "-E", "-DANSWER=42", str(source_path)], work_dir, "preprocess -E -D").stdout
	if "int type = 42;" not in pre_out or "dialect_flag" in pre_out:
		raise RuntimeError(f"unexpected -E output: {pre_out!r}")

	creek_pre = run_checked([str(CREEK), "-E", "--std=creek", "-DANSWER=42", str(source_path)], work_dir, "preprocess --std=creek").stdout
	if "int dialect_flag = 1;" not in creek_pre:
		raise RuntimeError(f"expected __CREEK_DIALECT__ under --std=creek: {creek_pre!r}")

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
		("control_flow_and_fnptrs", True),
		("initializers_and_statics", True),
		("c23_types_qualifiers_and_bitfields", True),
		("wide_complex_and_variadics", True),
		("modern_c23_features", True),
		("multi_tu_compilation", True),
		("tier34_macro_promotion", True),
		("disk_header_cache_and_invalidation", False),
		("c23_parity_against_gcc", True),
		("bitint_rejected", False),
		("cli_modes", False),
	]
	handlers = {
		"hello_stdio": test_hello_stdio,
		"header_promotion_and_fallback": test_header_promotion_and_fallback,
		"recursive_struct": test_recursive_struct,
		"relocatable_object_abi": test_relocatable_object_abi,
		"control_flow_and_fnptrs": test_control_flow_and_fnptrs,
		"initializers_and_statics": test_initializers_and_statics,
		"c23_types_qualifiers_and_bitfields": test_c23_types_qualifiers_and_bitfields,
		"wide_complex_and_variadics": test_wide_complex_and_variadics,
		"modern_c23_features": test_modern_c23_features,
		"multi_tu_compilation": test_multi_tu_compilation,
		"tier34_macro_promotion": test_tier34_macro_promotion,
		"disk_header_cache_and_invalidation": test_disk_header_cache_and_invalidation,
		"c23_parity_against_gcc": test_c23_parity_against_gcc,
		"bitint_rejected": test_bitint_rejected,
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
