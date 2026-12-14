#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pe>=0.6"]
# ///
"""Validates `creek.peg` against an executable corpus of C23, Creek extension, preprocessor, and negative syntax cases.

Usage: uv run tests/grammar_test.py
"""

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import creek_grammar

ACCEPT_TRANSLATION_UNITS = [
	(
		"c23_literals_and_types",
		"""
		constexpr int mask = 0b1010'0101u;
		constexpr long long big = 1'000'000'000LL;
		constexpr _BitInt(24) packed = 0x12'34'56wb;
		constexpr double ratio = 0x1.8p+1;
		constexpr _Decimal64 dec = 3.14dd;
		constexpr char ch = u8'A';
		void *empty_ptr = nullptr;
		bool flag = true && !false;
		static_assert(sizeof(int) >= 2);
		static_assert(alignof(double) >= 1, "aligned");
		""",
	),
	(
		"c23_enums_attributes_typeof_auto",
		"""
		enum Color : unsigned char {
			RED = 0,
			GREEN [[deprecated("use emerald")]] = 1,
			BLUE = 2,
		};

		struct [[gnu::packed]] Header {
			alignas(8) unsigned int magic;
			unsigned short flags : 4;
			unsigned short version : 12;
		};

		[[nodiscard]] int compute(int, double) {
			auto value = 42;
			typeof(value) copy = {};
			typeof_unqual(const int) plain = (static const int){ 7 };
			int arr[3] = { [0] = 1, [2] = 3 };
			int sel = _Generic(value, int: 1, default: 0);
			return copy + plain + arr[0] + sel;
		}

		int variadic_c23(...) {
		done:
		}
		""",
	),
	(
		"c23_compound_literals_and_vla_params",
		"""
		struct Pair { int first; int second; };
		void fill(int count, double data[static restrict const count]) {
			struct Pair item = (struct Pair){ .first = 1, .second = 2 };
			data[0] = (double)(item.first + item.second);
		}
		""",
	),
	(
		"creek_expression_blocks_and_if",
		"""
		int choose(int flag, int left, int right) {
			int direct = if (flag) left else right;
			int blocked = if (flag > 1) {
				int doubled = left * 2;
				doubled + 1
			} else {
				right - 1
			};
			int local = {
				int step = direct + blocked;
				step * 3
			};
			return local;
		}
		""",
	),
	(
		"creek_expression_loops_collection_and_break",
		"""
		int loop_forms(int count, const int *items, int target) {
			int squares[4] = for (int i = 0; i < 4; i++) {
				i * i
			};
			int *dynamic_values = for (int i = 0; i < count; i++) {
				items[i] + 1
			};
			int found = while (count > 0) {
				count--;
				if (items[count] == target) break count;
			} else -1;
			int retry = do {
				if (found >= 0) break found;
			} while (false) else 0;
			return squares[2] + dynamic_values[0] + retry;
		}
		""",
	),
	(
		"creek_defer_statements",
		"""
		void close_fd(int fd);
		void unlock_all(void);
		int read_resource(int fd) {
			defer close_fd(fd);
			defer {
				unlock_all();
			}
			if (fd < 0) return -1;
			return 0;
		}
		""",
	),
	(
		"creek_comptime_and_generics",
		"""
		comptime int fib(int n) {
			return if (n <= 1) n else fib(n - 1) + fib(n - 2);
		}

		comptime int table_size = fib(8);
		int buffer[comptime fib(6)];

		comptime type Vec(comptime type Element) {
			return struct {
				Element *data;
				unsigned long length;
			};
		}

		comptime type IntPtr = type(int *);

		T pick_max(comptime type T, T left, T right) {
			comptime if (sizeof(T) >= 4) {
				return if (left > right) left else right;
			} else {
				return left;
			}
		}

		comptime if (sizeof(void *) == 8) {
			typedef long word_t;
		} else {
			typedef int word_t;
		}

		void use_generics(void) {
			Vec(int) numbers = {};
			int best = pick_max(int, 10, 20);
			comptime for (int i = 0; i < 3; i++) {
				best += i;
			}
			int computed = comptime {
				int acc = 1;
				acc + 2
			};
			(void)numbers;
			(void)best;
			(void)computed;
		}
		""",
	),
	(
		"creek_namespaces_using_import_and_doir",
		"""
		import "std/math.doir" as doir_math;

		namespace engine::math {
			struct Vec2 {
				float x;
				float y;
			};

			float dot(Vec2 a, Vec2 b) {
				return a.x * b.x + a.y * b.y;
			}
		}

		namespace em = engine::math;
		using engine::math::Vec2;
		using Scalar = float;

		doir {
			export answer : std.i32 = 42
		}

		float run_math(void) {
			using namespace em;
			Vec2 u = { .x = 1.0f, .y = 2.0f };
			Vec2 v = { .x = 3.0f, .y = 4.0f };
			Scalar direct = em::dot(u, v);
			Scalar global_call = ::engine::math::dot(u, v);
			return direct + global_call + doir_math::sin(0.0f);
		}
		""",
	),
	(
		"strict_c23_underscore_aliases",
		"""
		_Namespace util {
			_Comptime int limit = 4;
		}
		_Using util::limit;
		_Doir {
			noop : () -> void = {}
		}
		void cleanup(void);
		int strict_example(int as) {
			_Defer cleanup();
			return as + limit;
		}
		""",
	),
	(
		"c23_complex_declarators_bitfields_switch_and_atomics",
		"""
		void (*signal_fn(int sig, void (*handler)(int)))(int);
		_Atomic(int *) atomic_ptr;
		unsigned long long int wide = 18'446'744'073'709'551'615ull;
		_Complex double z = 1.0 + 2.0;

		struct FlexPacket {
			int tag : 4;
			int : 0;
			comptime if (sizeof(void *) == 8) {
				long payload;
			} else {
				int payload;
			}
			unsigned char data[];
		};

		int classify(int code) {
			switch (code) {
			case 0:
				[[fallthrough]];
			case 1:
				return 10;
			default:
				return 0;
			}
		}
		""",
	),
	(
		"creek_chained_if_expr_forever_loop_and_doir_strings",
		"""
		doir {
			// braces inside comments } { and strings "}" stay balanced
			msg : std.c_string = "literal } { braces"
		}

		int sign_and_find(int x) {
			int sign = if (x > 0) 1 else if (x < 0) -1 else 0;
			int hit = for (;;) {
				break sign;
			};
			int deep = (((((((((1 + 2) * 3) - 4) / 5) << 1) & 0xff) | 1) ^ 2));
			return hit + deep;
		}
		""",
	),
]

REJECT_TRANSLATION_UNITS = [
	("unclosed_block", "int f(void) { return 1;"),
	("missing_semicolon", "int x = 1 int y = 2;"),
	("bad_attribute", "[[deprecated(]] int x;"),
	("bad_namespace_path", "namespace a:::b { int x; }"),
	("empty_doir_unclosed", "doir { x : std.i32 = 1"),
	("trailing_garbage", "int x = 1; @@@"),
]

ACCEPT_PREPROCESSING = [
	(
		"c23_directives",
		"""#include <stdint.h>
#include "local.hk"
#embed "blob.bin" limit(64)
#define ADD(a, b) ((a) + (b))
#define LOG(fmt, ...) printf(fmt, __VA_ARGS__)
#ifdef __STDC_VERSION__
#elifdef CREEK_VERSION
#elifndef NO_EXT
#else
#warning "fallback"
#endif
#pragma once
int main(void) { return ADD(1, 2); }
""",
	),
]


def has_rule(node, rule_name):
	"""Returns True when `node` or any descendant has rule name `rule_name`."""
	if node.name == rule_name:
		return True
	return any(has_rule(child, rule_name) for child in node.nodes)


def run_suite(parser, cases, expect_match):
	"""Runs `(name, source)` grammar cases against `parser` and returns the failure count."""
	failures = 0
	for name, source in cases:
		matched = creek_grammar.parse_text(parser, source) is not None
		if matched != expect_match:
			expected = "accept" if expect_match else "reject"
			actual = "accepted" if matched else "rejected"
			print(f"FAIL {name}: expected {expected}, got {actual}", file=sys.stderr)
			failures += 1
		else:
			print(f"  ok {name}")
	return failures


def check_ast_shapes(parser):
	"""Verifies key Creek constructs parse into their intended grammar rules and returns the failure count."""
	checks = [
		("import \"std/io.doir\" as io;", "import_declaration"),
		("namespace a::b { int x; }", "namespace_declaration"),
		("using namespace a::b;", "using_declaration"),
		("doir { x : std.i32 = 1 }", "doir_block"),
		("void f(void) { defer f(); }", "defer_statement"),
		("int f(int c) { return if (c) 1 else 2; }", "if_expression"),
		("int f(void) { return for (;;) { break 1; }; }", "loop_expression"),
		("comptime type Vec(comptime type T) { return struct { T *p; }; }", "function_definition"),
	]
	failures = 0
	for source, expected_rule in checks:
		tree = creek_grammar.parse_text(parser, source)
		if tree is None or not has_rule(tree, expected_rule):
			print(f"FAIL shape {expected_rule}: {source}", file=sys.stderr)
			failures += 1
		else:
			print(f"  ok shape {expected_rule}")
	return failures


def main():
	"""Validates `creek.peg` on translation-unit, AST-shape, and preprocessing corpora."""
	tu_parser = creek_grammar.load(start="translation_unit")
	pp_parser = creek_grammar.load(start="preprocessing_file")

	print("Testing translation_unit accept cases:")
	failures = run_suite(tu_parser, ACCEPT_TRANSLATION_UNITS, True)
	print("Testing translation_unit reject cases:")
	failures += run_suite(tu_parser, REJECT_TRANSLATION_UNITS, False)
	print("Testing AST rule shapes:")
	failures += check_ast_shapes(tu_parser)
	print("Testing preprocessing_file accept cases:")
	failures += run_suite(pp_parser, ACCEPT_PREPROCESSING, True)

	if failures:
		print(f"\n{failures} grammar case(s) failed.", file=sys.stderr)
		return 1
	total = len(ACCEPT_TRANSLATION_UNITS) + len(REJECT_TRANSLATION_UNITS) + len(ACCEPT_PREPROCESSING) + 8
	print(f"\nAll {total} grammar cases passed.")
	return 0


if __name__ == "__main__":
	sys.exit(main())
