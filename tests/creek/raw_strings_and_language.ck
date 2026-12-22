// hdet: true
// expect: basic=1,1,1,1,1 multi=1,1,1,1,1 pp=1,1,1,1,1 slice=6,4,3,1,1 lang=42,100,1
#include <stdio.h>
#include <string.h>

#define SHOULD_NOT_EXPAND 999

// 1. Raw-delimited `language "doir" """..."""` at file scope (with unbalanced `{` in comment/string)
language "doir" """
// unbalanced brace } in comment
_raw_t : type = (x: creek.types.c_int) -> creek.types.c_int
_raw_add2 : _raw_t = {
	two_c : creek.types.c_int = 2
	two_r : creek.types.c_int = std.comptime_to_runtime(two_c)
	out : creek.types.c_int = std.integer.add(x, two_r)
	_ : _ = std.return(out)
}
"""

// 2. 4-quote `language "doir" """"...""""` containing a DOIR `"""..."""` raw string with unbalanced `{`
language "doir" """"
_raw_msg : std.null_terminated_string = """{unbalanced"""
""""

// 3. Braced `language "doir" { ... }` containing a DOIR raw string with unbalanced `{`
language "doir" {
	_braced_msg : std.null_terminated_string = """{still_balanced"""
}

[[deprecated("""use "new_api" instead""")]]
int old_helper(void) { return 1; }

int match_raw(const char[] s) {
	return switch (s) {
		case """a\nb""" => 1;
		case """"x """ y"""" => 2;
		default => 0;
	};
}

int use_raw_doir_fn(int x) {
	int out = 0;
	language "doir" """
	// } unbalanced brace inside function-scope raw language block
	_xv : creek.types.c_int = std.pointers.load(x)
	_res : creek.types.c_int = _raw_add2(_xv)
	_ : creek.types.c_int = std.pointers.store(out, _res)
	"""
	return out;
}

int main(void) {
	// Basic DOIR raw strings: verbatim backslashes, quotes, no escape decoding
	const char *r1 = """hello\nworld""";
	const char *r2 = """a "quoted" b ""double"" c""";
	const char *r3 = """"contains """ triple"""";
	const char *r4 = """""contains """" quad""""";
	const char *r5 = """ends with quote"""";

	int b1 = (strcmp(r1, "hello\\nworld") == 0) ? 1 : 0;
	int b2 = (strcmp(r2, "a \"quoted\" b \"\"double\"\" c") == 0) ? 1 : 0;
	int b3 = (strcmp(r3, "contains \"\"\" triple") == 0) ? 1 : 0;
	int b4 = (strcmp(r4, "contains \"\"\"\" quad") == 0) ? 1 : 0;
	int b5 = (strcmp(r5, "ends with quote\"") == 0) ? 1 : 0;

	// Adjacent concatenation, empty 6-quote fallback (`"" "" ""`), and u8 prefix
	const char *cat = "head:" """\nraw""" "!";
	const char *empty6 = """""";
	const char *utf8_raw = u8"""u8\tverbatim""";
	const char *ml = """line1
line2""";
	int m1 = (strcmp(cat, "head:\\nraw!") == 0) ? 1 : 0;
	int m2 = (empty6[0] == '\0') ? 1 : 0;
	int m3 = (strcmp(utf8_raw, "u8\\tverbatim") == 0) ? 1 : 0;
	int m4 = (strcmp(ml, "line1\nline2") == 0) ? 1 : 0;
	int m5 = (match_raw("""a\nb""") == 1 && match_raw(""""x """ y"""") == 2) ? 1 : 0;

	// Preprocessor preservation: comments, `#` directives, macro names, trailing `\` before newline
	const char *pp_raw = """// not a comment
/* also not a comment */
#define NOT_A_MACRO 1
SHOULD_NOT_EXPAND
keep_backslash\
next_line""";
	int p1 = (strstr(pp_raw, "// not a comment") != nullptr) ? 1 : 0;
	int p2 = (strstr(pp_raw, "/* also not a comment */") != nullptr) ? 1 : 0;
	int p3 = (strstr(pp_raw, "#define NOT_A_MACRO 1") != nullptr) ? 1 : 0;
	int p4 = (strstr(pp_raw, "SHOULD_NOT_EXPAND") != nullptr) ? 1 : 0;
	int p5 = (strstr(pp_raw, "keep_backslash\\\nnext_line") != nullptr) ? 1 : 0;

	// Slices, fixed char arrays, `constexpr char[]`, and `sizeof`
	const char[] sl = """ab\ncd""";
	char arr[] = """xyz""";
	constexpr char[] ct_raw = """a\tb""";
	static_assert(sizeof("""xyz""") == 4);
	static_assert(sizeof(arr) == 4);
	int s_eq1 = (strcmp(arr, "xyz") == 0) ? 1 : 0;
	int s_eq2 = (strcmp(ct_raw.pointer(), "a\\tb") == 0 && ct_raw.length() == 4) ? 1 : 0;

	// Raw language blocks
	int l1 = use_raw_doir_fn(40);
	int l2 = use_raw_doir_fn(98);
	int l3 = old_helper();

	printf("basic=%d,%d,%d,%d,%d multi=%d,%d,%d,%d,%d pp=%d,%d,%d,%d,%d slice=%zu,%zu,%zu,%d,%d lang=%d,%d,%d\n",
		b1, b2, b3, b4, b5,
		m1, m2, m3, m4, m5,
		p1, p2, p3, p4, p5,
		sl.length(), sizeof("""xyz"""), strlen(arr), s_eq1, s_eq2,
		l1, l2, l3);
	return 0;
}
