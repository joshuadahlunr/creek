// hdet: true
// expect: chain=24,11 noreturn=10,20,30,40,50,60 cstr=1,2,2,3,4,0,0,5,1,2 seq=1,1,1,1,1,1,1,1,1,1,1,1 range=10,20,30|22,20,0,0,0,0|50|52|12,12,12 next=42,15,6,10 winit=15,70,3 cparam=8,4 ptr=1,1,1,1,1,1 ct=4,8,4,8,77,4 multi=30,15 nothing=5,1
#include <stdio.h>
#include <stdlib.h>

// 1. Multi-line `.` / `->` / `?.` / `?->` chaining
struct InnerVal {
	int n;
	int bump(const Self *self, int k) { return self->n + k; }
};

struct OuterVal {
	InnerVal *inner;
};

creek::Option(OuterVal) fetch_outer(int ok, OuterVal v) {
	if (ok) return .Value(v);
	return .None;
}

int scale_two(int x) { return x * 2; }

// 2. `[[noreturn]]` / `_Noreturn` / `creek::unreachable()` / `creek::panic()`
[[noreturn]] void custom_panic(void) {
	creek::panic("unreachable path");
}

_Noreturn void c_noreturn_halt(void) {
	__builtin_unreachable();
}

int use_noreturn_paths(int ok, const int *p) {
	creek::Option(int) o = ok ? creek::Option(int)::Value(10) : creek::Option(int)::None;
	creek::Result(int, int) r = ok ? creek::Result(int, int)::Ok(20) : creek::Result(int, int)::Error(-1);
	if (!ok) custom_panic();
	int a = 10;
	int b = switch (o) {
		case .Value(v) => v + 10;
		case .None => creek::panic("empty");
	};
	int cv = o or custom_panic();
	int c = cv + 20;
	int dv = r or c_noreturn_halt();
	int d = dv + 20;
	const int *q = p or abort();
	int ev = o or { creek::unreachable(); };
	int e = ev + *q;
	int fv = o or __builtin_trap();
	int f = fv + 50;
	return a + b + c + d + e + f;
}

// 3. Runtime & constexpr `switch` on `creek::from_cstr(arg)` (explicit C-string slice view)
constexpr int match_cstr(const char *arg) {
	if (arg == nullptr) return 4;
	return switch (creek::from_cstr(arg)) {
		case "--help" => 1;
		case "--version" | "-v" => 2;
		case "" => 3;
		case "hi" => 5;
		default => 0;
	};
}

static_assert(match_cstr("--help") == 1);
static_assert(match_cstr("-v") == 2);
static_assert(match_cstr("") == 3);
static_assert(match_cstr(nullptr) == 4);
static_assert(match_cstr("high") == 0);
static_assert(match_cstr("h") == 0);

// 4. Structural `==` / `!=` on plain structs (nested, bitfields, fixed arrays, slices, Option(Struct), override)
struct Point {
	int x;
	int y;
};

struct Rect {
	Point origin;
	Point size;
};

struct PackedBits {
	unsigned int a : 4;
	unsigned int b : 4;
};

struct FixedWrap {
	int vals[3];
};

struct SliceWrap {
	const int[] data;
};

struct KeyOnly {
	int key;
	int meta;
	bool operator==(const Self *self, KeyOnly rhs) {
		return self->key == rhs.key;
	}
};

// 5 & 6. `operator next` + `operator for`, and `next` as an ordinary identifier
struct LinkedNode {
	int value;
	LinkedNode *next;
};

int use_next_ident(int next) {
	return next + 1;
}

struct CustomIter {
	int cur;
	int limit;
	creek::Option(int) operator next(Self *self) {
		if (self->cur >= self->limit) return .None;
		int v = self->cur;
		self->cur = v + 1;
		return .Value(v);
	}
};

struct CustomRange {
	int lo;
	int hi;
	CustomIter operator for(const Self *self) {
		return (CustomIter){ .cur = self->lo, .limit = self->hi };
	}
};

// 7. Scoped `while (init; cond)` helper
int pull_next(int *cursor, const int[] src) {
	if (*cursor >= (int)src.length()) return 0;
	int v = src[*cursor];
	*cursor += 1;
	return v;
}

// 8. `T[] a` (slice) vs `T a[]` (C23 pointer decay)
size_t c_param_size(int a[]) {
	return sizeof(a);
}

size_t creek_slice_len(const int[] a) {
	return a.length();
}

// 10. `constexpr type` aliases
constexpr type MyInt = int;
constexpr type MyIntPtr = const int *;
constexpr type MyWord = constexpr switch (sizeof(void *)) {
	case 8 => long;
	default => int;
};

struct AliasBox {
	constexpr type Elem = int;
	Elem value;
};

// 11. Multi-field `enum union` inline-struct variants & patterns
enum union Geom {
	Empty;
	Dot(int v);
	Line {
		int x1;
		int y1;
		int x2;
		int y2;
	};
};

// 12. `creek::nothing` and `return void_expr;`
void add_five(int *p) {
	*p += 5;
}

void forward_void_call(int *p) {
	return add_five(p);
}

void ret_nothing(void) {
	return creek::nothing;
}

int main(void) {
	// 1. Multi-line chaining & mandatory `;` unary `*` safety
	InnerVal iv = { .n = 7 };
	OuterVal ov = { .inner = &iv };
	int ch1 = fetch_outer(1, ov)
		?.inner
		?->bump(5)
		.unwrap()
		.scale_two();
	int target_val = 3;
	int *pw = &target_val;
	int ch2 = blk_ch: {
		*pw += 8;
		break blk_ch *pw;
	};

	// 2. `[[noreturn]]` diverging paths
	int forty = 40;
	int nr_sum = use_noreturn_paths(1, &forty);
	creek::Option(int) ok10 = .Value(10);
	int nr1 = 10;
	int nr2 = ok10 or creek::panic("boom");
	int nr3_v = ok10 or c_noreturn_halt();
	int nr3 = nr3_v + 20;
	int nr4_v = ok10 or abort();
	int nr4 = nr4_v + 30;
	int nr5_v = ok10 or { creek::unreachable(); };
	int nr5 = nr5_v + 40;
	int nr6 = nr_sum - 150;

	// 3. Runtime `switch` on `creek::from_cstr(const char *)` and `creek::from_cstr(char *)`
	const char *s_help = "--help";
	const char *s_ver = "--version";
	const char *s_v = "-v";
	const char *s_empty = "";
	const char *s_null = nullptr;
	const char *s_high = "high";
	const char *s_h = "h";
	const char *s_hi = "hi";
	char mut_buf[8] = "go";
	char *mut_p = mut_buf;
	int cs_mut = switch (creek::from_cstr(mut_p)) {
		case "go" => 1;
		default => 0;
	};
	int cs_ct = match_cstr("-v");

	// 4. Structural `==` / `!=` on plain structs
	Point p1 = { 3, 4 };
	Point p2 = { 3, 4 };
	Point p3 = { 3, 5 };
	Rect r1 = { { 1, 2 }, { 3, 4 } };
	Rect r2 = { { 1, 2 }, { 3, 4 } };
	Rect r3 = { { 1, 2 }, { 3, 9 } };
	PackedBits b1 = { .a = 3, .b = 5 };
	PackedBits b2 = { .a = 3, .b = 5 };
	PackedBits b3 = { .a = 3, .b = 6 };
	FixedWrap fw1 = { { 1, 2, 3 } };
	FixedWrap fw2 = { { 1, 2, 3 } };
	FixedWrap fw3 = { { 1, 2, 9 } };
	int sa[2] = { 7, 8 };
	int sb[2] = { 7, 8 };
	SliceWrap sw1 = { sa };
	SliceWrap sw2 = { sb };
	creek::Option(Point) op1 = .Value(p1);
	creek::Option(Point) op2 = .Value(p2);
	Point parr1[2] = { p1, p3 };
	Point parr2[2] = { p2, p3 };
	const Point[] psl1 = parr1;
	const Point[] psl2 = parr2;
	KeyOnly k1 = { .key = 9, .meta = 1 };
	KeyOnly k2 = { .key = 9, .meta = 999 };
	int eq1 = (p1 == p2) ? 1 : 0;
	int eq2 = (p1 != p3) ? 1 : 0;
	int eq3 = (r1 == r2 && r1 != r3) ? 1 : 0;
	int eq4 = (b1 == b2 && b1 != b3) ? 1 : 0;
	int eq5 = (fw1 == fw2 && fw1 != fw3) ? 1 : 0;
	int eq6 = (sw1 == sw2) ? 1 : 0;
	int eq7 = (op1 == op2) ? 1 : 0;
	int eq8 = (op1 == .Value((Point){ 3, 4 })) ? 1 : 0;
	int eq9 = (op1 != .Value((Point){ 3, 5 })) ? 1 : 0;
	int eq10 = (psl1 == psl2) ? 1 : 0;
	int eq11 = (k1 == k2) ? 1 : 0;
	int eq12 = (!(k1 != k2)) ? 1 : 0;

	// 5. Composable `creek::enumerate` + stepped/descending `creek::range`
	int rev_src[3] = { 10, 20, 30 };
	int rev_out[3] = {};
	for (auto { .index, .value } : creek::enumerate(creek::reverse(rev_src))) {
		rev_out[2 - index] = value;
	}
	int rng_desc = 0;
	for (int x : creek::range(10, 0, -3)) rng_desc += x;
	int rng_asc = 0;
	for (int x : creek::range(0, 10, 2)) rng_asc += x;
	int rng_e1 = 0;
	for (int x : creek::range(5, 5, 1)) rng_e1 += x;
	int rng_e2 = 0;
	for (int x : creek::range(5, 0, 1)) rng_e2 += x;
	int rng_e3 = 0;
	for (int x : creek::range(0, 5, -1)) rng_e3 += x;
	int rng_e4 = 0;
	for (int x : creek::range(0, 5, 0)) rng_e4 += x;
	int enum_rng = 0;
	for (auto { .index, .value } : creek::enumerate(creek::range(10, 0, -2))) {
		enum_rng += (int)index * 2 + value;
	}
	int enum_custom = 0;
	for (auto { .index, .value } : creek::enumerate((CustomRange){ .lo = 10, .hi = 14 })) {
		enum_custom += (int)index + value;
	}
	int rmut[3] = { 10, 11, 12 };
	for (auto { .index, .value } : creek::enumerate(creek::reverse_mutable(rmut))) {
		*value += (int)index;
	}

	// 6. `next` as ordinary identifier + `operator next` / `operator for` UFCS
	int next = 41;
	int nxt1 = use_next_ident(next);
	LinkedNode ln2 = { .value = 10, .next = nullptr };
	LinkedNode ln1 = { .value = 5, .next = &ln2 };
	int nxt2 = ln1.value + ln1.next->value;
	CustomIter ci = { .cur = 1, .limit = 4 };
	int nxt3 = 0;
	while (case .Value(v) = ci->operator next()) nxt3 += v;
	auto cr_it = ((CustomRange){ .lo = 1, .hi = 5 }).operator for();
	int nxt4 = 0;
	while (case .Value(v) = cr_it->operator next()) nxt4 += v;

	// 7. Scoped `while (init; cond)`
	int wsrc[5] = { 1, 2, 3, 4, 5 };
	int wcur = 0;
	int wsum = 0;
	while (int n = pull_next(&wcur, wsrc); n > 0) {
		wsum += n;
	}
	static_assert(!compiles(n));
	int wsrc2[4] = { 2, 7, 9, 1 };
	int wcur2 = 0;
	int wdef = 0;
	int whit = -1;
	while (int k = pull_next(&wcur2, wsrc2); k > 0) {
		defer wdef += 1;
		if (k == 7) { whit = k * 10; break; }
	}
	static_assert(!compiles(k));
	wdef += 1;

	// 8. `T a[]` (C pointer) vs `T[] a` (Creek slice)
	int pvals[4] = { 1, 2, 3, 4 };
	size_t cp_sz = c_param_size(pvals);
	size_t sl_ln = creek_slice_len(pvals);

	// 9. `.pointer()` and `creek::pointer(x)`
	const int[] s_ro = pvals;
	int[] s_rw = pvals;
	int vn = 2;
	int vla[vn];
	vla[0] = 11;
	vla[1] = 22;
	constexpr char[] ct_str = "abc";
	const char[] lit_str = "xyz";
	int pt1 = (s_ro.pointer() == &pvals[0] && creek::pointer(s_ro) == &pvals[0]) ? 1 : 0;
	int pt2 = (s_rw.pointer() == &pvals[0]) ? 1 : 0;
	int pt3 = (pvals.pointer() == &pvals[0] && creek::pointer(pvals) == &pvals[0]) ? 1 : 0;
	int pt4 = (vla.pointer() == &vla[0] && creek::pointer(vla) == &vla[0]) ? 1 : 0;
	int pt5 = (lit_str.pointer()[0] == 'x') ? 1 : 0;
	int pt6 = (ct_str.pointer()[0] == 'a' && creek::pointer("hi")[1] == 'i') ? 1 : 0;

	// 10. `constexpr type` aliases
	AliasBox ab = { .value = 77 };
	creek::Option(int)::ValueType ovt = 4;
	MyInt mi = 1;
	MyIntPtr mip = &mi;
	(void) mip;

	// 11. Multi-field `enum union` inline-struct patterns
	Geom g = .Line { .x1 = 2, .y1 = 3, .x2 = 5, .y2 = 10 };
	int ml1 = switch (g) {
		case .Line { .x1, .y1, .x2 = ex, .y2 = ey } => (ex - x1) * (ey - y1) + 9;
		case .Dot(v) => v;
		case .Empty => 0;
	};
	switch (g) {
		case .Line { .x1 = *px, .x2 = *px2 } => {
			*px += 8;
			*px2 += 0;
		}
		default => {}
	}
	int ml2 = switch (g) {
		case .Line { .x1, .x2 } => x1 + x2;
		default => 0;
	};

	// 12. `creek::nothing` and `return void_expr;`
	int nacc = 0;
	forward_void_call(&nacc);
	ret_nothing();
	creek::Option(void) ov_ok = .Value;
	switch (ov_ok) {
		case .Value => creek::nothing;
		case .None => creek::unreachable();
	}
	int noth_ok = 1;

	printf("chain=%d,%d noreturn=%d,%d,%d,%d,%d,%d cstr=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d seq=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d range=%d,%d,%d|%d,%d,%d,%d,%d,%d|%d|%d|%d,%d,%d next=%d,%d,%d,%d winit=%d,%d,%d cparam=%zu,%zu ptr=%d,%d,%d,%d,%d,%d ct=%zu,%zu,%zu,%zu,%d,%d multi=%d,%d nothing=%d,%d\n",
		ch1, ch2,
		nr1, nr2 + 10, nr3, nr4, nr5, nr6,
		match_cstr(s_help), match_cstr(s_ver), match_cstr(s_v), match_cstr(s_empty), match_cstr(s_null), match_cstr(s_high), match_cstr(s_h), match_cstr(s_hi), cs_mut, cs_ct,
		eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9, eq10, eq11, eq12,
		rev_out[0], rev_out[1], rev_out[2],
		rng_desc, rng_asc, rng_e1, rng_e2, rng_e3, rng_e4,
		enum_rng, enum_custom,
		rmut[0], rmut[1], rmut[2],
		nxt1, nxt2, nxt3, nxt4,
		wsum, whit, wdef,
		cp_sz, sl_ln,
		pt1, pt2, pt3, pt4, pt5, pt6,
		sizeof(MyInt), sizeof(MyIntPtr), sizeof(AliasBox::Elem), sizeof(MyWord), ab.value, ovt,
		ml1, ml2,
		nacc, noth_ok);
	return 0;
}
