// hdet: true
// expect: ints=8,4,8,1 arr=10,10,21 es=1,2,3,20 eu=0,10,30,24,40,1 or=52,44,109,99 ed=0,321,123,0,50,21,0,10 ufcs=15,100,200,18 ded=9,4.5,4.5,12,14 cmp=1,1,1,1,1 attr=1,1,10,99,1 cstr=2,1
#include <stdio.h>

// 1. Headerless fixed-width integers + size_t + ptrdiff_t (no <stdint.h>/<stddef.h>)
static_assert(sizeof(uint8_t) == 1);
static_assert(sizeof(int32_t) == 4);
static_assert(sizeof(uint64_t) == 8);
static_assert(sizeof(size_t) == sizeof(void *));
static_assert(sizeof(ptrdiff_t) == sizeof(void *));
static_assert(sizeof(uintptr_t) == sizeof(void *));

// 2. Prefix fixed-size array types `T[N]`
int sum4_ptr(const int[4] *p) {
	return (*p)[0] + (*p)[1] + (*p)[2] + (*p)[3];
}

// 3. `enum struct` scoped enums
enum struct Color : uint8_t {
	Red = 1,
	Green = 2,
	Blue = 3,
};

enum struct Status {
	Ok = 0,
	Err = 1,
};

namespace Color {
	int weight(Color c) {
		return switch (c) {
			case .Red => 10;
			case .Green => 20;
			case .Blue => 30;
		};
	}
}

static_assert(sizeof(Color) == 1);
static_assert(!compiles { int bad_c = Color::Red; });
static_assert(!compiles(Color::Red + 1));
static_assert(!compiles(Color::Red == Status::Ok));

// 4. Inline-struct `enum union` variants with default fields + constexpr variant splicing
constexpr int ENABLE_BOX = 1;

enum union Shape {
	Origin;
	Circle(int r);
	Rect {
		int w;
		int h = 10;
	};
	constexpr if (ENABLE_BOX) {
		Square(int side);
	}
};

int shape_area(Shape s) {
	return switch (s) {
		case .Origin => 0;
		case .Circle(r) => r * 2;
		case .Rect { .w, .h } => w * h;
		case .Square(side) => side * side;
	};
}

// 5. `or (auto e)` / `or (Err e)` + pointer null-coalescing `or`
struct MyErr {
	int code;
};

creek::Result(int, MyErr) fail_err(int c) {
	if (c < 0) return .Error({ .code = -c });
	return .Ok(c);
}

int or_err_block(int c) {
	int v = fail_err(c) or (auto e) {
		return e.code + 10;
	};
	return v;
}

int or_err_jump(int c) {
	int v = fail_err(c) or (MyErr e) return e.code * 2;
	return v;
}

int or_err_nested(void) {
	int outer = fail_err(-100) or (auto oe) {
		int inner = fail_err(-5) or (const auto ie) ie.code + 4;
		return oe.code + inner;
	};
	return outer;
}

// 6. `error defer` and `error defer (auto e)`
int g_ed_log = 0;

creek::Result(int, MyErr) ed_result_fn(int mode) {
	defer g_ed_log = g_ed_log * 10 + 1;
	error defer g_ed_log = g_ed_log * 10 + 2;
	error defer (auto e) {
		g_ed_log = g_ed_log * 10 + e.code;
	}
	if (mode == 1) return .Error({ .code = 3 });
	if (mode == 2) {
		int v = fail_err(-3) or return;
		return .Ok(v);
	}
	return .Ok(mode);
}

creek::Result(int, MyErr) ed_nested_disarm(int fail_inside, int fail_after) {
	{
		error defer (auto e) {
			g_ed_log += e.code * 10;
		}
		if (fail_inside) return .Error({ .code = 5 });
	}
	if (fail_after) return .Error({ .code = 9 });
	return .Ok(1);
}

creek::Option(int) ed_option_fn(int ok) {
	defer g_ed_log = g_ed_log * 10 + 1;
	error defer g_ed_log = g_ed_log * 10 + 2;
	if (!ok) return .None;
	return .Value(42);
}

creek::Result(int, int) ed_loop_disarm(void) {
	for (int i : 0..<3) {
		error defer g_ed_log += 100;
		if (i == 1) continue;
		if (i == 2) break;
	}
	return .Error(-1);
}

// 7. `->` mutating UFCS vs `.` read-only UFCS + overload selection
struct Counter {
	int val;

	int peek(const Self *self) { return self->val; }
	void add(Self *self, int d) { self->val += d; }

	int which(Self *self) { (void)self; return 100; }
	int which(const Self *self) { (void)self; return 200; }
};

// 8. Deduced leading `constexpr type T` parameters
T pick_max(constexpr type T, T a, T b) {
	return a > b ? a : b;
}

U map_val(constexpr type T, constexpr type U, T x, U (*fn)(T)) {
	return fn(x);
}

int dbl_i(int x) { return x * 2; }

// 10. `operator<=>` comparison synthesis
struct Ver {
	int major;
	int minor;

	bool operator==(const Self *self, Ver o) {
		return self->major == o.major && self->minor == o.minor;
	}
	int operator<=>(const Self *self, Ver o) {
		if (self->major != o.major) return self->major < o.major ? -1 : 1;
		if (self->minor != o.minor) return self->minor < o.minor ? -1 : 1;
		return 0;
	}
};

// 11. `creek::has_attribute` & `creek::get_attribute`
[[creek::attribute(creek::target::type | creek::target::function)]]
struct Tag {};

[[creek::attribute(creek::target::field)]]
struct Range {
	int lo;
	int hi;
};

struct [[Tag]] Widget {
	[[Range(10, 99)]] int width;
	int height;
};

[[Tag]]
int tagged_fn(void) { return 1; }

static_assert(creek::has_attribute(Widget, Tag));
static_assert(creek::has_attribute(Widget::width, Range));
static_assert(!creek::has_attribute(Widget::height, Range));
static_assert(creek::has_attribute(tagged_fn, Tag));

int main(void) {
	// 1. Headerless fixed-width ints
	size_t sz = sizeof(uint64_t);
	uint32_t u32 = 4;
	int64_t i64 = 8;
	uint8_t u8 = 1;

	// 2. Prefix `T[N]` arrays
	int[4] arr4 = { 1, 2, 3, 4 };
	const int[4] *arr4_p = &arr4;
	int arr_sum1 = arr4[0] + arr4[1] + arr4[2] + arr4[3];
	int arr_sum2 = sum4_ptr(arr4_p);
	int[2][3] mat = { { 1, 2, 3 }, { 4, 5, 6 } };
	int mat_sum = 0;
	for (int r : 0..<2) {
		for (int c : 0..<3) mat_sum += mat[r][c];
	}

	// 3. `enum struct`
	Color c1 = .Red;
	Color c2 = Color::Green;
	Color c3 = .Blue;
	int cw = c2.weight();

	// 4. Inline-struct `enum union`
	Shape sh0 = .Origin;
	Shape sh1 = .Circle(5);
	Shape sh2 = .Rect { .w = 3 };
	Shape sh3 = Shape::Rect { .w = 4, .h = 6 };
	Shape sh4 = .Square(6);
	switch (sh4) {
		case .Square(*side) => *side += 0;
		default => {}
	}
	Shape sh2_mut = sh2;
	switch (sh2_mut) {
		case .Rect { .w = *pw } => *pw += 1;
		default => {}
	}
	int eu_eq = (sh2 == .Rect { .w = 3, .h = 10 }) ? 1 : 0;

	// 5. `or (auto e)` + pointer `or`
	int oe1 = or_err_block(-42);
	int oe2 = or_err_jump(-22);
	int oe3 = or_err_nested();
	int fb_val = 99;
	const int *null_p = nullptr;
	const int *picked_p = null_p or &fb_val;
	int oe4 = *picked_p;

	// 6. `error defer` & `error defer (auto e)`
	g_ed_log = 0;
	auto ed_ok = ed_result_fn(7);
	int ed1 = (ed_ok.is_ok() && g_ed_log == 1) ? 0 : 999;

	g_ed_log = 0;
	auto ed_e1 = ed_result_fn(1);
	(void)ed_e1;
	int ed2 = g_ed_log; // LIFO: error defer (e=3) -> 3, error defer -> 2, defer -> 1 => 321

	g_ed_log = 0;
	auto ed_e2 = ed_result_fn(2);
	(void)ed_e2;
	// Propagation via `or return` also runs error defer (e=3) -> 3, error defer -> 2, defer -> 1 => 321
	int ed3 = (g_ed_log == 321) ? 123 : g_ed_log;

	g_ed_log = 0;
	auto ed_d1 = ed_nested_disarm(0, 1);
	(void)ed_d1;
	int ed4 = g_ed_log; // inner error defer disarmed before outer error -> 0

	g_ed_log = 0;
	auto ed_d2 = ed_nested_disarm(1, 0);
	(void)ed_d2;
	int ed5 = g_ed_log; // inner error fired while active -> 50

	g_ed_log = 0;
	auto ed_o1 = ed_option_fn(0);
	(void)ed_o1;
	int ed6 = g_ed_log; // error defer (2), then defer (1) => 21

	g_ed_log = 0;
	auto ed_o2 = ed_option_fn(1);
	(void)ed_o2;
	int ed7 = (g_ed_log == 1) ? 0 : g_ed_log;

	g_ed_log = 0;
	auto ed_lp = ed_loop_disarm();
	(void)ed_lp;
	int ed8 = (g_ed_log == 0) ? 10 : g_ed_log;

	// 7. `->` mutating UFCS
	Counter ctr = { .val = 10 };
	ctr->add(5);
	static_assert(!compiles(ctr.add(1)));
	static_assert(!compiles(ctr->peek()));
	static_assert(!compiles(ctr->val));
	int u_val = ctr.peek();
	int u_mut = ctr->which();
	int u_ro = ctr.which();
	creek::Option(Counter) opt_ctr = .Value({ .val = 10 });
	opt_ctr?->add(8);
	static_assert(!compiles(opt_ctr?.add(1)));
	int u_opt = opt_ctr?.peek() or 0;

	// 8. Deduced leading `constexpr type T`
	int dm1 = pick_max(3, 9);
	double dm2 = pick_max(2.5, 4.5);
	double dm3 = pick_max(double, 3, 4.5);
	static_assert(!compiles(pick_max(3, 4.5)));
	int dm4 = 7 .pick_max(12);
	int dm5 = map_val(7, dbl_i);

	// 10. `operator<=>` comparison synthesis
	Ver v1 = { .major = 1, .minor = 2 };
	Ver v2 = { .major = 1, .minor = 5 };
	int cmp1 = (v1 != v2) ? 1 : 0;
	int cmp2 = (v1 < v2) ? 1 : 0;
	int cmp3 = (v1 <= v1) ? 1 : 0;
	int cmp4 = (v2 > v1) ? 1 : 0;
	int cmp5 = (v2 >= v1) ? 1 : 0;

	// 11. `creek::has_attribute` & `creek::get_attribute`
	int a_type = creek::has_attribute(Widget, Tag) ? 1 : 0;
	int a_field = creek::has_attribute(Widget::width, Range) ? 1 : 0;
	Range r_attr = creek::get_attribute(Widget::width, Range);
	int a_fn = creek::has_attribute(tagged_fn, Tag) ? 1 : 0;

	// 9. `creek::from_cstr(p)` content switch
	const char *flag = "--fast";
	int cs1 = switch (creek::from_cstr(flag)) {
		case "--slow" => 1;
		case "--fast" => 2;
		default => 0;
	};
	int cs2 = (creek::from_cstr("abc") == "abc") ? 1 : 0;

	printf("ints=%zu,%u,%lld,%u arr=%d,%d,%d es=%d,%d,%d,%d eu=%d,%d,%d,%d,%d,%d or=%d,%d,%d,%d ed=%d,%d,%d,%d,%d,%d,%d,%d ufcs=%d,%d,%d,%d ded=%d,%.1f,%.1f,%d,%d cmp=%d,%d,%d,%d,%d attr=%d,%d,%d,%d,%d cstr=%d,%d\n",
		sz, u32, (long long)i64, (unsigned)u8,
		arr_sum1, arr_sum2, mat_sum,
		(int)c1, (int)c2, (int)c3, cw,
		shape_area(sh0), shape_area(sh1), shape_area(sh2), shape_area(sh3), shape_area(sh2_mut), eu_eq,
		oe1, oe2, oe3, oe4,
		ed1, ed2, ed3, ed4, ed5, ed6, ed7, ed8,
		u_val, u_mut, u_ro, u_opt,
		dm1, dm2, dm3, dm4, dm5,
		cmp1, cmp2, cmp3, cmp4, cmp5,
		a_type, a_field, r_attr.lo, r_attr.hi, a_fn,
		cs1, cs2);
	return 0;
}
