// hdet: true
// expect: def=31,26,12,17,12,12,5.50,15,15,25,21,8,5,9,6
// expect: ct=42,42,12,21,105
// expect: err=52,24,107,8,99,77
// expect: ctor=11,22,33,44,55,1,2,3
// expect: glob=7,11,77,60,3,7
// expect: void=1,0,1,1,0,9,1,18,1,5
// expect: dot=12,12,10,20,10
// expect: slice=6,25,14
// expect: tname=int|const int *|const char[]|int[4]|Point|creek::Option(int)|1
// expect: diag=1

#include <stdio.h>
#include <string.h>

struct Point {
	int x;
	int y;

	int shift(const Self *self, int dx = 10) {
		return self->x + self->y + dx;
	}
};

constexpr Point make_point(int x, int y) {
	Point p = { .x = x, .y = y };
	return p;
}

// 1. Default function parameters (`F-Default`)
int add_def(int a, int b = 10, int c = 20) {
	return a + b + c;
}

int proto_def(int x, int y = 7);
int proto_def(int x, int y) {
	return x + y;
}

constexpr int ct_add_def(int a, int b = 8) {
	return a + b;
}

int ov_def(int a, int b = 5) { return a + b; }
double ov_def(double a, double b = 0.5) { return a + b; }

T scale_def(constexpr type T, T x, int factor = 3) { return x * factor; }

constexpr type Pair(constexpr type T, constexpr type U = int) {
	return struct {
		T first;
		U second;
	};
}

int point_sum_def(Point base = { .x = 2, .y = 3 }) {
	return base.x + base.y;
}

int opt_sum_def(creek::Option(int) o = .Value(9)) {
	return o or 0;
}

// 2. Dual-stage `constexpr` functions (including 0-param) + `[[creek::comptime_only]]`
constexpr int magic(void) { return 42; }
constexpr int triple(int n) { return n * 3; }

[[creek::comptime_only]]
constexpr int ct_only(int n) { return n + 100; }

static_assert(magic() == 42);
static_assert(triple(4) == 12);
static_assert(ct_add_def(4) == 12);
static_assert(ct_only(5) == 105);

// 3. `or (auto e)` explicit error binding
creek::Result(int, int) fail_code(int code) { return .Error(code); }
creek::Result(int, int) ok_val(int v) { return .Ok(v); }

int test_err_block(int code) {
	int v = fail_code(code) or (auto e) {
		return e + 10;
	};
	return v;
}

int test_err_return(int code) {
	int v = fail_code(code) or (int e) return e * 2;
	return v;
}

int test_err_nested(void) {
	int outer = fail_code(90) or (auto outer_e) {
		int inner = fail_code(5) or (auto ie) ie + 4;
		return outer_e + inner;
	};
	return outer;
}

int test_err_opt_inside_res(void) {
	creek::Option(int) none = .None;
	int v = fail_code(77) or (const auto err_code) {
		int x = none or return err_code;
		return x;
	};
	return v;
}

// 4. Generic type-constructor deduction (`Option(auto)`, `Box(auto)`, `Result(auto, E)`)
constexpr type Box(constexpr type T) {
	return struct {
		T value;
	};
}

int unwrap_or_zero(creek::Option(auto) opt) {
	int r = (int)(opt or 0);
	return r;
}

int peek_box(const Box(auto) *b) {
	return (int)b->value;
}

int extract_res(creek::Result(auto, int) r) {
	return (int)(r or -1);
}

int unwrap_boxed_opt(Box(creek::Option(auto)) bo) {
	return (int)(bo.value or 0);
}

int rank_opt(creek::Option(int) o) { (void)o; return 1; }
int rank_opt(creek::Option(auto) o) { (void)o; return 2; }
int rank_opt(auto o) { (void)o; return 3; }

// 5. `constexpr` aggregate / slice / `enum union` globals + chained reads
constexpr Point GP = make_point(3, 4);
constexpr auto GP_AUTO = make_point(5, 6);
constexpr creek::Option(int) GO = .Value(77);
constexpr const int[] GS = { 10, 20, 30 };

static_assert(GP.x == 3 && GP.y == 4);
static_assert(GP_AUTO.x + GP_AUTO.y == 11);
constexpr int GP_SUM = GP.x + GP.y;
static_assert(GP_SUM == 7);

// 6. Scoped `void` unit payloads
constexpr type Maybe(constexpr type T) {
	return enum union {
		Empty;
		Has(T val);

		T get_or_trap(const Self *self) {
			return switch (*self) {
				case .Has(v) => v;
				case .Empty => creek::panic("empty");
			};
		}
	};
}

void forward_void_opt(creek::Option(void) o) {
	switch (o) {
		case .Value(v) => return v;
		case .None => return;
	}
}

// 7. Mandatory leading-dot unification + inline-struct variants
enum Color { RED = 10, GREEN = 20, BLUE = 30 };

enum union Shape {
	Origin;
	Rect {
		int w;
		int h;
	};
};

int rect_area(Shape s) {
	return switch (s) {
		case .Origin => 0;
		case .Rect { .w, .h } => w * h;
	};
}

int color_arrow(Color c) {
	return switch (c) {
		case .RED => 10;
		case Color::GREEN => 20;
		case .BLUE => 30;
	};
}

int color_c23_colon(Color c) {
	switch (c) {
		case RED: return 10;
		case GREEN: return 20;
		default: return 30;
	}
	return 0;
}

// 9. `creek::overload_set` 0-arg + flattening
int ov_i(int x) { return x + 1; }
int ov_ii(int a, int b) { return a + b; }

// 10. `creek::type_name(T)` in `constexpr switch`
constexpr int classify_type(constexpr type T) {
	return constexpr switch (creek::type_name(T)) {
		case "int" => 1;
		case "Point" => 2;
		default => 0;
	};
}

static_assert(classify_type(int) == 1);
static_assert(classify_type(Point) == 2);

int sum_slice(const int[] s) {
	int acc = 0;
	for (int x : s) acc += x;
	return acc;
}

int main(void) {
	// 1. Default params
	int d1 = add_def(1);
	int d2 = add_def(1, 5);
	int d3 = add_def(1, 5, 6);
	int d4 = proto_def(10);
	constexpr int d5_ct = ct_add_def(4);
	int rt4 = 4;
	int d5_rt = ct_add_def(rt4);
	double d6 = ov_def(5.0);
	int d7 = ov_def(10);
	Point pt = { .x = 2, .y = 3 };
	int d8 = pt.shift();
	int d9 = pt.shift(20);
	int d10 = scale_def(7);
	Pair(int) pr = { .first = 3, .second = 5 };
	int d11 = pr.first + pr.second;
	int d12 = point_sum_def();
	int d13 = opt_sum_def();
	int (*fp_add)(int, int, int) = add_def;
	int d14 = fp_add(1, 2, 3);
	printf("def=%d,%d,%d,%d,%d,%d,%.2f,%d,%d,%d,%d,%d,%d,%d,%d\n",
		d1, d2, d3, d4, d5_ct, d5_rt, d6, d7, d8, d9, d10, d11, d12, d13, d14);

	// 2. Dual-stage `constexpr`
	int rt7 = 7;
	constexpr int ct_m = magic();
	int rt_m = magic();
	constexpr int ct_t = triple(4);
	int rt_t = triple(rt7);
	constexpr int ct_o = ct_only(5);
	printf("ct=%d,%d,%d,%d,%d\n", ct_m, rt_m, ct_t, rt_t, ct_o);

	// 3. `or (auto e)` explicit error binding
	int e1 = test_err_block(42);
	int e2 = test_err_return(12);
	int e3 = fail_code(7) or (auto e) (e + 100);
	auto e4_res = fail_code(7) or (auto e) creek::Result(int, int)::Error(e + 1);
	int e4 = e4_res.unwrap_error();
	int e5 = test_err_nested();
	int e6 = test_err_opt_inside_res();
	printf("err=%d,%d,%d,%d,%d,%d\n", e1, e2, e3, e4, e5, e6);

	// 4. `Option(auto)` / `Box(auto)` / `Result(auto, E)`
	creek::Option(int) oi = .Value(11);
	creek::Option(long) ol = .Value(22L);
	Box(int) bi = { .value = 33 };
	creek::Result(int, int) ri = .Ok(44);
	Box(creek::Option(int)) boi = { .value = .Value(55) };
	int r1 = rank_opt(oi);
	int r2 = rank_opt(ol);
	int r3 = rank_opt(123);
	printf("ctor=%d,%d,%d,%d,%d,%d,%d,%d\n",
		unwrap_or_zero(oi), unwrap_or_zero(ol), peek_box(&bi),
		extract_res(ri), unwrap_boxed_opt(boi), r1, r2, r3);

	// 5. `constexpr` globals
	int gs_sum = sum_slice(GS);
	printf("glob=%d,%d,%d,%d,%d,%d\n",
		GP.x + GP.y, GP_AUTO.x + GP_AUTO.y, GO.unwrap(), gs_sum, GP.x, GP_SUM);

	// 6. Scoped `void` unit payloads
	creek::Option(void) ov_ok = .Value(creek::nothing);
	creek::Option(void) ov_no = .None;
	forward_void_opt(ov_ok);
	ov_ok.unwrap();
	auto rv_ok = ov_ok.ok_or(9);
	auto rv_err = ov_no.ok_or(9);
	rv_ok.unwrap();
	auto rv_back = rv_ok.to_option();
	auto rv_mapped = rv_err.map_error([](int e) { return e * 2; });
	Maybe(void) mv = .Has(creek::nothing);
	mv.get_or_trap();
	Maybe(int) mi = .Has(5);
	printf("void=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
		ov_ok.is_value() ? 1 : 0,
		ov_no.is_value() ? 1 : 0,
		rv_ok.is_ok() ? 1 : 0,
		rv_err.is_error() ? 1 : 0,
		rv_err.is_ok() ? 1 : 0,
		rv_err.unwrap_error(),
		rv_back.is_value() ? 1 : 0,
		rv_mapped.unwrap_error(),
		(mv == .Has) ? 1 : 0,
		mi.get_or_trap());

	// 7. Leading-dot unification + inline-struct variants
	Shape sh1 = .Rect { .w = 3, .h = 4 };
	Shape sh2 = Shape::Rect { .h = 4, .w = 3 };
	printf("dot=%d,%d,%d,%d,%d\n",
		rect_area(sh1), rect_area(sh2),
		color_arrow(.RED), color_arrow(Color::GREEN),
		color_c23_colon(RED));

	// 8. Array & VLA-to-slice reassignment + 9. `overload_set()` 0-arg
	int a1[3] = { 1, 2, 3 };
	int a2[2] = { 10, 15 };
	int vlen = 4;
	int vla[vlen];
	vla[0] = 2; vla[1] = 3; vla[2] = 4; vla[3] = 5;
	const int[] sl = a1;
	int s_sum1 = sum_slice(sl);
	sl = a2;
	int s_sum2 = sum_slice(sl);
	sl = vla;
	int s_sum3 = sum_slice(sl);
	auto empty_ov = creek::overload_set();
	auto full_ov = creek::overload_set(empty_ov, ov_i, ov_ii);
	creek::assert(full_ov(4) == 5 && full_ov(2, 3) == 5);
	printf("slice=%d,%d,%d\n", s_sum1, s_sum2, s_sum3);

	// 10. `creek::type_name(T)`
	printf("tname=%s|%s|%s|%s|%s|%s|%d\n",
		creek::type_name(int),
		creek::type_name(const int *),
		creek::type_name(const char[]),
		creek::type_name(int[4]),
		creek::type_name(Point),
		creek::type_name(creek::Option(int)),
		classify_type(int));

	// 11. `creek::assert` & `creek::debug_assert`
	creek::assert(1 + 1 == 2);
	creek::assert(s_sum3 == 14, "vla slice sum");
	creek::debug_assert(2 + 2 == 4);
	creek::debug_assert(d1 == 31, "default arg sum");
	constexpr {
		creek::assert(magic() == 42, "magic comptime check");
	}
	printf("diag=1\n");
	return 0;
}
