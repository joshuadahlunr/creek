// hdet: true
// expect: destr=30,17,45,30 slice=6,0,15,30,42 single=42,42,42,7,99 guard=11,-1,11,6,1 strsw=1,2,2,0 mut=25,38,1252 trail=15 eq=1,1,1,1,1,1,1,1,1 sclit=11,12,18 short=16,10,27,12,77,14 comb=12,1,20,1,44,1 tscope=21 mutsw=15 named=12,34,11

#include <stdio.h>

struct Point {
	int x;
	int y;
};

struct Box {
	int value;
	operator int(const Self *self) { return self->value; }
};

enum union Shape {
	Origin;
	Circle(int radius);
	Rect {
		int w;
		int h;
	};
};

constexpr type Wrapper(constexpr type T) {
	return struct {
		T inner;
		T transform(const Self *self, auto fn) {
			T copy = self->inner;
			return fn(copy);
		}
	};
}

int sum_slice(const int[] xs) {
	int total = 0;
	for (auto x : xs) total += x;
	return total;
}

Box make_box_ret(int v) { return { .value = v }; }
Box make_box_desig(int v) { return { .value = v }; }
int take_box(Box b) { return b.value; }
Point make_point_desig(int a, int b) { return { .x = a, .y = b }; }
Box keep_block_box(Box b) { return b; }

int match_str(const char[] s) {
	return switch (s) {
		case "hi" => 1;
		case "a" | "b" => 2;
		default => 0;
	};
}

int add_trailing(int a, int b,) { return a + b; }

int *persistent_counter(void) {
	int *p = &(static int){ 10 };
	*p += 1;
	return p;
}

const int *static_ro_triplet(void) { return (static const int[]){ 3, 6, 9 }; }

int sq_short(int x) { return x * x; }
int dbl_short(int x) { return x * 2; }
constexpr int cube_short(int x) { return x * x * x; }
static_assert(cube_short(3) == 27);

struct RectArea {
	int w;
	int h;
	int area(const Self *self) { return self->w * self->h; }
};

struct CounterIter {
	int cur;
	int limit;
	creek::Option(int) operator next(Self *self) {
		if (self->cur >= self->limit) return .None;
		int out = self->cur;
		self->cur = out + 1;
		return .Value(out);
	}
};

creek::Option(int) checked_double(int x) { return x > 0 ? creek::Option(int)::Value(x * 2) : creek::Option(int)::None; }
creek::Result(int, int) checked_add10(int x) { return x > 0 ? creek::Result(int, int)::Ok(x + 10) : creek::Result(int, int)::Error(-x); }

int main(void) {
	// 1.1 Range-for destructuring (enumerate, structs, enumerate_mutable)
	int arr[3] = { 10, 20, 30 };
	int d_enum = 0;
	for (auto { .index, .value } : creek::enumerate(arr))
		d_enum += (int)index * 5 + value - 15;
	Point pts[2] = { { 3, 4 }, { 5, 5 } };
	int d_pts = 0;
	for (auto { .x, .y = yy } : pts) d_pts += x + yy;
	int arr_m[3] = { 1, 2, 3 };
	for (auto { .index, .value } : creek::enumerate_mutable(arr_m))
		*value += (int)index * 10 + 3;
	int d_mut_sum = arr_m[0] + arr_m[1] + arr_m[2];
	int col_sums[2] = {};
	int col_i = 0;
	for (auto { .x, .y } : pts) {
		col_sums[col_i] = x * 2 + y;
		col_i += 1;
	}
	int d_col = col_sums[0] + col_sums[1] + 5;

	// 1.2 Target-typed braced slice literals
	int sl1 = sum_slice({ 1, 2, 3 });
	int sl2 = sum_slice({});
	const int[] local_sl = { 4, 5, 6 };
	int sl3 = sum_slice(local_sl);
	local_sl = { 10, 20 };
	int sl4 = sum_slice(local_sl);
	int sl5 = sum_slice({ 42 });

	// 1.3 Target-typed designated struct literals
	int sg1 = make_box_ret(42).value;
	int sg2 = make_box_desig(42).value;
	int sg3 = take_box({ .value = 42 });
	Point pt_tail = make_point_desig(3, 4);
	int sg4 = pt_tail.x + pt_tail.y;
	Box existing = { 99 };
	int sg5 = keep_block_box(existing).value;

	// 1.4 Explicit guards on if/while (case ...) and unparenthesized && scrutinees
	creek::Option(int) o11 = .Value(11);
	creek::Option(int) o3 = .Value(3);
	int g1 = 0;
	if (case .Value(x) if (x > 5 && x < 20) = o11) g1 = x;
	int g2 = -1;
	if (case .Value(x) if (x > 5) = o3) g2 = x;
	int g3 = 0;
	if (case .Value(x) if (x > 5) = o11) g3 = x;
	CounterIter ci = { 1, 10 };
	int g4 = 0;
	while (case .Value(v) if (v < 4) = ci->operator next()) g4 += v;
	int g5 = 0;
	if (case true = 1 && 1) g5 = 1;

	// 1.5 Runtime switch on const char[] slices
	int sw1 = match_str("hi");
	int sw2 = match_str("a");
	int sw3 = match_str("b");
	int sw4 = match_str("other");

	// 1.6 Pointer range-for + reverse_mutable
	int base[3] = { 4, 7, 11 };
	int p_enum_sum = 0;
	for (const auto *item : creek::enumerate(base))
		p_enum_sum += (int)item->index + item->value;
	int rev_arr[3] = { 2, 5, 12 };
	for (auto *p : creek::reverse_mutable(rev_arr))
		*p *= 2;
	int rev_sum = rev_arr[0] + rev_arr[1] + rev_arr[2];
	int rev_order = 0;
	for (auto *p : creek::reverse_mutable(rev_arr))
		rev_order = rev_order * 10 + (*p / 2);

	// 1.7 Trailing commas
	creek::Option(int,) trail_opt = .Value(15);
	int tr1 = add_trailing(10, 5,) + (trail_opt.is_value() ? 0 : 100);

	// 2.1 enum union structural == / != and .Variant RHS/LHS
	creek::Option(int) oa = .Value(7);
	creek::Option(int) ob = .None;
	Shape s1 = .Rect { .w = 3, .h = 4 };
	Shape s2 = .Rect { .w = 3, .h = 4 };
	Shape s3 = .Rect { .w = 3, .h = 5 };
	creek::Option(creek::Option(int)) n1 = .Value(.Value(9));
	creek::Option(creek::Option(int)) n2 = .Value(.Value(9));
	creek::Option(void) ov1 = .Value;
	creek::Option(int) oarr1[2] = { .Value(1), .None };
	creek::Option(int) oarr2[2] = { .Value(1), .None };
	const creek::Option(int)[] os1 = oarr1;
	const creek::Option(int)[] os2 = oarr2;
	int eq1 = (ob == .None) ? 1 : 0;
	int eq2 = (.None == ob) ? 1 : 0;
	int eq3 = (oa == .Value(7)) ? 1 : 0;
	int eq4 = (oa != .Value(8)) ? 1 : 0;
	int eq5 = (s1 == s2 && s1 != s3) ? 1 : 0;
	int eq6 = (s1 == .Rect { .w = 3, .h = 4 }) ? 1 : 0;
	int eq7 = (n1 == n2) ? 1 : 0;
	int eq8 = (ov1 == .Value) ? 1 : 0;
	int eq9 = (os1 == os2) ? 1 : 0;

	// 2.2 C23 (static ...) compound literals
	int sc1 = *persistent_counter();
	int sc2 = *persistent_counter();
	const int *ro = static_ro_triplet();
	int sc3 = ro[0] + ro[1] + ro[2];

	// 2.3 Explicit-return functions, type-namespace fns, conversion ops, lambdas
	RectArea ra = { 3, 4 };
	Box conv_b = { 77 };
	auto lam_short = [](int x) { return x * 2; };
	auto gen_short = [](auto x) { return x + 1; };
	int ar1 = sq_short(4);
	int ar2 = dbl_short(5);
	int ar3 = cube_short(3);
	int ar4 = ra.area();
	int ar5 = (int)conv_b;
	int ar6 = lam_short(6) + gen_short(1);

	// 2.4 Idiomatic `?.` chaining, `or` fallback, and `.map_error`
	int c1 = creek::Option(int)::Value(6)?.checked_double() or -1;
	int c2 = creek::Option(int)::Value(-2)?.checked_double().is_none() ? 1 : 0;
	int c3 = creek::Result(int, int)::Ok(10)?.checked_add10() or -1;
	int c4 = creek::Result(int, int)::Error(9)?.checked_add10().unwrap_error() == 9 ? 1 : 0;
	int c5 = creek::Result(int, int)::Error(22).map_error([](int e) { return e * 2; }).unwrap_error();
	int c6 = (creek::Result(int, int)::Ok(5).map_error([](int e) { return e * 2; }) or -1) == 5 ? 1 : 0;

	// 3.1 T scoping in deferred/generic type-namespace function
	Wrapper(int) w = { 20 };
	int ts1 = w.transform([](int x) { return x + 1; });

	// 3.2 Mutable switch bindings
	int ms1 = switch (10) {
		case v => b_ms: {
			v += 5;
			break b_ms v;
		}
	};

	// 3.5 Inline-struct field patterns on multi-field enum union variants
	Shape rs = .Rect { .w = 3, .h = 4 };
	int np1 = switch (rs) {
		case .Rect { .w, .h } => w * h;
		default => 0;
	};
	int np2 = switch (rs) {
		case .Rect { .h = hh, .w = ww } => ww * 10 + hh;
		default => 0;
	};
	int np3 = switch (rs) {
		case .Rect { .w = *pw } => b_np: {
			*pw += 8;
			break b_np *pw;
		}
		default => 0;
	};

	printf("destr=%d,%d,%d,%d slice=%d,%d,%d,%d,%d single=%d,%d,%d,%d,%d guard=%d,%d,%d,%d,%d strsw=%d,%d,%d,%d mut=%d,%d,%d trail=%d eq=%d,%d,%d,%d,%d,%d,%d,%d,%d sclit=%d,%d,%d short=%d,%d,%d,%d,%d,%d comb=%d,%d,%d,%d,%d,%d tscope=%d mutsw=%d named=%d,%d,%d\n",
		d_enum, d_pts, d_mut_sum, d_col,
		sl1, sl2, sl3, sl4, sl5,
		sg1, sg2, sg3, sg4, sg5,
		g1, g2, g3, g4, g5,
		sw1, sw2, sw3, sw4,
		p_enum_sum, rev_sum, rev_order,
		tr1,
		eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9,
		sc1, sc2, sc3,
		ar1, ar2, ar3, ar4, ar5, ar6,
		c1, c2, c3, c4, c5, c6,
		ts1, ms1, np1, np2, np3);
	return 0;
}
