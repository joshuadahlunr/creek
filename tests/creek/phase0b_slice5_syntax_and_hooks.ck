// expect: peg=42,99,2,30,17,44,1 or=5,42,-5,1,9 hooks=7,15,21,88,10,20,30,40,99,99,7,3.5,1,0
#include <stdio.h>

typedef struct {
	int x;
} P;

typedef int Tag;

P g_ps[2] = { { .x = 17 }, { .x = 25 } };

struct PBox {
	P item;
	operator P(const Self *self) { return self->item; }
	operator P[](const Self *self) {
		(void) self;
		return g_ps;
	}
};

size_t sum_ptr_slice(int *[] s) {
	size_t total = 0;
	for (size_t i = 0; i < s.length(); ++i)
		total += (size_t) (*s[i]);
	return total;
}

size_t opt_ptr_slice_len(creek::Option(auto *[]) o) {
	return switch (o) {
		case .Value(sl) => sl.length();
		case .None => (size_t) 0;
	};
}

constexpr int match_typedef_arr(constexpr type T) {
	return constexpr switch (T) {
		case P[4] => 44;
		default => 0;
	};
}

[[gnu::weak]] int g_weak_val = 7;
[[gnu::section(".data.custom")]] int g_sec_val = 15;

[[gnu::section(".text.hot")]] int hot_add(int a, int b) {
	return a + b;
}

[[gnu::always_inline]] int inline_scale(int x) {
	return x * 3;
}

[[gnu::noinline]] int noinline_bias(int x) {
	return x + 80;
}

int add_restrict(int * restrict dst, const int * restrict src) {
	*dst += *src;
	return *dst;
}

int dense_switch_signed(int k) {
	int out = 99;
	switch (k) {
	case -2: out = 10; break;
	case -1: out = 20; break;
	case 0: out = 30; break;
	case 1: out = 40; break;
	case 2: out = 50; break;
	default: out = 99; break;
	}
	return out;
}

T gadd(constexpr type T, T a, T b) { return a + b; }
int geq(constexpr type T, T a, T b) { return a == b ? 1 : 0; }

int main(void) {
	int a = 12;
	int b = 30;
	int *[2] ptr_arr = { &a, &b };
	int *[] ptr_slice = ptr_arr;
	size_t s1 = sum_ptr_slice(ptr_slice);

	creek::Option(int *[]) o_ps = .Value(ptr_slice);
	size_t s2 = opt_ptr_slice_len(o_ps);

	PBox box = { .item = { .x = 99 } };
	P conv_p = (P) box;
	P[] conv_sl = (P[]) box;

	auto get_ps = [] P[](void) { return g_ps; };
	P[] lam_sl = get_ps();

	int arr_pat = match_typedef_arr(P[4]);
	int fnptr_ok = sizeof(Tag (*)(int)) == sizeof(void *) ? 1 : 0;

	// `o or {}`, `r or .Ok(...)`, `r or .Error(...)`, `if (case ...)`
	int touched = 5;
	creek::Option(void) none_v = .None;
	none_v or {};
	creek::Result(int, int) err_r = .Error(-1);
	creek::Result(int, int) fb_ok = err_r or .Ok(42);
	creek::Result(int, int) fb_err = err_r or .Error(-5);
	int ok_v = fb_ok or 0;
	int err_v = switch (fb_err) {
		case .Ok(v) => v;
		case .Error(e) => e;
	};
	int cond_and = 0;
	if (case true = 1 && 1) cond_and = 1;
	creek::Option(int) o9 = .Value(9);
	int guard_v = 0;
	if (case .Value(x) if (x > 3) = o9) guard_v = x;

	// DOIR hooks & dense switch & N-Kind ops
	int acc = 5;
	int inc = 16;
	int r_res = add_restrict(&acc, &inc);
	int ni_res = noinline_bias(8);
	int sw_m2 = dense_switch_signed(-2);
	int sw_m1 = dense_switch_signed(-1);
	int sw_0 = dense_switch_signed(0);
	int sw_1 = dense_switch_signed(1);
	int sw_lo = dense_switch_signed(-9);
	int sw_hi = dense_switch_signed(9);
	int gi = gadd(int, 3, 4);
	double gd = gadd(double, 1.25, 2.25);
	int peq1 = geq(int *, &a, &a);
	int peq0 = geq(int *, &a, &b);

	printf("peg=%zu,%d,%zu,%d,%d,%d,%d or=%d,%d,%d,%d,%d hooks=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%.1f,%d,%d\n",
		s1, conv_p.x, s2, (int) (conv_sl[0].x + lam_sl[0].x - 4), lam_sl[0].x, arr_pat, fnptr_ok,
		touched, ok_v, err_v, cond_and, guard_v,
		g_weak_val, g_sec_val, r_res, ni_res,
		sw_m2, sw_m1, sw_0, sw_1, sw_lo, sw_hi,
		gi, gd, peq1, peq0);
	(void) hot_add(1, inline_scale(2));
	return 0;
}
