// expect: slice_param=10,15,24 vla=3,3,18,18,1,22 gen=10,10,24,5,4,30 eq=1,0,0,1,0,1,1,1,1,0 sub=1,2,20,30,1,0,0,0,0 meta=2
// hdet: true
#include <stdio.h>

struct Pair {
	int a;
	int b;
	bool operator==(const Self *self, Pair rhs) {
		return self->a == rhs.a && self->b == rhs.b;
	}
};

int sum_slice_param(int[] a) {
	int total = 0;
	for (auto v : a) total += v;
	return total;
}

int sum_generic(const auto[] s) {
	int total = 0;
	for (auto v : s) total += v;
	return total;
}

int sum_generic_bracket(const auto[] a) {
	int total = 0;
	for (auto v : a) total += v;
	return total;
}

void scale_generic(auto[] s, int factor) {
	for (int *p : s) *p *= factor;
}

int two_param_helper(int a, long b) {
	return a + (int) b;
}

int main(int argc, char *argv[]) {
	(void) argc;
	(void) argv;

	// 1. `.ck` `T[] a` parameter is a runtime slice `T[]`.
	int fixed[4] = { 1, 2, 3, 4 };
	int[] fixed_s = fixed;
	int sp1 = sum_slice_param(fixed);
	int sp2 = sum_slice_param(fixed_s) + 5;

	// 2. Local VLA tracking: `.length()`, `creek::length`, `.pointer()`, slicing, `.subslice`, range-for, coercion.
	int n = 3;
	int vla[n];
	vla[0] = 6;
	vla[1] = 8;
	vla[2] = 10;
	int sp3 = sum_slice_param(vla);
	unsigned long vla_len1 = vla.length();
	unsigned long vla_len2 = creek::length(vla);
	int vla_mid_sum = sum_slice_param(vla[1..<3]);
	int vla_sub_sum = 0;
	switch (vla.subslice(1, 3)) {
		case .Value(sub) => {
			for (auto x : sub) vla_sub_sum += x;
		}
		case .None => { vla_sub_sum = -1; }
	}
	int vla_ptr_ok = (vla.pointer() == &vla[0]) ? 1 : 0;
	int vla_for_sum = 0;
	for (auto x : vla) vla_for_sum += x;
	vla_for_sum -= 2;

	// 3. Generic slice parameters: `const auto[]`, `auto[]`.
	int g1 = sum_generic(fixed);
	int g2 = sum_generic_bracket(fixed_s);
	int g3 = sum_generic(vla);
	const char[] hello = "hello";
	constexpr char[] ct_word = "abcd";
	int g4 = (int) hello.creek::length();
	int g5 = (int) ct_word.length();
	int mut_arr[3] = { 2, 3, 5 };
	scale_generic(mut_arr, 3);
	int g6 = sum_generic(mut_arr);

	// 4. Runtime slice `==` / `!=` (scalars, string literals, fixed arrays, VLAs, nested slices, structs).
	int a1[3] = { 10, 20, 30 };
	int a2[3] = { 10, 20, 30 };
	int a3[3] = { 10, 99, 30 };
	int a4[2] = { 10, 20 };
	const int[] s1 = a1;
	const int[] s2 = a2;
	const int[] s3 = a3;
	const int[] s4 = a4;
	int eq1 = (s1 == s2) ? 1 : 0;
	int eq2 = (s1 == s3) ? 1 : 0;
	int eq3 = (s1 == s4) ? 1 : 0;
	int eq4 = (hello == "hello") ? 1 : 0;
	int eq5 = (hello != "hello") ? 1 : 0;
	int eq6 = (s1 == a2) ? 1 : 0;
	int exp_vla[3] = { 6, 8, 10 };
	const int[] exp_vla_s = exp_vla;
	int eq7 = (exp_vla_s == vla) ? 1 : 0;

	int m0[2] = { 1, 2 };
	int m1[2] = { 3, 4 };
	int m2[2] = { 1, 2 };
	int m3[2] = { 3, 4 };
	const int[] mat_a[2] = { m0, m1 };
	const int[] mat_b[2] = { m2, m3 };
	const int[][] mat_sa = mat_a;
	const int[][] mat_sb = mat_b;
	int eq8 = (mat_sa == mat_sb) ? 1 : 0;

	Pair p1[2] = { { 1, 2 }, { 3, 4 } };
	Pair p2[2] = { { 1, 2 }, { 3, 4 } };
	Pair p3[2] = { { 1, 2 }, { 3, 9 } };
	const Pair[] ps1 = p1;
	const Pair[] ps2 = p2;
	const Pair[] ps3 = p3;
	int eq9 = (ps1 == ps2) ? 1 : 0;
	int eq10 = (ps1 == ps3) ? 1 : 0;

	// 5. Bounds-checked `.subslice(lo, hi) -> creek::Option(T[])`.
	auto sub_ok = s1.subslice(1, 3);
	int sub_hit = sub_ok.is_value() ? 1 : 0;
	int sub_len = 0;
	int sub_v0 = 0;
	int sub_v1 = 0;
	if (case .Value(slice_v) = sub_ok) {
		sub_len = (int) slice_v.length();
		sub_v0 = slice_v[0];
		sub_v1 = slice_v[1];
	}
	auto sub_empty = s1.subslice(2, 2);
	int sub_empty_ok = (sub_empty.is_value() && sub_empty.unwrap().length() == 0) ? 1 : 0;
	int sub_neg = s1.subslice(-1, 2).is_value() ? 1 : 0;
	int sub_inv = s1.subslice(3, 1).is_value() ? 1 : 0;
	int sub_oob = s1.subslice(0, 4).is_value() ? 1 : 0;
	int sub_oob2 = s1.subslice(4, 4).is_value() ? 1 : 0;

	// 6. Renamed `creek::parameters(fn)` reflection.
	int param_count = 0;
	constexpr for (auto p : creek::parameters(two_param_helper)) {
		param_count += 1;
	}

	printf("slice_param=%d,%d,%d vla=%lu,%lu,%d,%d,%d,%d gen=%d,%d,%d,%d,%d,%d eq=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d sub=%d,%d,%d,%d,%d,%d,%d,%d,%d meta=%d\n",
		sp1, sp2, sp3,
		vla_len1, vla_len2, vla_mid_sum, vla_sub_sum, vla_ptr_ok, vla_for_sum,
		g1, g2, g3, g4, g5, g6,
		eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9, eq10,
		sub_hit, sub_len, sub_v0, sub_v1, sub_empty_ok, sub_neg, sub_inv, sub_oob, sub_oob2,
		param_count);
	return 0;
}
