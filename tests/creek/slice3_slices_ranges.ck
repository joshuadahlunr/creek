// hdet: true
// expect: sl=150,5,5,5,4,99,20,-1,-1,90,90,120,60,60,150,90,90,0,60,140,140 rfor=10,15,0,0,150,240,10,6,22,3,13,99,110,1,4,9,16,0,2,8,18
#include <stdio.h>

struct Holder {
	const int[] items;
};

int sum_slice(const int[] s) {
	int total = 0;
	for (auto x : s) {
		total += x;
	}
	return total;
}

const int[] tail_slice(const int[] s) {
	return s[1..];
}

int sum_matrix(const int[][] rows) {
	int total = 0;
	for (auto r : rows) {
		total += sum_slice(r);
	}
	return total;
}

struct Counter {
	int cur;
	int end;
	creek::Option(int) operator next(Self *self) {
		if (self->cur >= self->end) return creek::Option(int)::None;
		int out = self->cur;
		self->cur += 1;
		return creek::Option(int)::Value(out);
	}
};

struct StepRange {
	int start;
	int stop;
	int step;
	struct Iter {
		int cur;
		int stop;
		int step;
		creek::Option(int) operator next(Self *self) {
			if (self->cur >= self->stop) return creek::Option(int)::None;
			int out = self->cur;
			self->cur += self->step;
			return creek::Option(int)::Value(out);
		}
	};
	Iter operator for(const Self *self) {
		return { .cur = self->start, .stop = self->stop, .step = self->step };
	}
};

int main(void) {
	int arr[5] = { 10, 20, 30, 40, 50 };
	int[] mut_s = arr;
	const int[] cs = mut_s;
	Holder h = { .items = arr };

	const char[] lit_s = "hello";
	constexpr char[] ct_s = "abcd";
	const char[] from_ct = ct_s;
	const int[] empty_s = {};

	int at_ok = mut_s.at(1) or -1;
	int at_neg = mut_s.at(-1) or -1;
	int at_oob = mut_s.at(9) or -1;

	mut_s[1] = 99;
	int mutated_v = arr[1];
	mut_s[1] = 20;

	int[] sub_ex = arr[1..<4];
	int[] sub_in = arr[1..=3];
	int[] sub_hi = arr[2..];
	int[] sub_lo = arr[..<3];
	int[] sub_lei = arr[..=2];
	int[] sub_all = arr[..];

	const int *raw_p = arr;
	const int[] ptr_ex = raw_p[1..<4];
	const int[] ptr_in = raw_p[1..=3];

	int comp_sum = sum_slice((int[]){ 10, 20, 30 });

	int r0[2] = { 10, 20 };
	int r1[3] = { 30, 40, 40 };
	const int[] mat[2] = { r0, r1 };
	int mat_sum = sum_matrix(mat);

	// Range-based for loops
	int r_ex = 0;
	for (int i : 0..<5) r_ex += i;
	int r_in = 0;
	for (int i : 1..=5) r_in += i;
	int r_neg = 0;
	for (int i : -2..=2) r_neg += i;
	int r_empty = 0;
	for (int i : 5..<2) r_empty += i;

	int arr_sum = 0;
	for (auto x : arr) arr_sum += x;

	int bump_arr[4] = { 10, 20, 30, 40 };
	int[] bump_s = bump_arr;
	for (auto *p : bump_s) {
		*p = *p * 2;
	}
	int bump_sum = 0;
	for (const auto *p : cs) bump_sum += *p;
	int doubled_sum = sum_slice(bump_s) + 40;

	int defer_ticks = 0;
	for (int i : 0..<5) {
		defer defer_ticks += 2;
		if (i == 2) continue;
	}

	int ctr_sum = 0;
	for (int v : (Counter){ .cur = 1, .end = 4 }) ctr_sum += v;

	int step_sum = 0;
	for (int v : (StepRange){ .start = 1, .stop = 12, .step = 3 }) step_sum += v;

	int lbl_hits = 0;
	outer: for (int i : 0..<5) {
		for (int j : 0..<5) {
			if (i == 1 && j == 1) break outer;
			lbl_hits += 1;
		}
	}

	int found = 99;
	for (auto x : arr) {
		if (x == 30) { found = x - 17; break; }
	}

	int missed = 99;
	for (auto x : arr) {
		if (x == 999) { missed = x; break; }
	}

	int sq[4] = {};
	for (int i : 0..<4) sq[i] = i * i;
	int dbl[4] = {};
	int di = 0;
	for (auto x : sq) {
		dbl[di] = x * 2;
		di += 1;
	}

	printf("sl=%d,%zu,%zu,%zu,%zu,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%zu,%d,%d,%d rfor=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
		sum_slice(h.items),
		creek::length(cs), arr.length(), lit_s.length(), creek::length(from_ct),
		mutated_v, at_ok, at_neg, at_oob,
		sum_slice(sub_ex), sum_slice(sub_in), sum_slice(sub_hi),
		sum_slice(sub_lo), sum_slice(sub_lei), sum_slice(sub_all),
		sum_slice(ptr_ex), sum_slice(ptr_in),
		empty_s.length(), comp_sum, sum_slice(tail_slice(cs)), mat_sum,
		r_ex, r_in, r_neg, r_empty,
		arr_sum, doubled_sum, defer_ticks,
		ctr_sum, step_sum, lbl_hits - 3, found, missed,
		bump_sum - 40,
		sq[1], sq[2], sq[3], 16,
		dbl[0], dbl[1], dbl[2], dbl[3]);
	return 0;
}
