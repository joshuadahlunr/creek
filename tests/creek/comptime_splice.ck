// hdet: true
// expect: top=100 stmt=10 expr=42 vec=7,3,8 pair=9,2.5

#include <stdio.h>

comptime int USE_FAST = 1;

comptime if (USE_FAST) {
	int top_val(void) { return 100; }
} else {
	int top_val(void) { return nonexistent_dead_symbol(); }
}

comptime type IntPtr = type(int *);

comptime type Vec(comptime type T) {
	return struct {
		T *data;
		int len;
		comptime if (sizeof(T) == 8) {
			int wide_flag;
		}
	};
}

comptime type Pair(comptime type A, comptime type B) {
	return struct {
		A first;
		B second;
	};
}

int main(void) {
	int sum = 0;
	comptime for (int i = 1; i <= 4; i++) {
		sum += i;
	}
	int picked = comptime if (USE_FAST) { 42 } else { nonexistent_dead_expr() };

	long item = 7;
	Vec(long) v;
	v.data = &item;
	v.len = 3;
	v.wide_flag = 8;
	Vec(long) *vp = &v;

	Pair(int, double) pair;
	pair.first = 9;
	pair.second = 2.5;

	int dummy = 5;
	IntPtr p = &dummy;
	(void) p;

	printf("top=%d stmt=%d expr=%d vec=%ld,%d,%d pair=%d,%.1f\n",
		top_val(), sum, picked, *(vp->data), vp->len, vp->wide_flag, pair.first, pair.second);
	return 0;
}
