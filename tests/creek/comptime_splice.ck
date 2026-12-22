// hdet: true
// expect: top=100 stmt=10 expr=42 vec=7,3,8 pair=9,2.5

#include <stdio.h>

constexpr int USE_FAST = 1;

constexpr if (USE_FAST) {
	int top_val(void) { return 100; }
} else {
	int top_val(void) { return nonexistent_dead_symbol(); }
}

constexpr type IntPtr = type(int *);

constexpr type Vec(constexpr type T) {
	return struct {
		T *data;
		int len;
		constexpr if (sizeof(T) == 8) {
			int wide_flag;
		}
	};
}

constexpr type Pair(constexpr type A, constexpr type B) {
	return struct {
		A first;
		B second;
	};
}

int main(void) {
	int sum = 0;
	constexpr for (int i = 1; i <= 4; i++) {
		sum += i;
	}
	int picked = constexpr switch (USE_FAST) {
		case 1 => 42;
		default => nonexistent_dead_expr();
	};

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
