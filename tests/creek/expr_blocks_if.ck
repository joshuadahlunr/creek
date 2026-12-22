// expect: blk=42,9,17 fn=20,10,5,77,4.5 lbrk=-1,14,100,200 semi=15,2,99
#include <stdio.h>

struct Box {
	int value;
};

union TagVal {
	int i;
	unsigned int u;
};

enum Color {
	COLOR_RED = 1,
	COLOR_BLUE = 2
};

struct Outer {
	struct Inner {
		int a;
		int b;
	};
	struct Inner in;
};

int explicit_add(int a, int b) {
	int sum = a + b;
	return sum;
}

int cond_return(int x) {
	if (x > 0) {
		return x * 2;
	} else {
		return -x;
	}
}

int early_return_val(int x) {
	if (x < 0) return 77;
	return x + 1;
}

int labeled_early(int x) {
	int res = blk: {
		if (x < 0) break blk -1;
		int t = x * 2;
		break blk t + 4;
	};
	return res;
}

int freestanding_early(int x) {
	int out = done: {
		if (x == 0) break done 100;
		break done x * 10;
	};
	return out;
}

int main(void) {
	int a = b1: {
		int tmp = 20;
		break b1 tmp + 22;
	};
	int b = b2: {
		struct Box box = { 9 };
		break b2 box;
	}.value;
	int c = b3: {
		int p = 5;
		int inner = b4: {
			int q = 12;
			break b4 p + q;
		};
		break b3 inner;
	};

	int i1 = explicit_add(11, 9);
	int i2 = cond_return(5);
	int i3 = cond_return(-5);
	int i4 = early_return_val(-3);
	double d1 = 1 ? 4.5 : 2;

	int lb1 = labeled_early(-2);
	int lb2 = labeled_early(5);
	int fb1 = freestanding_early(0);
	int fb2 = freestanding_early(20);

	struct Outer o = { .in = { .a = 7, .b = 8 } };
	union TagVal tv = { .i = 99 };
	enum Color col = COLOR_BLUE;
	struct LocalRec {
		int x;
	};
	struct LocalRec lr = { .x = o.in.a + o.in.b };

	printf("blk=%d,%d,%d fn=%d,%d,%d,%d,%.1f lbrk=%d,%d,%d,%d semi=%d,%d,%d\n",
		a, b, c, i1, i2, i3, i4, d1, lb1, lb2, fb1, fb2, lr.x, (int) col, tv.i);
	fflush(stdout);
	return 0;
}
