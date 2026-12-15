// expect: blk=42,9,17 if=20,10,5,77,4.5 lbrk=-1,14,100,200 semi=15,2,99
#include <stdio.h>

struct Box {
	int value;
}

union TagVal {
	int i;
	unsigned int u;
}

enum Color {
	COLOR_RED = 1,
	COLOR_BLUE = 2
}

struct Outer {
	struct Inner {
		int a;
		int b;
	}
	struct Inner in;
}

int implicit_add(int a, int b) {
	int sum = a + b;
	sum
}

int if_tail(int x) {
	if (x > 0) {
		x * 2
	} else {
		-x
	}
}

int diverge_if(int x) {
	int val = if (x < 0) {
		return 77;
	} else {
		x + 1
	};
	val
}

int labeled_early(int x) {
	int res = blk: {
		if (x < 0) break blk: -1;
		int t = x * 2;
		t + 4
	};
	res
}

int freestanding_early(int x) {
	{
		if (x == 0) break 100;
		x * 10
	}
}

int main(void) {
	int a = {
		int tmp = 20;
		tmp + 22
	};
	int b = {
		struct Box box = { 9 };
		box
	}.value;
	int c = {
		int p = 5;
		{
			int q = 12;
			p + q
		}
	};

	int i1 = implicit_add(11, 9);
	int i2 = if_tail(5);
	int i3 = if_tail(-5);
	int i4 = diverge_if(-3);
	double d1 = if (1) { 4.5 } else { 2 };

	int lb1 = labeled_early(-2);
	int lb2 = labeled_early(5);
	int fb1 = freestanding_early(0);
	int fb2 = freestanding_early(20);

	struct Outer o = { .in = { .a = 7, .b = 8 } };
	union TagVal tv = { .i = 99 };
	enum Color col = COLOR_BLUE;
	struct LocalRec {
		int x;
	}
	struct LocalRec lr = { .x = o.in.a + o.in.b };

	printf("blk=%d,%d,%d if=%d,%d,%d,%d,%.1f lbrk=%d,%d,%d,%d semi=%d,%d,%d\n",
		a, b, c, i1, i2, i3, i4, d1, lb1, lb2, fb1, fb2, lr.x, (int) col, tv.i);
	fflush(stdout);
	return 0;
}
