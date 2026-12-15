// expect: find=30,-1 wh=25,-9 dw=42 inf=11,22 nested=23,-1 void_else=1,0 stmt_lbl=105
#include <stdio.h>

int find_target(int target) {
	for (int i = 0; i < 6; ++i) {
		if (i * 10 == target) break i * 10;
	} else -1
}

int find_nested(int target) {
	outer: for (int r = 0; r < 4; ++r) {
		for (int c = 0; c < 4; ++c) {
			if (c == 0 && r == 1) continue outer:;
			if (r * 10 + c == target) break outer: r * 10 + c;
		}
	} else -1
}

int main(void) {
	int f1 = find_target(30);
	int f2 = find_target(99);

	int wi = 0;
	int w1 = while (wi < 10) {
		if (wi == 5) break wi * 5;
		wi += 1;
	} else -9;

	int wj = 0;
	int w2 = while (wj < 3) {
		wj += 1;
	} else -9;

	int dk = 0;
	int dw1 = do {
		dk += 1;
		if (dk == 2) break 42;
	} while (dk < 5) else -1;

	int a = 0;
	int inf1 = for (;;) {
		a += 1;
		if (a == 11) break a;
	};

	int b = 0;
	int inf2 = while (true) {
		b += 2;
		if (b == 22) break b;
	};

	int n1 = find_nested(23);
	int n2 = find_nested(12); // skipped because r==1, c==0 continues outer!

	int ran_else_1 = 0;
	for (int i = 0; i < 3; ++i) {
		if (i == 9) break;
	} else {
		ran_else_1 = 1;
	}

	int ran_else_2 = 0;
	for (int i = 0; i < 3; ++i) {
		if (i == 1) break;
	} else {
		ran_else_2 = 1;
	}

	int acc = 0;
	stmt_outer: for (int r = 0; r < 4; ++r) {
		for (int c = 0; c < 4; ++c) {
			acc += 10;
			if (r == 2 && c == 1) {
				acc += 5;
				break stmt_outer:;
			}
		}
	}

	printf("find=%d,%d wh=%d,%d dw=%d inf=%d,%d nested=%d,%d void_else=%d,%d stmt_lbl=%d\n",
		f1, f2, w1, w2, dw1, inf1, inf2, n1, n2, ran_else_1, ran_else_2, acc);
	fflush(stdout);
	return 0;
}
