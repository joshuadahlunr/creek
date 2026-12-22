// expect: find=30,-1 wh=25,-9 dw=42 nested=23,-1 stmt_lbl=105
#include <stdio.h>

int find_target(int target) {
	for (int i = 0; i < 6; ++i) {
		if (i * 10 == target) return i * 10;
	}
	return -1;
}

int find_nested(int target) {
	int found = -1;
	outer: for (int r = 0; r < 4; ++r) {
		for (int c = 0; c < 4; ++c) {
			if (c == 0 && r == 1) continue outer;
			if (r * 10 + c == target) {
				found = r * 10 + c;
				break outer;
			}
		}
	}
	return found;
}

int main(void) {
	int f1 = find_target(30);
	int f2 = find_target(99);

	int wi = 0;
	int w1 = -9;
	while (wi < 10) {
		if (wi == 5) { w1 = wi * 5; break; }
		wi += 1;
	}

	int wj = 0;
	int w2 = -9;
	while (wj < 3) {
		wj += 1;
	}

	int dk = 0;
	int dw1 = -1;
	do {
		dk += 1;
		if (dk == 2) { dw1 = 42; break; }
	} while (dk < 5);

	int n1 = find_nested(23);
	int n2 = find_nested(12); // skipped because r==1, c==0 continues outer!

	int acc = 0;
	stmt_outer: for (int r = 0; r < 4; ++r) {
		for (int c = 0; c < 4; ++c) {
			acc += 10;
			if (r == 2 && c == 1) {
				acc += 5;
				break stmt_outer;
			}
		}
	}

	printf("find=%d,%d wh=%d,%d dw=%d nested=%d,%d stmt_lbl=%d\n",
		f1, f2, w1, w2, dw1, n1, n2, acc);
	fflush(stdout);
	return 0;
}
