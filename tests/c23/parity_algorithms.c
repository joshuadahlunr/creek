// parity: c23
#include <stdio.h>

typedef int (*binop_fn)(int, int);

static int op_add(int a, int b) {
	return a + b;
}

static int op_mul(int a, int b) {
	return a * b;
}

static int side_hits = 0;

static int bump(int v) {
	side_hits += 1;
	return v;
}

static void sort_ints(int *arr, int n) {
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j)
			if (arr[j] < arr[i]) {
				int t = arr[i];
				arr[i] = arr[j];
				arr[j] = t;
			}
}

static int classify(int x) {
	int acc = 0;
	switch (x) {
	case 1:
		acc += 10;
	case 2:
		acc += 20;
		break;
	case 3:
		acc += 30;
		break;
	default:
		acc = -1;
		break;
	}
	return acc;
}

int main(void) {
	int data[6] = { 42, -5, 17, 0, 99, 17 };
	sort_ints(data, 6);
	binop_fn ops[2] = { op_add, op_mul };
	int sc = (0 && bump(1)) + (1 || bump(2)) + (1 && bump(3));
	int found = -1;
	for (int r = 0; r < 4; ++r) {
		for (int c = 0; c < 4; ++c) {
			if (r * 4 + c == 11) {
				found = r * 10 + c;
				goto done;
			}
		}
	}
done:
	printf("sorted=%d,%d,%d,%d,%d,%d ops=%d,%d cls=%d,%d,%d sc=%d/%d goto=%d\n",
		data[0], data[1], data[2], data[3], data[4], data[5],
		ops[0](7, 8), ops[1](7, 8), classify(1), classify(2), classify(9),
		sc, side_hits, found);
	return 0;
}
