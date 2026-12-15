// expect: cf=428 r=37 names=add,mul
#include <stdio.h>

int op_add(int a, int b) {
	return a + b;
}

int op_mul(int a, int b) {
	return a * b;
}

struct OpEntry {
	const char *name;
	int (*fn)(int, int);
};

static const struct OpEntry vtable[] = {
	{ .name = "add", .fn = op_add },
	{ .name = "mul", .fn = &op_mul },
};

int classify(int n) {
	int acc = 0;
	for (int i = 0; i < n; ++i) {
		switch (i) {
		case 0:
		case 1:
			acc += 10;
			break;
		case 2:
			acc += 5;
			continue;
		default:
			switch (i & 1) {
			case 0:
				acc += 1;
				break;
			default:
				acc += 2;
				break;
			}
			break;
		}
		acc += 100;
	}
	if (acc > 0) goto finish;
	acc = -1;
finish:
	return acc;
}

int main(void) {
	int (*f0)(int, int) = vtable[0].fn;
	int (*f1)(int, int) = vtable[1].fn;
	int r = f0(3, 4) + (*f1)(5, 6);
	printf("cf=%d r=%d names=%s,%s\n", classify(5), r, vtable[0].name, vtable[1].name);
	fflush(stdout);
	return 0;
}
