// expect: hello creek: x=42 y=55 diff=38 eof=-1 sizeof=8
// parity: c11
#include <stdio.h>

typedef int my_int;

struct Point {
	int x;
	int y;
};

int sum_to(int n) {
	int acc = 0;
	for (int i = 1; i <= n; ++i) {
		acc += i;
	}
	return acc;
}

int main(void) {
	my_int a = 40;
	my_int b = 2;
	my_int *p = &a;
	struct Point pt;
	pt.x = *p + b;
	pt.y = sum_to(10);
	int diff = (a) - b;
	printf("hello creek: x=%d y=%d diff=%d eof=%d sizeof=%lu\n",
		pt.x, pt.y, diff, EOF, (unsigned long) sizeof(struct Point));
	fflush(stdout);
	return 0;
}
