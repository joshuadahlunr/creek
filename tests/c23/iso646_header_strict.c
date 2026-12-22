// expect: 1,1,6
#include <iso646.h>
#include <stdio.h>

int main(void) {
	int a = (1 and not 0) or 0;
	int b = 3 not_eq 4;
	int c = 5 xor 3;
	printf("%d,%d,%d\n", a, b, c);
	return 0;
}
