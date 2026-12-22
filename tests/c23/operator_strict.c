// expect: 12 17
#include <stdio.h>

int main(void) {
	int operator = 12;
	int other = operator + 5;
	printf("%d %d\n", operator, other);
	return 0;
}
