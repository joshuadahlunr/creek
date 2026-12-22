// expect: sum=65
// parity: c23
#include <stdio.h>

int main(void) {
	int constant = 10;
	int mutable = 20;
	int mut = 30;
	const int fixed = 5;
	constant += 1;
	mutable -= 1;
	printf("sum=%d\n", constant + mutable + mut + fixed);
	return 0;
}
