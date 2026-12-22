// expect: 66
#include <stdio.h>

int main(void) {
	int and = 1, and_eq = 2, bitand = 3, bitor = 4, compl = 5;
	int not = 6, not_eq = 7, or = 8, or_eq = 9, xor = 10, xor_eq = 11;
	printf("%d\n", and + and_eq + bitand + bitor + compl + not + not_eq + or + or_eq + xor + xor_eq);
	return 0;
}
