#include <stdio.h>

extern int creek_add(int a, int b);
extern int creek_fact(int n);

int main(void) {
	printf("add=%d fact=%d\n", creek_add(19, 23), creek_fact(6));
	return 0;
}
