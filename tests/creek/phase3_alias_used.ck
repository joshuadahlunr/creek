// expect: alias=42
#include <stdio.h>

int real_add(int a, int b) {
	return a + b;
}

[[gnu::alias("real_add")]] int aliased_add(int a, int b);

[[gnu::used]] static int retained_helper(void) {
	return 77;
}

int main(void) {
	printf("alias=%d\n", aliased_add(19, 23));
	return 0;
}
