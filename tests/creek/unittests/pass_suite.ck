#include <stdio.h>

constexpr int ct_square(int x) {
	return x * x;
}

int rt_add(int a, int b) {
	return a + b;
}

unittest "runtime math" {
	creek::expect(rt_add(20, 22) == 42);
	creek::expect(rt_add(3, 4) == 7);
}

constexpr unittest "comptime math" {
	creek::expect(ct_square(6) == 36);
	creek::expect(ct_square(5) == 25);
}

int main(void) {
	printf("%d\n", rt_add(20, 22));
	return 0;
}
