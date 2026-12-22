// hdet: true
// expect: fib=21 sq=49 rt=16 blk=55 arr=36 sw=77 al=32,1

#include <stdio.h>

constexpr int fib(int n) {
	if (n <= 1) return n;
	return fib(n - 1) + fib(n - 2);
}

int square(int x) { return x * x; }

constexpr int F8 = fib(8);
constexpr auto SQ7 = square(7);
static_assert(F8 == 21, "fib(8) == 21");
static_assert(SQ7 == 49, "square(7) == 49");

int main(void) {
	int arr[square(3)];
	int rt = 4;
	int rt_sq = square(rt);
	int blk = constexpr {
		int sum = 0;
		for (int i = 1; i <= 10; i++) sum += i;
		return sum;
	};
	int sw = 0;
	switch (fib(5)) {
		case 5: sw = 77; break;
		default: sw = -1; break;
	}
	struct Aligned32 {
		alignas(constexpr { return 1 << 5; }) int val;
	};
	alignas(constexpr { return 1 << 5; }) int aligned_var = 1;
	int addr_aligned = (((unsigned long) &aligned_var) % 32 == 0) ? 1 : 0;
	printf("fib=%d sq=%d rt=%d blk=%d arr=%zu sw=%d al=%zu,%d\n",
		F8, SQ7, rt_sq, blk, sizeof(arr), sw, alignof(struct Aligned32), addr_aligned);
	return 0;
}
