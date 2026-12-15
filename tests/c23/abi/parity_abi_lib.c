#include <stdarg.h>
#include <complex.h>

static int target_num = 77;
int *const abi_target_ptr = &target_num;

__int128 creek_add128(__int128 a, __int128 b) {
	return a + b;
}

long double creek_fma_ld(long double a, long double b, long double c) {
	return a * b + c;
}

double _Complex creek_mul_cd(double _Complex a, double _Complex b) {
	return a * b;
}

int creek_sum_va(int n, ...) {
	va_list ap;
	va_start(ap, n);
	int sum = 0;
	for (int i = 0; i < n; ++i) sum += va_arg(ap, int);
	va_end(ap);
	return sum;
}
