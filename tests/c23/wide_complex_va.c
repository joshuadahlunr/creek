// expect: u128=64:99 f80=1 cx=-5,10 va=200 fmt=v=7:ok
#include <stdio.h>
#include <stdarg.h>
#include <stdint.h>
#include <complex.h>

long sum_va(int count, ...) {
	va_list ap;
	va_list ap2;
	va_start(ap, count);
	va_copy(ap2, ap);
	long total = 0;
	for (int i = 0; i < count; ++i) {
		total += va_arg(ap, int64_t);
		total += va_arg(ap2, int64_t);
	}
	va_end(ap2);
	va_end(ap);
	return total;
}

int fmt_into(char *buf, size_t cap, const char *fmt, ...) {
	va_list ap;
	va_start(ap, fmt);
	int n = vsnprintf(buf, cap, fmt, ap);
	va_end(ap);
	return n;
}

int main(void) {
	unsigned __int128 big = ((unsigned __int128) 1 << 70) + 99;
	unsigned long hi = (unsigned long) (big >> 64);
	unsigned long lo = (unsigned long) big;
	long double ld_one = 1.0L;
	long double ld_eps = 1e-18L;
	int f80_ok = (ld_one + ld_eps) > ld_one;
	double _Complex z1 = CMPLX(3.0, 4.0);
	double _Complex z2 = 1.0 + 2.0 * I;
	double _Complex zp = z1 * z2;
	long va_total = sum_va(4, (int64_t) 10, (int64_t) 20, (int64_t) 30, (int64_t) 40);
	char line[64];
	fmt_into(line, sizeof(line), "v=%d:%s", 7, "ok");
	printf("u128=%lu:%lu f80=%d cx=%.0f,%.0f va=%ld fmt=%s\n",
		hi, lo, f80_ok, creal(zp), cimag(zp), va_total, line);
	fflush(stdout);
	return 0;
}
