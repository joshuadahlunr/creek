// parity: c23
#include <stdio.h>
#include <stdint.h>
#include <stdarg.h>
#include <complex.h>
#include <errno.h>

constexpr int BASE = 12;
static_assert(BASE * 3 == 36, "constexpr math");

static const unsigned char embedded[] = {
#embed "parity_payload.bin"
};

static int sum_va(int count, ...) {
	va_list ap, cp;
	va_start(ap, count);
	va_copy(cp, ap);
	int s1 = 0, s2 = 0;
	for (int i = 0; i < count; ++i) s1 += va_arg(ap, int);
	for (int i = 0; i < count; ++i) s2 += va_arg(cp, int);
	va_end(cp);
	va_end(ap);
	return s1 + s2;
}

int main(void) {
	auto x = BASE + 8;
	typeof(x) y = x * 2;
	int gen = _Generic(y, int: 1, double: 2, default: 3);
	int esum = 0;
	for (size_t i = 0; i < sizeof(embedded); ++i) esum += embedded[i];
	__int128 big = ((__int128) 1000000000LL) * ((__int128) 1000000000LL) + 7;
	long double ld = 1.5L + 2.25L;
	double _Complex z = CMPLX(3.0, 4.0) * CMPLX(1.0, -2.0);
	errno = EAGAIN;
	printf("xy=%d,%d gen=%d emb=%zu/%d i128=%ld ld=%.2Lf z=%.1f,%.1f va=%d e=%d\n",
		x, y, gen, sizeof(embedded), esum,
		(long) (big - ((__int128) 1000000000LL) * ((__int128) 1000000000LL)),
		ld, creal(z), cimag(z), sum_va(4, 1, 2, 3, 4), errno);
	return 0;
}
