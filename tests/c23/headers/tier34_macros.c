#include <stdio.h>
#include <stdint.h>
#include <errno.h>
#include "macros_api.h"

int main(void) {
	errno = EINVAL;
	MY_U32 a = (MY_U32) SQUARE(6);
	long b = MAX2(SCALE, 25);
	long c = CLAMP(150, 0, 100);
	uint64_t u = UINT64_C(42) + MAKE_U64(8);
	printf("a=%u b=%ld c=%ld u=%lu sz=%zu al=%zu e=%d\n",
		a, b, c, (unsigned long) u, SIZEOF_T(double), ALIGNOF_T(double), errno);
	return 0;
}
