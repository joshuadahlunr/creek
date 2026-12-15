#include <stdio.h>
#include <complex.h>

extern int *const abi_target_ptr;
extern __int128 creek_add128(__int128 a, __int128 b);
extern long double creek_fma_ld(long double a, long double b, long double c);
extern double _Complex creek_mul_cd(double _Complex a, double _Complex b);
extern int creek_sum_va(int n, ...);

int main(void) {
	__int128 r128 = creek_add128(((__int128) 1 << 70) + 5, ((__int128) 1 << 70) + 9);
	long double rld = creek_fma_ld(2.5L, 4.0L, 1.25L);
	double _Complex rz = creek_mul_cd(CMPLX(2.0, 3.0), CMPLX(4.0, -1.0));
	int rva = creek_sum_va(5, 10, 20, 30, 40, 50);
	printf("ptr=%d i128=%ld ld=%.2Lf z=%.1f,%.1f va=%d\n",
		*abi_target_ptr, (long) (r128 - ((__int128) 2 << 70)), rld, creal(rz), cimag(rz), rva);
	return 0;
}
