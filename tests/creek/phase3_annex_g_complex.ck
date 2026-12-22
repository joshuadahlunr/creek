// expect: mul_inf=1,1 div_smith=1.0,0.0 div_zero=1 div_inf=0.0,0.0 f_smith=1.0,0.0
#include <stdio.h>
#include <math.h>
#include <complex.h>

static int is_complex_inf(double _Complex z) {
	double r = creal(z);
	double im = cimag(z);
	return isinf(r) || isinf(im);
}

int main(void) {
	double inf = INFINITY;
	double nan = NAN;
	double _Complex a = CMPLX(inf, nan);
	double _Complex b = CMPLX(2.0, 0.0);
	double _Complex p1 = a * b;

	double _Complex ov = CMPLX(1e300, 1e300);
	double _Complex p2 = ov * CMPLX(1e300, -1e300);

	double _Complex big = CMPLX(1e200, 1e200);
	double _Complex q_smith = big / big;

	double _Complex q_zero = CMPLX(1.0, 2.0) / CMPLX(0.0, 0.0);
	double _Complex q_inf = CMPLX(3.0, 4.0) / CMPLX(inf, 0.0);

	float _Complex fbig = CMPLXF(1e30f, 1e30f);
	float _Complex fq = fbig / fbig;

	printf("mul_inf=%d,%d div_smith=%.1f,%.1f div_zero=%d div_inf=%.1f,%.1f f_smith=%.1f,%.1f\n",
		is_complex_inf(p1), is_complex_inf(p2),
		creal(q_smith), cimag(q_smith),
		is_complex_inf(q_zero),
		creal(q_inf), cimag(q_inf),
		(double)crealf(fq), (double)cimagf(fq));
	return 0;
}
