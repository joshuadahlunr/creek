#ifndef _CREEK_BUILTIN_COMPLEX_H
#define _CREEK_BUILTIN_COMPLEX_H

#include_next <complex.h>

#ifndef CMPLX
#define CMPLX(x, y) __builtin_complex((double) (x), (double) (y))
#endif
#ifndef CMPLXF
#define CMPLXF(x, y) __builtin_complex((float) (x), (float) (y))
#endif
#ifndef CMPLXL
#define CMPLXL(x, y) __builtin_complex((long double) (x), (long double) (y))
#endif

#endif
