#ifndef MACROS_API_H
#define MACROS_API_H
#define SCALE 10
#define MY_U32 unsigned int
#define MAKE_U64(c) c ## UL
#define SQUARE(x) ((x) * (x))
#define MAX2(a, b) ((a) > (b) ? (a) : (b))
#define CLAMP(v, lo, hi) ((v) < (lo) ? (lo) : ((v) > (hi) ? (hi) : (v)))
#define SIZEOF_T(T) sizeof(T)
#define ALIGNOF_T(T) alignof(T)
#endif
