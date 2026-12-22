// expect: g=10,10 l=42,42,42,42
#include <stdio.h>

#warning testing c23 warning directive

static int g_val = 10;
static auto *g_ptr = &g_val;
static const auto *g_cptr = &g_val;

int main(void) {
	int local = 42;
	auto *p = &local;
	const auto *cp = &local;
	auto * const pc = &local;
	auto **pp = &p;
	printf("g=%d,%d l=%d,%d,%d,%d\n", *g_ptr, *g_cptr, *p, *cp, *pc, **pp);
	return 0;
}
