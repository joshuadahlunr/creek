// hdet: true
// expect: strict_compiles=42,1,0,1,0
#include <stdio.h>

static_assert(_Compiles(1 + 2) == 1);
static_assert(_Compiles(no_such_symbol) == 0);
static_assert(_Compiles(int) == 1);
static_assert(_Compiles(NoSuchType) == 0);
static_assert(_Compiles { int v = 10; v + 5; } == 1);
static_assert(_Compiles { int v = missing_ident; v; } == 0);

int main(void) {
	int compiles = 42;
	int a = _Compiles(compiles + 1);
	int b = _Compiles(compiles + undefined_var);
	int c = _Compiles { int t = compiles * 2; t; };
	int d = _Compiles(1.5 & 2.5);
	printf("strict_compiles=%d,%d,%d,%d,%d\n", compiles, a, b, c, d);
	return 0;
}
