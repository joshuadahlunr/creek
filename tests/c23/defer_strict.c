// expect: strict_defer:log=1230 val=10 defer=99
#include <stdio.h>

static int trace_val = 0;
static void log_digit(int d) {
	trace_val = trace_val * 10 + d;
}

int helper_with_strict_defer(int defer) {
	int out = defer;
	_Defer log_digit(0);
	{
		_Defer log_digit(2);
		_Defer log_digit(1);
	}
	_Defer {
		log_digit(3);
	}
	return out;
}

int main(void) {
	int defer = 99;
	int val = helper_with_strict_defer(10);
	printf("strict_defer:log=%d val=%d defer=%d\n", trace_val, val, defer);
	fflush(stdout);
	return 0;
}
