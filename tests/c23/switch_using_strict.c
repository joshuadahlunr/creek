// expect: using=7 sw=11 flt=3.0
#include <stdio.h>

struct Plain {
	int using;
};

int main(void) {
	struct Plain p = { 7 };
	int acc = 0;
	switch (0) {
		case 0:
			acc += 1;
			[[fallthrough]];
		case 1:
			acc += 10;
			break;
		default:
			acc = -1;
			break;
	}
	double flt = 1. + 2.;
	printf("using=%d sw=%d flt=%.1f\n", p.using, acc, flt);
	return 0;
}
