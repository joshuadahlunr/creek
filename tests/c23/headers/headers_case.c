#include <stdio.h>
#include <stdint.h>
#include "user_math.h"
#include "user_math.h"

int double_value(int x) {
	return x * 2;
}

int main(void) {
	int32_t total = double_value(USER_MAGIC) + USER_NEG + SEEK_SET;
	printf("promoted=%d eof=%d\n", (int) total, EOF);
	fflush(stdout);
	return 0;
}
