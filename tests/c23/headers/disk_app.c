#include <stdio.h>
#include <errno.h>
#include "top_api.h"

int main(void) {
	errno = EINVAL;
	printf("v=%d e=%d\n", COMBINED(7), errno);
	return 0;
}
