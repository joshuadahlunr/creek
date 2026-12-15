#include <stdio.h>
#include <errno.h>
#include "top_api.h"

int get_combined(int x) {
	return COMBINED(x) + (errno == 0 ? 0 : 1);
}
