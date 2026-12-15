#include <stdio.h>

extern int shared_state;
extern int api_compute(int x);

static int priv_val = 100;
static int priv_fn(int x) {
	return x + priv_val;
}

int main(void) {
	shared_state += 3;
	printf("m=%d a=%d s=%d\n", priv_fn(5), api_compute(4), shared_state);
	fflush(stdout);
	return 0;
}
