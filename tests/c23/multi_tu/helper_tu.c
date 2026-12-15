#include <stdio.h>

int shared_state = 7;

static int priv_val = 20;
static int priv_fn(int x) {
	return x * priv_val;
}

int api_compute(int x) {
	return priv_fn(x) + shared_state;
}
