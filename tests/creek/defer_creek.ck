// expect: lifo=321 ret=10/11 tail=20/21 cond=5 unbr=12 loop=111 goto=42 blk=99/77 sw=88
#include <stdio.h>

static int trace = 0;

static void push_digit(int d) {
	trace = trace * 10 + d;
}

static int ret_side = 0;

int test_return_eval_order(void) {
	int x = 10;
	defer { x += 1; ret_side = x; }
	return x;
}

static int tail_side = 0;

int test_tail_eval_order(void) {
	int out = val_blk: {
		int x = 20;
		defer { x += 1; tail_side = x; }
		break val_blk x;
	};
	return out;
}

static int blk_side = 0;

int test_labeled_block_defer(void) {
	int out = blk: {
		int v = 99;
		defer { blk_side = 77; }
		if (v > 50) break blk v;
		break blk 0;
	};
	return out;
}

int main(void) {
	// LIFO registration order.
	trace = 0;
	{
		defer push_digit(1);
		defer push_digit(2);
		defer push_digit(3);
	}
	int lifo = trace;

	// Return evaluates expression before defer mutates locals.
	int rval = test_return_eval_order();

	// Implicit tail return evaluates tail before defer mutates locals.
	int tval = test_tail_eval_order();

	// Unreached branch defer does not fire.
	int cond_log = 0;
	if (0) {
		defer { cond_log += 100; }
	} else {
		defer { cond_log += 5; }
	}

	// Unbraced single-statement `defer` in `if` and `for`.
	trace = 0;
	if (1) defer push_digit(1);
	for (int i = 0; i < 1; ++i) defer push_digit(2);
	int unbr = trace;

	// Loop-body `defer` fires on each iteration, including `continue` and `break`.
	trace = 0;
	for (int i = 0; i < 4; ++i) {
		defer push_digit(1);
		if (i == 1) continue;
		if (i == 2) break;
	}
	int loop_log = trace;

	// `goto` leaving a deferred block runs its defers.
	int goto_log = 0;
	{
		defer { goto_log = 42; }
		goto after_blk;
	}
after_blk:;

	// Labeled block early yield unwinds defers.
	int bval = test_labeled_block_defer();

	// `switch` with braced defer in a case.
	int sw_log = 0;
	switch (2) {
	case 2: {
		defer { sw_log = 88; }
		break;
	}
	default:
		break;
	}

	printf("lifo=%d ret=%d/%d tail=%d/%d cond=%d unbr=%d loop=%d goto=%d blk=%d/%d sw=%d\n",
		lifo, rval, ret_side, tval, tail_side, cond_log, unbr, loop_log, goto_log, bval, blk_side, sw_log);
	fflush(stdout);
	return 0;
}
