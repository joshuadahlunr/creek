// expect: fix=0,1,4,9 fixc=100,1,200,9 dyn=7:0,1,4,9,16,25,36 auto=5:10,12,14,16,18 wh=4:1,2,3,4 dw=3:5,6,7 lbl=3:10,21,32 def=3:10,20,30,3 ret=4:2,4,6,8
#include <stdio.h>

static int defer_ticks = 0;

static void tick(void) {
	defer_ticks += 1;
}

int *make_evens(int n) {
	for (int i = 1; i <= n; ++i) {
		i * 2
	}
}

int main(void) {
	// Fixed-size array collecting loop.
	int sq[4] = for (int i = 0; i < 4; ++i) {
		i * i
	};

	// Fixed-size array collecting loop with `continue val;`.
	int sqc[4] = for (int i = 0; i < 4; ++i) {
		if (i == 0) continue 100;
		if (i == 2) continue 200;
		i * i
	};

	// Dynamic heap collecting loop growing past initial capacity (4 -> 8).
	int *dyn = for (int i = 0; i < 7; ++i) {
		i * i
	};
	size_t dyn_len = creek::loop_size(dyn);

	// `auto` deduction yields `T *` heap result.
	auto dyn2 = for (int i = 0; i < 5; ++i) {
		10 + i * 2
	};
	size_t dyn2_len = creek::loop_size(dyn2);

	// Collecting `while` loop.
	int wi = 0;
	int *wh = while (wi < 4) {
		wi += 1;
		wi
	};
	size_t wh_len = creek::loop_size(wh);

	// Collecting `do ... while` loop.
	int di = 5;
	int *dw = do {
		int cur = di;
		di += 1;
		cur
	} while (di < 8);
	size_t dw_len = creek::loop_size(dw);

	// Labeled collecting loop with `continue outer: val;` from an inner loop.
	int *lbl = outer: for (int r = 1; r <= 3; ++r) {
		for (int c = 0; c < 4; ++c) {
			if (c == r - 1) continue outer: r * 10 + c;
		}
		-1
	};
	size_t lbl_len = creek::loop_size(lbl);

	// Collecting loop with `defer` running on both `continue val;` and tail yield.
	int *def = for (int i = 1; i <= 3; ++i) {
		defer tick();
		if (i == 2) continue 20;
		i * 10
	};
	size_t def_len = creek::loop_size(def);

	// Implicit tail return of a dynamic collecting loop.
	int *ev = make_evens(4);
	size_t ev_len = creek::loop_size(ev);

	printf("fix=%d,%d,%d,%d fixc=%d,%d,%d,%d dyn=%zu:%d,%d,%d,%d,%d,%d,%d auto=%zu:%d,%d,%d,%d,%d wh=%zu:%d,%d,%d,%d dw=%zu:%d,%d,%d lbl=%zu:%d,%d,%d def=%zu:%d,%d,%d,%d ret=%zu:%d,%d,%d,%d\n",
		sq[0], sq[1], sq[2], sq[3],
		sqc[0], sqc[1], sqc[2], sqc[3],
		dyn_len, dyn[0], dyn[1], dyn[2], dyn[3], dyn[4], dyn[5], dyn[6],
		dyn2_len, dyn2[0], dyn2[1], dyn2[2], dyn2[3], dyn2[4],
		wh_len, wh[0], wh[1], wh[2], wh[3],
		dw_len, dw[0], dw[1], dw[2],
		lbl_len, lbl[0], lbl[1], lbl[2],
		def_len, def[0], def[1], def[2], defer_ticks,
		ev_len, ev[0], ev[1], ev[2], ev[3]);
	fflush(stdout);

	creek::free_loop_result(dyn);
	creek::free_loop_result(dyn2);
	creek::free_loop_result(wh);
	creek::free_loop_result(dw);
	creek::free_loop_result(lbl);
	creek::free_loop_result(def);
	creek::free_loop_result(ev);
	return 0;
}
