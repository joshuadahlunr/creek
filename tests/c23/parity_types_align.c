// parity: c23
#include <stdio.h>
#include <stdalign.h>
#include <stdatomic.h>

struct Bits {
	signed int s : 5;
	unsigned int u : 6;
	int : 0;
	unsigned int hi : 4;
};

union U {
	int i;
	unsigned char b[4];
};

struct AlignedRec {
	alignas(32) int tag;
	double val;
};

static int next_seq(void) {
	static int cur = 100;
	cur += 5;
	return cur;
}

static int sum_vla(int n) {
	int buf[n];
	int total = 0;
	for (int i = 0; i < n; ++i) buf[i] = i * i;
	for (int i = 0; i < n; ++i) total += buf[i];
	return total + (int) (sizeof(buf) / sizeof(int));
}

int main(void) {
	struct Bits bf = { .s = -7, .u = 45, .hi = 11 };
	union U u = { .i = 0x01020304 };
	alignas(32) struct AlignedRec rec = { .tag = 9, .val = 2.5 };
	_Atomic int counter = 10;
	int prev = atomic_fetch_add(&counter, 7);
	int exp = 17;
	bool swapped = atomic_compare_exchange_strong(&counter, &exp, 30);
	int emp_arr[3] = {};
	int s1 = next_seq();
	int s2 = next_seq();
	printf("bf=%d,%u,%u u=%u,%u al=%zu/%zu seq=%d,%d vla=%d at=%d,%d,%d emp=%d\n",
		bf.s, bf.u, bf.hi, (unsigned) u.b[0], (unsigned) u.b[3],
		alignof(struct AlignedRec), (size_t) ((unsigned long) &rec % 32),
		s1, s2, sum_vla(6), prev, atomic_load(&counter), (int) swapped,
		emp_arr[0] + emp_arr[2]);
	return 0;
}
