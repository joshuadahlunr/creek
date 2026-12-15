// hdet: true
// expect: maxi=9 maxd=3.5 pick=22 deref=77 fill=10,11,12,13 tag=32,64

#include <stdio.h>

T max_val(comptime type T, T a, T b) {
	if (a > b) a else b
}

T pick_second(auto type T, T a, T b) {
	(void) a;
	b
}

T deref_val(auto type T, T *ptr) {
	*ptr
}

void fill_seq(comptime int N, int *out, int base) {
	for (int i = 0; i < N; i++) {
		out[i] = base + i;
	}
}

int tag_of(comptime type T, T x) {
	(void) x;
	comptime if (sizeof(T) == 8) { 64 } else { 32 }
}

int main(void) {
	int mi = max_val(int, 4, 9);
	double md = max_val(double, 3.5, 1.25);
	int pk = pick_second(11, 22);
	int target = 77;
	int dr = deref_val(&target);
	int buf[4];
	fill_seq(4, buf, 10);
	int t32 = tag_of(int, 1);
	int t64 = tag_of(double, 1.0);
	printf("maxi=%d maxd=%.1f pick=%d deref=%d fill=%d,%d,%d,%d tag=%d,%d\n",
		mi, md, pk, dr, buf[0], buf[1], buf[2], buf[3], t32, t64);
	return 0;
}
