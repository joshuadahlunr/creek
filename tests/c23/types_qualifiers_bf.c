// expect: al=1 sz=64 tls=42 vol=15 atom=10,1,25 bf=6,-3,11 vla=35
#include <stdio.h>
#include <stdalign.h>
#include <stdatomic.h>

alignas(64) int g_aligned64 = 7;
thread_local int g_tls = 41;

struct Bits {
	unsigned int a : 3;
	int b : 5;
	unsigned int : 0;
	unsigned int c : 4;
};

struct SAlign {
	alignas(64) int v;
};

int sum_vla(int n) {
	int buf[n];
	for (int i = 0; i < n; ++i) buf[i] = i + 1;
	int total = 0;
	for (int i = 0; i < n; ++i) total += buf[i];
	return total + (int) sizeof(buf);
}

int main(void) {
	alignas(64) int loc64 = 9;
	int al_ok = (((unsigned long) &g_aligned64 % 64) == 0) && (((unsigned long) &loc64 % 64) == 0);
	g_tls += 1;
	volatile int vol = 12;
	volatile int *vp = &vol;
	*vp = *vp + 3;
	atomic_int atom = 10;
	int prev = atomic_fetch_add(&atom, 5);
	atom += 2;
	++atom;
	int expected = 18;
	int cas_ok = atomic_compare_exchange_strong(&atom, &expected, 25);
	struct Bits bf = { .a = 5, .b = -3, .c = 11 };
	bf.a++;
	printf("al=%d sz=%lu tls=%d vol=%d atom=%d,%d,%d bf=%u,%d,%u vla=%d\n",
		al_ok, (unsigned long) alignof(struct SAlign), g_tls, vol,
		prev, cas_ok, atomic_load(&atom), bf.a, bf.b, bf.c, sum_vla(5));
	fflush(stdout);
	return 0;
}
