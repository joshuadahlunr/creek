// expect: mul=1,1 rem=0,0 neg=-2147483648 sar=-1,-1 align=16,32,32,7,9 packed=5,1,99 reloc=5,6,7,5,3 bits=5,-3,1 rel=3,30,-1 i64=0,-9223372036854775808,-7,1 f16=1.5
// Arithmetic, layout and relocations C11 leaves undefined or lays out differently unless the backend is careful (`N-Wrap`).
#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
struct Over { uint8_t tag; alignas(16) uint32_t value; uint8_t tail; };
struct Over32 { uint8_t tag; alignas(32) uint64_t value; };
#pragma pack(push, 1)
struct Packed { uint8_t a; uint32_t b; };
#pragma pack(pop)
struct Bits { unsigned a : 3; int b : 4; unsigned c : 1; };
static int one = 5, two[3] = { 5, 6, 7 };
struct Links { const int *a; const int *b; int (*f)(int); uint32_t pad; const char *s; };
static int thrice(int x) { return x * 3; }
static struct Links links = { &one, &two[1], thrice, 1, "abc" };
static struct Links *chain[2] = { &links, nullptr };
static int choose(int i) { switch (i) { case 0: return 3; case 1: return 30; case 2: return 31; case 3: return 32; case 4: return 33; default: break; } return -1; }
int main(void) {
	volatile uint16_t w = 65535; volatile int32_t lo = INT32_MIN, m1 = -1; volatile int16_t s16 = -1; volatile int8_t s8 = -1;
	uint16_t p = doir::std::integer::multiply((uint16_t)w, (uint16_t)w);
	uint16_t q = w; q *= w;
	int32_t r = doir::std::integer::remainder((int32_t)lo, (int32_t)m1);
	int64_t r64 = doir::std::integer::remainder((int64_t)INT64_MIN, (int64_t)m1);
	int32_t n = doir::std::integer::negate((int32_t)lo);
	printf("mul=%d,%d rem=%d,%d neg=%d sar=%d,%d", p, q, r, (int)r64, n, s16 >> 3, s8 >> 7);
	Over o = { 7, 9, 1 };
	printf(" align=%zu,%zu,%zu,%d,%d", offsetof(Over, value), offsetof(Over32, value), sizeof(Over) , o.tag, o.value);
	Packed k = { 1, 99 };
	printf(" packed=%zu,%d,%u", sizeof(Packed), k.a, k.b);
	printf(" reloc=%d,%d,%d,%d,%d", *links.a, *links.b, links.b[1], *chain[0]->a, links.f(1));
	Bits b = { 5, -3, 1 };
	printf(" bits=%d,%d,%d", b.a, b.b, b.c);
	volatile int i0 = 0, i1 = 1, i9 = 9;
	printf(" rel=%d,%d,%d", choose(i0), choose(i1), choose(i9));
	volatile int64_t big = INT64_MIN, m = -1, d = 7; printf(" i64=%d,%lld,%lld,%lld", (int)(doir::std::integer::remainder((int64_t)big, (int64_t)m)), (long long)doir::std::integer::divide((int64_t)big, (int64_t)m), (long long)doir::std::integer::divide((int64_t)d, (int64_t)m), (long long)doir::std::integer::remainder((int64_t)d, (int64_t)-2));
	volatile _Float16 h = 1.5f;
	printf(" f16=%.1f\n", (double)h);
	return 0;
}
