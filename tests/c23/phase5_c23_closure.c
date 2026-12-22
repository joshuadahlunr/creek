// parity: c23
#include <limits.h>
#include <stdbit.h>
#include <stdbool.h>
#include <stdckdint.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

static_assert(__STDC_VERSION_STDDEF_H__ == 202311L);
static_assert(__STDC_VERSION_LIMITS_H__ == 202311L);
static_assert(__STDC_VERSION_STDBIT_H__ == 202311L);
static_assert(__STDC_VERSION_STDCKDINT_H__ == 202311L);
static_assert(BITINT_MAXWIDTH >= 64);
static_assert(CHAR_WIDTH == 8);
static_assert(INT_WIDTH == 32);
static_assert(sizeof(_Float16) == 2);
static_assert(sizeof(_BitInt(3)) == 1);
static_assert(sizeof(_BitInt(17)) == 4);
static_assert(sizeof(_BitInt(64)) == 8);
static_assert(sizeof(_BitInt(65)) == 16);
static_assert(sizeof(_BitInt(128)) == 16);
static_assert(sizeof(_BitInt(256)) == 32);
static_assert(alignof(_BitInt(65)) == 8);
static_assert(alignof(_BitInt(128)) == 8);
static_assert(alignof(_BitInt(256)) == 8);

#define FLAG_A 1
#undef FLAG_B
static int check_elifdef(void) {
	int r = 0;
#ifdef FLAG_B
	r += 1;
#elifdef FLAG_A
	r += 10;
#else
	r += 100;
#endif
#ifdef FLAG_B
	r += 2;
#elifndef FLAG_B
	r += 20;
#endif
	return r;
}

static int unreachable_switch(int k) {
	switch (k) {
	case 0:
		return 11;
	case 1:
		return 22;
	default:
		unreachable();
	}
}

static const unsigned _BitInt(128) g_wide_const = 0x123456789abcdef0123456789abcdef0uwb;
static _BitInt(128) g_wide_signed = -100000000000000000000wb;

static void test_stdckdint(void) {
	int si = 0;
	bool o1 = ckd_add(&si, INT_MAX, 1);
	bool o2 = ckd_add(&si, 100, 23);
	int si2 = 0;
	bool o3 = ckd_sub(&si2, INT_MIN, 1);
	unsigned int ui = 0;
	bool o4 = ckd_sub(&ui, 3u, 5u);
	bool o5 = ckd_mul(&ui, 100000u, 100000u);
	unsigned long long ull = 0;
	bool o6 = ckd_mul(&ull, 100000ULL, 100000ULL);
	printf("ckd=%d,%d:%d,%d,%d,%d,%d:%llu\n",
		(int) o1, (int) o2, si, (int) o3, (int) o4, (int) o5, (int) o6, ull);
}

static void test_stdbit(void) {
	unsigned char uc = 0x0Cu;
	unsigned short us = 0x00F0u;
	unsigned int ui = 0x00010010u;
	unsigned long ul = 0x8000000000000001UL;
	unsigned long long ull0 = 0ULL;
	unsigned int all1 = ~0u;
	printf("bit1=%u,%u,%u,%u,%u,%u,%u\n",
		stdc_leading_zeros(uc), stdc_leading_ones((unsigned char) 0xF0u),
		stdc_trailing_zeros(uc), stdc_trailing_ones((unsigned char) 0x07u),
		stdc_first_leading_one(uc), stdc_first_leading_zero((unsigned char) 0xE0u),
		stdc_first_trailing_one(uc));
	printf("bit2=%u,%u,%u,%u,%u,%u,%u\n",
		stdc_first_trailing_zero((unsigned char) 0x0Fu),
		stdc_count_ones(ui), stdc_count_zeros(uc),
		(unsigned) stdc_has_single_bit(16u), (unsigned) stdc_has_single_bit(18u),
		stdc_bit_width(us), stdc_bit_width(ull0));
	printf("bit3=%u,%u,%u,%u,%u,%u,%d\n",
		(unsigned) stdc_bit_floor(19u), (unsigned) stdc_bit_floor(0u),
		(unsigned) stdc_bit_ceil(19u), (unsigned) stdc_bit_ceil(0u),
		stdc_count_ones(ul), stdc_leading_ones(all1),
		__STDC_ENDIAN_NATIVE__ == __STDC_ENDIAN_LITTLE__);
}

static void test_nullptr_and_typeof(void) {
	nullptr_t np = nullptr;
	int val = 42;
	int *ip = &val;
	int *z = nullptr;
	int g_np = _Generic(np, void *: 1, nullptr_t: 2, default: 3);
	int g_lit = _Generic(nullptr, void *: 1, nullptr_t: 2, default: 3);
	int *sel = (val > 0) ? ip : nullptr;
	int *sel2 = (val < 0) ? ip : nullptr;
	const int cx = 5;
	typeof_unqual(cx) mx = cx;
	mx += 7;
	typeof(const int *) cp = &cx;
	cp = &mx;
	const int arr[3] = {1, 2, 3};
	typeof_unqual(arr) marr = {4, 5, 6};
	marr[1] = 20;
	printf("np=%d,%d,%d,%d,%d,%d,%d,%d to=%d,%d,%d\n",
		g_np, g_lit, (int) (sizeof(nullptr_t) == sizeof(void *)),
		(int) (np == nullptr), (int) (z == nullptr), (int) ((bool) np),
		(int) (!np), (int) (sel == ip && sel2 == nullptr),
		mx, *cp, marr[1]);
}

static void test_floats(void) {
	_Float16 h1 = 1.5f16;
	_Float16 h2 = 2.25f16;
	_Float16 hs = h1 + h2;
	_Float16 hp = h1 * h2;
	_Float32 f1 = 2.5f32 * 4.0f32;
	_Float64 d1 = 3.5f64 - 1.25f64;
	int h_int = (int) hs;
	_Float16 from_int = (_Float16) 7;
	printf("flt=%.2f,%.3f,%.1f,%.2f,%d,%.1f,%d\n",
		(double) hs, (double) hp, (double) f1, (double) d1,
		h_int, (double) from_int, (int) (h1 < h2));
}

static void test_bitint(void) {
	unsigned _BitInt(3) u3 = 7uwb;
	u3 += 1uwb;
	unsigned _BitInt(3) u3_wrap = (unsigned _BitInt(3)) 11;
	signed _BitInt(4) s4 = 7wb;
	signed _BitInt(4) s4_neg = -8wb;
	signed _BitInt(4) s4_add = s4 + 1wb;
	unsigned _BitInt(17) u17 = 100000uwb;
	u17 += 50000uwb;
	signed _BitInt(17) s17 = -50000wb;
	s17 /= 7wb;

	unsigned _BitInt(128) a = 1uwb;
	a <<= 70;
	unsigned _BitInt(128) b = g_wide_const;
	unsigned _BitInt(128) sum = a + b;
	unsigned _BitInt(128) diff = sum - a;
	unsigned _BitInt(128) prod = ((unsigned _BitInt(128)) 0x100000001ULL) * ((unsigned _BitInt(128)) 0x100000002ULL);
	unsigned _BitInt(128) q = prod / ((unsigned _BitInt(128)) 0x100000001ULL);
	unsigned _BitInt(128) r = (prod + 17uwb) % ((unsigned _BitInt(128)) 0x100000001ULL);
	unsigned _BitInt(128) hi = (b >> 64);
	unsigned _BitInt(128) lo = b & 0xFFFFFFFFFFFFFFFFuwb;

	signed _BitInt(128) ws = g_wide_signed;
	signed _BitInt(128) wq = ws / ((signed _BitInt(128)) 1000000000000LL);
	signed _BitInt(128) wr = ws % ((signed _BitInt(128)) 97);
	signed _BitInt(128) wshr = ws >> 65;

	unsigned _BitInt(65) u65 = ((unsigned _BitInt(65)) 1uwb << 64) | 5uwb;
	unsigned _BitInt(65) u65_shl = u65 << 1;

	unsigned _BitInt(256) u256 = ((unsigned _BitInt(256)) 1uwb << 200) + 99uwb;
	unsigned _BitInt(256) u256_hi = u256 >> 200;

	printf("bi1=%u,%u,%d,%d,%d,%u,%d\n",
		(unsigned) u3, (unsigned) u3_wrap, (int) s4, (int) s4_neg, (int) s4_add,
		(unsigned) u17, (int) s17);
	printf("bi2=%d,%llx,%llx,%llx,%llu\n",
		(int) (diff == b), (unsigned long long) hi, (unsigned long long) lo,
		(unsigned long long) q, (unsigned long long) r);
	printf("bi3=%lld,%lld,%lld,%llu,%llu\n",
		(long long) wq, (long long) wr, (long long) wshr,
		(unsigned long long) u65_shl, (unsigned long long) u256_hi);
}

static void test_ucn_and_chars(void) {
	const char *e_acute = "\u00E9";
	const char *grin = "\U0001F600";
	unsigned char c8 = u8'A';
	unsigned short c16 = u'\u03B1';
	unsigned int c32 = U'\U0001F600';
	int cw = L'Z';
	printf("ucn=%02x%02x,%02x%02x%02x%02x,%u,%x,%x,%d\n",
		(unsigned char) e_acute[0], (unsigned char) e_acute[1],
		(unsigned char) grin[0], (unsigned char) grin[1],
		(unsigned char) grin[2], (unsigned char) grin[3],
		(unsigned) c8, (unsigned) c16, c32, cw);
}

int main(void) {
	printf("pp=%d unr=%d\n", check_elifdef(), unreachable_switch(1));
	test_stdckdint();
	test_stdbit();
	test_nullptr_and_typeof();
	test_floats();
	test_bitint();
	test_ucn_and_chars();
	return 0;
}
