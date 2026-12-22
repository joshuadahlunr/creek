// parity: c23
#include <stdio.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>

struct BitPack {
	signed int s5 : 5;
	unsigned int u4 : 4;
};

struct Pair {
	int x;
	double y;
};

static int g_void_hits = 0;

static void hit_a(void) {
	g_void_hits += 10;
}

static void hit_b(void) {
	g_void_hits += 20;
}

int main(void) {
	// 1. constexpr float exact 32-bit IEEE representation
	constexpr float cf = 1.5f;
	constexpr float cneg = -2.25f;
	int cf_ok = (cf == 1.5f && cneg == -2.25f && (int)(cf * 2.0f) == 3) ? 1 : 0;

	// 2. Bitfield store return value (truncated/sign-extended), prefix ++, volatile bitfield, integer promotion
	struct BitPack bp = { 0, 0 };
	int sr1 = (bp.s5 = 17);
	int sr2 = (bp.u4 = 19);
	int sr3 = ++bp.u4;
	int sr4 = bp.s5 + 100;
	volatile struct BitPack vbp = { 0, 0 };
	vbp.u4 = 11;
	int vr = vbp.u4;

	// 3. Address-of string literal & string indexing (including NUL terminator)
	const char (*sp)[6] = &"hello";
	int str_ok = (sizeof(*sp) == 6 && (*sp)[0] == 'h' && (*sp)[4] == 'o' && (*sp)[5] == '\0' && "abc"[3] == 0 && "abc"[1] == 'b') ? 1 : 0;

	// 4. Float ++/--, _Bool ++/--, _Atomic float & _Bool ++/-- and CAS compound assignment
	double df = 2.5;
	double df_pre = ++df;
	double df_post = df--;
	bool bf = false;
	bool b1 = ++bf;
	bool b2 = ++bf;
	bool b3 = --bf;

	_Atomic double ad = 4.0;
	double ad1 = ++ad;
	ad *= 3.0;
	ad -= 2.5;
	_Atomic int ai = 6;
	ai *= 7;
	ai /= 3;
	ai %= 10;
	ai <<= 2;
	ai >>= 1;
	_Atomic bool ab = false;
	bool ab1 = ++ab;
	bool ab2 = ++ab;

	// 5. Atomic pointer arithmetic scaling
	int nums[5] = { 10, 20, 30, 40, 50 };
	_Atomic(int *) ap = &nums[1];
	ap += 2;
	int ap_v1 = *ap;
	ap -= 1;
	int ap_v2 = *ap;

	// 6. Pointer subtraction scaling & mixed-qualifier comparison
	int *p_lo = &nums[1];
	const int *p_hi = &nums[4];
	ptrdiff_t idiff = p_hi - p_lo;
	struct Pair pairs[4] = { { 1, 1.0 }, { 2, 2.0 }, { 3, 3.0 }, { 4, 4.0 } };
	struct Pair *pp0 = &pairs[0];
	const struct Pair *pp3 = &pairs[3];
	ptrdiff_t pdiff = pp3 - pp0;
	int cmp_ok = (p_lo < p_hi && p_lo != p_hi && p_lo == &nums[1] && p_lo != nullptr && p_lo != NULL && p_lo != 0) ? 1 : 0;

	// 7. Shift promotion (result type is integerPromote(LHS), not RHS)
	int sh_sz = (int) sizeof(1 << 2ULL);
	int sh_val = 1 << 3ULL;

	// 8. Void ternary & mixed-pointer ternary
	int cond = 1;
	cond ? hit_a() : hit_b();
	(!cond) ? hit_a() : hit_b();
	const int *tp = cond ? p_hi : p_lo;
	int *tn = (!cond) ? p_lo : nullptr;
	int tern_ok = (g_void_hits == 30 && *tp == 50 && tn == nullptr) ? 1 : 0;

	// 9. Discarded volatile / _Atomic lvalues & __builtin_alloca
	volatile int vol_x = 77;
	vol_x;
	(void) vol_x;
	int comma_r = (vol_x, 9);
	int *abuf = (int *) __builtin_alloca(4 * sizeof(int));
	abuf[0] = 3;
	abuf[3] = 8;
	int alloca_sum = abuf[0] + abuf[3];

	printf(
		"s1=%d|%d,%d,%d,%d,%d|%d|%.1f,%.1f,%.1f,%d,%d,%d|%.1f,%.1f,%d,%d,%d|%d,%d|%td,%td,%d|%d,%d|%d|%d,%d\n",
		cf_ok, sr1, sr2, sr3, sr4, vr, str_ok,
		df_pre, df_post, df, (int) b1, (int) b2, (int) b3,
		ad1, (double) ad, (int) ai, (int) ab1, (int) ab2,
		ap_v1, ap_v2, idiff, pdiff, cmp_ok, sh_sz, sh_val, tern_ok, comma_r, alloca_sum
	);
	return 0;
}
