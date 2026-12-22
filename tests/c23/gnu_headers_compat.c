// hdet: true
// expect: pack=5,6,8,5 macros=30,0,1,2,main,1970 zarr=4,8 stmt=47 bits=24,4,4,4660,305419896 mem=123456 ovf=0,30,1,0,1,1 fp=1,1,1
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#pragma pack(push, 1)
struct Pack1 {
	uint8_t tag;
	uint32_t value;
};
#pragma pack(push, 2)
struct Pack2 {
	uint8_t tag;
	uint32_t value;
};
#pragma pack(pop)
struct Pack1Restored {
	uint8_t tag;
	uint32_t value;
};
#pragma pack(pop)

struct PackNatural {
	uint8_t tag;
	uint32_t value;
};

_Pragma("pack(push, 1)")
struct PragmaOpPack1 {
	uint8_t tag;
	uint32_t value;
};
_Pragma("pack(pop)")

static_assert(sizeof(struct Pack1) == 5);
static_assert(offsetof(struct Pack1, value) == 1);
static_assert(sizeof(struct Pack2) == 6);
static_assert(offsetof(struct Pack2, value) == 2);
static_assert(sizeof(struct Pack1Restored) == 5);
static_assert(sizeof(struct PackNatural) == 8);
static_assert(sizeof(struct PragmaOpPack1) == 5);

#define ADD_PAIR(a, b) ((a) + (b))

struct ZeroPacket {
	uint32_t length;
	uint8_t data[0];
};

struct ZeroUnionHolder {
	uint32_t head;
	union {
		uint32_t inline_word;
		uint8_t cmd[0];
	};
};

static_assert(sizeof(struct ZeroPacket) == 4);
static_assert(sizeof(struct ZeroUnionHolder) == 8);

#if !__has_builtin(__builtin_clz) || !__has_builtin(__builtin_bswap32) || !__has_builtin(__builtin_add_overflow)
#error expected supported GNU builtins to report true via __has_builtin
#endif
#if __has_builtin(__builtin_creek_does_not_exist)
#error unexpected __has_builtin result for nonexistent builtin
#endif
static_assert(__builtin_types_compatible_p(int, int) == 1);
static_assert(__builtin_types_compatible_p(int, long) == 0);
static_assert(__builtin_constant_p(42) == 1);

static int is_nan_double(double v) {
	return v != v;
}

int main(void) {
	int ml = ADD_PAIR
		(10, 20);
	int c0 = __COUNTER__;
	int c1 = __COUNTER__;
	int c2 = __COUNTER__;
	const char *fn = __func__;
	int has_1970 = strstr(__DATE__, "1970") != NULL ? 1970 : 0;
	int line_ok = __LINE__ > 50 && strlen(__FILE__) > 0 && strlen(__TIME__) == 8;
	if (!line_ok) return 1;

	int base = 20;
	int stmt_val = ({
		typeof(base) doubled = base * 2;
		int extra = 7;
		__builtin_expect(doubled + extra, 47);
	});

	int clz_v = __builtin_clz(0x000000FFu);
	int ctz_v = __builtin_ctz(0x000000F0u);
	int pop_v = __builtin_popcount(0x000000F0u);
	uint16_t bs16 = __builtin_bswap16((uint16_t) 0x3412u);
	uint32_t bs32 = __builtin_bswap32(0x78563412u);

	char buf[8];
	__builtin_memset(buf, 0, sizeof(buf));
	__builtin_memcpy(buf, "123456", 6);
	char copy[8];
	__builtin_memset(copy, 0, sizeof(copy));
	__builtin_memmove(copy, buf, 6);

	int sum_out = 0;
	int add_ok = __builtin_add_overflow(10, 20, &sum_out);
	int add_ovf_out = 0;
	int add_ovf = __builtin_add_overflow(2147483647, 1, &add_ovf_out);
	int sub_out = 0;
	int sub_ok = __builtin_sub_overflow(50, 20, &sub_out);
	int sub_ovf_out = 0;
	int sub_ovf = __builtin_sub_overflow(-2147483647 - 1, 1, &sub_ovf_out);
	int mul_ovf_out = 0;
	int mul_ovf = __builtin_mul_overflow(100000, 100000, &mul_ovf_out);
	if (sub_out != 30) return 2;

	double inf_v = __builtin_inf();
	double hv_v = __builtin_huge_val();
	double nan_v = __builtin_nan("");
	int fp_inf = inf_v > 1e300;
	int fp_hv = hv_v == inf_v;
	int fp_nan = is_nan_double(nan_v);

	printf(
		"pack=%zu,%zu,%zu,%zu macros=%d,%d,%d,%d,%s,%d zarr=%zu,%zu stmt=%d bits=%d,%d,%d,%u,%u mem=%s ovf=%d,%d,%d,%d,%d,%d fp=%d,%d,%d\n",
		sizeof(struct Pack1), sizeof(struct Pack2), sizeof(struct PackNatural), sizeof(struct PragmaOpPack1),
		ml, c0, c1, c2, fn, has_1970,
		sizeof(struct ZeroPacket), sizeof(struct ZeroUnionHolder),
		stmt_val,
		clz_v, ctz_v, pop_v, (unsigned) bs16, (unsigned) bs32,
		copy,
		add_ok, sum_out, add_ovf, sub_ok, sub_ovf, mul_ovf,
		fp_inf, fp_hv, fp_nan
	);
	return 0;
}
