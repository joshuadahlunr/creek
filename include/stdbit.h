#ifndef _CREEK_BUILTIN_STDBIT_H
#define _CREEK_BUILTIN_STDBIT_H

#define __STDC_VERSION_STDBIT_H__ 202311L

#define __STDC_ENDIAN_LITTLE__ 1234
#define __STDC_ENDIAN_BIG__ 4321
#define __STDC_ENDIAN_NATIVE__ __STDC_ENDIAN_LITTLE__

static inline unsigned int stdc_leading_zeros_uc(unsigned char value) {
	return value == 0 ? 8u : (unsigned int)__builtin_clz((unsigned int)value) - (unsigned int)(sizeof(unsigned int) * 8u - 8u);
}

static inline unsigned int stdc_leading_zeros_us(unsigned short value) {
	return value == 0 ? 16u : (unsigned int)__builtin_clz((unsigned int)value) - (unsigned int)(sizeof(unsigned int) * 8u - 16u);
}

static inline unsigned int stdc_leading_zeros_ui(unsigned int value) {
	return value == 0 ? (unsigned int)(sizeof(unsigned int) * 8u) : (unsigned int)__builtin_clz(value);
}

static inline unsigned int stdc_leading_zeros_ul(unsigned long value) {
	return value == 0 ? (unsigned int)(sizeof(unsigned long) * 8u) : (unsigned int)__builtin_clzl(value);
}

static inline unsigned int stdc_leading_zeros_ull(unsigned long long value) {
	return value == 0 ? (unsigned int)(sizeof(unsigned long long) * 8u) : (unsigned int)__builtin_clzll(value);
}

static inline unsigned int stdc_leading_ones_uc(unsigned char value) {
	return stdc_leading_zeros_uc((unsigned char)(~value));
}

static inline unsigned int stdc_leading_ones_us(unsigned short value) {
	return stdc_leading_zeros_us((unsigned short)(~value));
}

static inline unsigned int stdc_leading_ones_ui(unsigned int value) {
	return stdc_leading_zeros_ui(~value);
}

static inline unsigned int stdc_leading_ones_ul(unsigned long value) {
	return stdc_leading_zeros_ul(~value);
}

static inline unsigned int stdc_leading_ones_ull(unsigned long long value) {
	return stdc_leading_zeros_ull(~value);
}

static inline unsigned int stdc_trailing_zeros_uc(unsigned char value) {
	return value == 0 ? 8u : (unsigned int)__builtin_ctz((unsigned int)value);
}

static inline unsigned int stdc_trailing_zeros_us(unsigned short value) {
	return value == 0 ? 16u : (unsigned int)__builtin_ctz((unsigned int)value);
}

static inline unsigned int stdc_trailing_zeros_ui(unsigned int value) {
	return value == 0 ? (unsigned int)(sizeof(unsigned int) * 8u) : (unsigned int)__builtin_ctz(value);
}

static inline unsigned int stdc_trailing_zeros_ul(unsigned long value) {
	return value == 0 ? (unsigned int)(sizeof(unsigned long) * 8u) : (unsigned int)__builtin_ctzl(value);
}

static inline unsigned int stdc_trailing_zeros_ull(unsigned long long value) {
	return value == 0 ? (unsigned int)(sizeof(unsigned long long) * 8u) : (unsigned int)__builtin_ctzll(value);
}

static inline unsigned int stdc_trailing_ones_uc(unsigned char value) {
	return stdc_trailing_zeros_uc((unsigned char)(~value));
}

static inline unsigned int stdc_trailing_ones_us(unsigned short value) {
	return stdc_trailing_zeros_us((unsigned short)(~value));
}

static inline unsigned int stdc_trailing_ones_ui(unsigned int value) {
	return stdc_trailing_zeros_ui(~value);
}

static inline unsigned int stdc_trailing_ones_ul(unsigned long value) {
	return stdc_trailing_zeros_ul(~value);
}

static inline unsigned int stdc_trailing_ones_ull(unsigned long long value) {
	return stdc_trailing_zeros_ull(~value);
}

static inline unsigned int stdc_first_leading_zero_uc(unsigned char value) {
	return value == (unsigned char)(~0u) ? 0u : stdc_leading_ones_uc(value) + 1u;
}

static inline unsigned int stdc_first_leading_zero_us(unsigned short value) {
	return value == (unsigned short)(~0u) ? 0u : stdc_leading_ones_us(value) + 1u;
}

static inline unsigned int stdc_first_leading_zero_ui(unsigned int value) {
	return value == ~0u ? 0u : stdc_leading_ones_ui(value) + 1u;
}

static inline unsigned int stdc_first_leading_zero_ul(unsigned long value) {
	return value == ~0ul ? 0u : stdc_leading_ones_ul(value) + 1u;
}

static inline unsigned int stdc_first_leading_zero_ull(unsigned long long value) {
	return value == ~0ull ? 0u : stdc_leading_ones_ull(value) + 1u;
}

static inline unsigned int stdc_first_leading_one_uc(unsigned char value) {
	return value == 0 ? 0u : stdc_leading_zeros_uc(value) + 1u;
}

static inline unsigned int stdc_first_leading_one_us(unsigned short value) {
	return value == 0 ? 0u : stdc_leading_zeros_us(value) + 1u;
}

static inline unsigned int stdc_first_leading_one_ui(unsigned int value) {
	return value == 0 ? 0u : stdc_leading_zeros_ui(value) + 1u;
}

static inline unsigned int stdc_first_leading_one_ul(unsigned long value) {
	return value == 0 ? 0u : stdc_leading_zeros_ul(value) + 1u;
}

static inline unsigned int stdc_first_leading_one_ull(unsigned long long value) {
	return value == 0 ? 0u : stdc_leading_zeros_ull(value) + 1u;
}

static inline unsigned int stdc_first_trailing_zero_uc(unsigned char value) {
	return value == (unsigned char)(~0u) ? 0u : stdc_trailing_ones_uc(value) + 1u;
}

static inline unsigned int stdc_first_trailing_zero_us(unsigned short value) {
	return value == (unsigned short)(~0u) ? 0u : stdc_trailing_ones_us(value) + 1u;
}

static inline unsigned int stdc_first_trailing_zero_ui(unsigned int value) {
	return value == ~0u ? 0u : stdc_trailing_ones_ui(value) + 1u;
}

static inline unsigned int stdc_first_trailing_zero_ul(unsigned long value) {
	return value == ~0ul ? 0u : stdc_trailing_ones_ul(value) + 1u;
}

static inline unsigned int stdc_first_trailing_zero_ull(unsigned long long value) {
	return value == ~0ull ? 0u : stdc_trailing_ones_ull(value) + 1u;
}

static inline unsigned int stdc_first_trailing_one_uc(unsigned char value) {
	return value == 0 ? 0u : stdc_trailing_zeros_uc(value) + 1u;
}

static inline unsigned int stdc_first_trailing_one_us(unsigned short value) {
	return value == 0 ? 0u : stdc_trailing_zeros_us(value) + 1u;
}

static inline unsigned int stdc_first_trailing_one_ui(unsigned int value) {
	return value == 0 ? 0u : stdc_trailing_zeros_ui(value) + 1u;
}

static inline unsigned int stdc_first_trailing_one_ul(unsigned long value) {
	return value == 0 ? 0u : stdc_trailing_zeros_ul(value) + 1u;
}

static inline unsigned int stdc_first_trailing_one_ull(unsigned long long value) {
	return value == 0 ? 0u : stdc_trailing_zeros_ull(value) + 1u;
}

static inline unsigned int stdc_count_ones_uc(unsigned char value) {
	return (unsigned int)__builtin_popcount((unsigned int)value);
}

static inline unsigned int stdc_count_ones_us(unsigned short value) {
	return (unsigned int)__builtin_popcount((unsigned int)value);
}

static inline unsigned int stdc_count_ones_ui(unsigned int value) {
	return (unsigned int)__builtin_popcount(value);
}

static inline unsigned int stdc_count_ones_ul(unsigned long value) {
	return (unsigned int)__builtin_popcountl(value);
}

static inline unsigned int stdc_count_ones_ull(unsigned long long value) {
	return (unsigned int)__builtin_popcountll(value);
}

static inline unsigned int stdc_count_zeros_uc(unsigned char value) {
	return 8u - stdc_count_ones_uc(value);
}

static inline unsigned int stdc_count_zeros_us(unsigned short value) {
	return 16u - stdc_count_ones_us(value);
}

static inline unsigned int stdc_count_zeros_ui(unsigned int value) {
	return (unsigned int)(sizeof(unsigned int) * 8u) - stdc_count_ones_ui(value);
}

static inline unsigned int stdc_count_zeros_ul(unsigned long value) {
	return (unsigned int)(sizeof(unsigned long) * 8u) - stdc_count_ones_ul(value);
}

static inline unsigned int stdc_count_zeros_ull(unsigned long long value) {
	return (unsigned int)(sizeof(unsigned long long) * 8u) - stdc_count_ones_ull(value);
}

static inline bool stdc_has_single_bit_uc(unsigned char value) {
	return value != 0 && (value & (unsigned char)(value - 1u)) == 0;
}

static inline bool stdc_has_single_bit_us(unsigned short value) {
	return value != 0 && (value & (unsigned short)(value - 1u)) == 0;
}

static inline bool stdc_has_single_bit_ui(unsigned int value) {
	return value != 0u && (value & (value - 1u)) == 0u;
}

static inline bool stdc_has_single_bit_ul(unsigned long value) {
	return value != 0ul && (value & (value - 1ul)) == 0ul;
}

static inline bool stdc_has_single_bit_ull(unsigned long long value) {
	return value != 0ull && (value & (value - 1ull)) == 0ull;
}

static inline unsigned int stdc_bit_width_uc(unsigned char value) {
	return 8u - stdc_leading_zeros_uc(value);
}

static inline unsigned int stdc_bit_width_us(unsigned short value) {
	return 16u - stdc_leading_zeros_us(value);
}

static inline unsigned int stdc_bit_width_ui(unsigned int value) {
	return (unsigned int)(sizeof(unsigned int) * 8u) - stdc_leading_zeros_ui(value);
}

static inline unsigned int stdc_bit_width_ul(unsigned long value) {
	return (unsigned int)(sizeof(unsigned long) * 8u) - stdc_leading_zeros_ul(value);
}

static inline unsigned int stdc_bit_width_ull(unsigned long long value) {
	return (unsigned int)(sizeof(unsigned long long) * 8u) - stdc_leading_zeros_ull(value);
}

static inline unsigned char stdc_bit_floor_uc(unsigned char value) {
	return value == 0 ? (unsigned char)0 : (unsigned char)(1u << (stdc_bit_width_uc(value) - 1u));
}

static inline unsigned short stdc_bit_floor_us(unsigned short value) {
	return value == 0 ? (unsigned short)0 : (unsigned short)(1u << (stdc_bit_width_us(value) - 1u));
}

static inline unsigned int stdc_bit_floor_ui(unsigned int value) {
	return value == 0u ? 0u : (1u << (stdc_bit_width_ui(value) - 1u));
}

static inline unsigned long stdc_bit_floor_ul(unsigned long value) {
	return value == 0ul ? 0ul : (1ul << (stdc_bit_width_ul(value) - 1u));
}

static inline unsigned long long stdc_bit_floor_ull(unsigned long long value) {
	return value == 0ull ? 0ull : (1ull << (stdc_bit_width_ull(value) - 1u));
}

static inline unsigned char stdc_bit_ceil_uc(unsigned char value) {
	if (value <= 1u) return (unsigned char)1;
	unsigned int width = stdc_bit_width_uc((unsigned char)(value - 1u));
	return width >= 8u ? (unsigned char)0 : (unsigned char)(1u << width);
}

static inline unsigned short stdc_bit_ceil_us(unsigned short value) {
	if (value <= 1u) return (unsigned short)1;
	unsigned int width = stdc_bit_width_us((unsigned short)(value - 1u));
	return width >= 16u ? (unsigned short)0 : (unsigned short)(1u << width);
}

static inline unsigned int stdc_bit_ceil_ui(unsigned int value) {
	if (value <= 1u) return 1u;
	unsigned int width = stdc_bit_width_ui(value - 1u);
	return width >= (unsigned int)(sizeof(unsigned int) * 8u) ? 0u : (1u << width);
}

static inline unsigned long stdc_bit_ceil_ul(unsigned long value) {
	if (value <= 1ul) return 1ul;
	unsigned int width = stdc_bit_width_ul(value - 1ul);
	return width >= (unsigned int)(sizeof(unsigned long) * 8u) ? 0ul : (1ul << width);
}

static inline unsigned long long stdc_bit_ceil_ull(unsigned long long value) {
	if (value <= 1ull) return 1ull;
	unsigned int width = stdc_bit_width_ull(value - 1ull);
	return width >= (unsigned int)(sizeof(unsigned long long) * 8u) ? 0ull : (1ull << width);
}

#define stdc_leading_zeros(value) _Generic((value), \
	unsigned char: stdc_leading_zeros_uc((value)), \
	unsigned short: stdc_leading_zeros_us((value)), \
	unsigned int: stdc_leading_zeros_ui((value)), \
	unsigned long: stdc_leading_zeros_ul((value)), \
	unsigned long long: stdc_leading_zeros_ull((value)))

#define stdc_leading_ones(value) _Generic((value), \
	unsigned char: stdc_leading_ones_uc((value)), \
	unsigned short: stdc_leading_ones_us((value)), \
	unsigned int: stdc_leading_ones_ui((value)), \
	unsigned long: stdc_leading_ones_ul((value)), \
	unsigned long long: stdc_leading_ones_ull((value)))

#define stdc_trailing_zeros(value) _Generic((value), \
	unsigned char: stdc_trailing_zeros_uc((value)), \
	unsigned short: stdc_trailing_zeros_us((value)), \
	unsigned int: stdc_trailing_zeros_ui((value)), \
	unsigned long: stdc_trailing_zeros_ul((value)), \
	unsigned long long: stdc_trailing_zeros_ull((value)))

#define stdc_trailing_ones(value) _Generic((value), \
	unsigned char: stdc_trailing_ones_uc((value)), \
	unsigned short: stdc_trailing_ones_us((value)), \
	unsigned int: stdc_trailing_ones_ui((value)), \
	unsigned long: stdc_trailing_ones_ul((value)), \
	unsigned long long: stdc_trailing_ones_ull((value)))

#define stdc_first_leading_zero(value) _Generic((value), \
	unsigned char: stdc_first_leading_zero_uc((value)), \
	unsigned short: stdc_first_leading_zero_us((value)), \
	unsigned int: stdc_first_leading_zero_ui((value)), \
	unsigned long: stdc_first_leading_zero_ul((value)), \
	unsigned long long: stdc_first_leading_zero_ull((value)))

#define stdc_first_leading_one(value) _Generic((value), \
	unsigned char: stdc_first_leading_one_uc((value)), \
	unsigned short: stdc_first_leading_one_us((value)), \
	unsigned int: stdc_first_leading_one_ui((value)), \
	unsigned long: stdc_first_leading_one_ul((value)), \
	unsigned long long: stdc_first_leading_one_ull((value)))

#define stdc_first_trailing_zero(value) _Generic((value), \
	unsigned char: stdc_first_trailing_zero_uc((value)), \
	unsigned short: stdc_first_trailing_zero_us((value)), \
	unsigned int: stdc_first_trailing_zero_ui((value)), \
	unsigned long: stdc_first_trailing_zero_ul((value)), \
	unsigned long long: stdc_first_trailing_zero_ull((value)))

#define stdc_first_trailing_one(value) _Generic((value), \
	unsigned char: stdc_first_trailing_one_uc((value)), \
	unsigned short: stdc_first_trailing_one_us((value)), \
	unsigned int: stdc_first_trailing_one_ui((value)), \
	unsigned long: stdc_first_trailing_one_ul((value)), \
	unsigned long long: stdc_first_trailing_one_ull((value)))

#define stdc_count_zeros(value) _Generic((value), \
	unsigned char: stdc_count_zeros_uc((value)), \
	unsigned short: stdc_count_zeros_us((value)), \
	unsigned int: stdc_count_zeros_ui((value)), \
	unsigned long: stdc_count_zeros_ul((value)), \
	unsigned long long: stdc_count_zeros_ull((value)))

#define stdc_count_ones(value) _Generic((value), \
	unsigned char: stdc_count_ones_uc((value)), \
	unsigned short: stdc_count_ones_us((value)), \
	unsigned int: stdc_count_ones_ui((value)), \
	unsigned long: stdc_count_ones_ul((value)), \
	unsigned long long: stdc_count_ones_ull((value)))

#define stdc_has_single_bit(value) _Generic((value), \
	unsigned char: stdc_has_single_bit_uc((value)), \
	unsigned short: stdc_has_single_bit_us((value)), \
	unsigned int: stdc_has_single_bit_ui((value)), \
	unsigned long: stdc_has_single_bit_ul((value)), \
	unsigned long long: stdc_has_single_bit_ull((value)))

#define stdc_bit_width(value) _Generic((value), \
	unsigned char: stdc_bit_width_uc((value)), \
	unsigned short: stdc_bit_width_us((value)), \
	unsigned int: stdc_bit_width_ui((value)), \
	unsigned long: stdc_bit_width_ul((value)), \
	unsigned long long: stdc_bit_width_ull((value)))

#define stdc_bit_floor(value) _Generic((value), \
	unsigned char: stdc_bit_floor_uc((value)), \
	unsigned short: stdc_bit_floor_us((value)), \
	unsigned int: stdc_bit_floor_ui((value)), \
	unsigned long: stdc_bit_floor_ul((value)), \
	unsigned long long: stdc_bit_floor_ull((value)))

#define stdc_bit_ceil(value) _Generic((value), \
	unsigned char: stdc_bit_ceil_uc((value)), \
	unsigned short: stdc_bit_ceil_us((value)), \
	unsigned int: stdc_bit_ceil_ui((value)), \
	unsigned long: stdc_bit_ceil_ul((value)), \
	unsigned long long: stdc_bit_ceil_ull((value)))

#endif
