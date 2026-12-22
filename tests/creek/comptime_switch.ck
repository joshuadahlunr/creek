// expect: ct=42,100 types=1,1,2,3,4,0 auto=10,2.50 str=0,1,-1 sizes=1,4,8 stmt=123
// hdet: true
#include <stdio.h>

struct Tag {
	int v;
};

constexpr int CT_N = constexpr switch (5) {
	case 1..=3 => 10;
	case 4..=6 => 42;
	default    => 0;
};
static_assert(CT_N == 42);

constexpr int CT_GUARD = constexpr switch (25) {
	case n if (n > 20) => n * 4;
	default            => 0;
};
static_assert(CT_GUARD == 100);

int type_rank(constexpr type T) {
	return constexpr switch (T) {
		case int | long   => 1;
		case double       => 2;
		case type(int *)  => 3;
		case Tag          => 4;
		default           => 0;
	};
}

// Different arms yield different types (untaken arms are never lowered).
T pick_value(constexpr type T) {
	return constexpr switch (T) {
		case int    => 10;
		case double => 2.5;
		default     => (T)0;
	};
}

int axis_index(constexpr char[] name) {
	return constexpr switch (name) {
		case "x" | "r" => 0;
		case "y" | "g" => 1;
		default        => -1;
	};
}

constexpr type IntOfBits(constexpr int bits) {
	return constexpr switch (bits) {
		case 8  => signed char;
		case 32 => int;
		case 64 => long;
		default => int;
	};
}

int main(void) {
	int r0 = type_rank(int);
	int r1 = type_rank(long);
	int r2 = type_rank(double);
	int r3 = type_rank(type(int *));
	int r4 = type_rank(Tag);
	int r5 = type_rank(float);

	auto vi = pick_value(int);
	auto vd = pick_value(double);

	int a0 = axis_index("r");
	int a1 = axis_index("y");
	int a2 = axis_index("z");

	IntOfBits(8) b8 = 1;
	IntOfBits(32) b32 = 2;
	IntOfBits(64) b64 = 3;

	int st = 0;
	constexpr switch (2) {
		case 1 => { st = 999; }
		case 2 => { st = 123; }
		default => { st = 0; }
	}

	printf("ct=%d,%d types=%d,%d,%d,%d,%d,%d auto=%d,%.2f str=%d,%d,%d sizes=%d,%d,%d stmt=%d\n",
		CT_N, CT_GUARD,
		r0, r1, r2, r3, r4, r5,
		vi, vd,
		a0, a1, a2,
		(int)sizeof(b8), (int)sizeof(b32), (int)sizeof(b64),
		st);
	return 0;
}
