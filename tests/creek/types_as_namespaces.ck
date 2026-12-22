// expect: dim=2 norm=25 dot=11 add=4,6 bias=3 shared=9 tag=42 no_global_tag=1 box=11,2.5 color=1,20
// hdet: true
#include <stdio.h>

// Outer lexical function with same name as Vec2::norm2; CK-UFCS must prefer Vec2::norm2.
double norm2(const void *p) {
	(void)p;
	return -999.0;
}

struct Vec2 {
	double x;
	double y;

	constexpr type Scalar = double;
	constexpr int DIM = 2;
	static_assert(sizeof(Self) == 16);

	struct Tag {
		int code;
	};

	static int internal_bias = 3;
	static int bias_val(void) { return internal_bias; }
	extern int shared_count;

	Self zero(void) { return make(0.0, 0.0); }
	Self make(Scalar vx, Scalar vy) { return (Self){ vx, vy }; }
	double dot(const Self *self, const Self *other);

	constexpr if (DIM == 2) {
		double norm2(const Self *self) { return dot(self, self); }
	}
};

int Vec2::shared_count = 7;

double Vec2::dot(const Vec2 *self, const Vec2 *other) {
	return self->x * other->x + self->y * other->y;
}

namespace Vec2 {
	Self add(Self a, Self b) { return make(a.x + b.x, a.y + b.y); }
}

constexpr type V = Vec2;

constexpr type Box(constexpr type T) {
	return struct {
		T value;
		constexpr type ValueType = T;
		Self of(T v) { return (Self){ v }; }
		T get(const Self *self) { return self->value; }
	};
}

enum Color {
	COLOR_RED = 1,
	COLOR_GREEN = 2,
	COLOR_BLUE = 3
};

namespace Color {
	int weight(enum Color c) { return (int)c * 10; }
}

int main(void) {
	Vec2::Scalar s = 3.0;
	V::Scalar t = 4.0;
	Vec2 a = V::make(s, t);
	Vec2 z = V::zero();
	Vec2 b = Vec2::make(1.0, 2.0);
	Vec2 sum = Vec2::add(a, b);
	Vec2::shared_count += 2;
	Vec2::Tag tag = { 42 };
	int no_global_tag = (!compiles(sizeof(struct Tag))) && compiles(sizeof(Vec2::Tag));

	Box(int)::ValueType bi = Box(int)::of(11).get();
	Box(double)::ValueType bd = Box(double)::of(2.5).get();

	enum Color c1 = COLOR_RED;
	enum Color c2 = Color::COLOR_GREEN;

	printf("dim=%d norm=%.0f dot=%.0f add=%.0f,%.0f bias=%d shared=%d tag=%d no_global_tag=%d box=%d,%.1f color=%d,%d\n",
		Vec2::DIM + (int)z.x,
		a.norm2(),
		a.dot(&b),
		sum.x,
		sum.y,
		Vec2::bias_val(),
		Vec2::shared_count,
		tag.code,
		no_global_tag,
		bi,
		bd,
		(int)c1,
		c2.weight());
	return 0;
}
