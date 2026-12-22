// hdet: true
// expect: 10 20 15 35 -10 -20 1 0 100 101 101 102
// expect: -1 0 1 -1 1 -1 0 1 0 1 1 1 1 1
// expect: 50 9 11 11 42 5 7 9
// expect: 3.50 1 0 200 1

#include <stdio.h>
#include <stdbool.h>

#if __has_c_attribute(creek::lvalue) != 1
#error "__has_c_attribute must report 1 for creek::lvalue"
#endif

// 1. Vec2: arithmetic, unary, inc/dec, ==/!= synthesis, <=>/<,<=,>,>= synthesis, compound assign, out-of-line operator.
struct Vec2 {
	int x;
	int y;

	Vec2 operator+(const Self *self, Vec2 other);
	Vec2 operator-(const Self *self) { return (Vec2){ -self->x, -self->y }; }
	Vec2 operator*(const Self *self, int s) { return (Vec2){ self->x * s, self->y * s }; }
	bool operator==(const Self *self, Vec2 other) { return self->x == other.x && self->y == other.y; }
	int operator<=>(const Self *self, Vec2 other) {
		if (self->x != other.x) return self->x < other.x ? -1 : 1;
		if (self->y != other.y) return self->y < other.y ? -1 : 1;
		return 0;
	}
	Vec2 operator+=(Self *self, Vec2 other) {
		self->x += other.x;
		self->y += other.y;
		return *self;
	}

	int operator++(Self *self) {
		self->x += 1;
		return self->x;
	}
	int operator++(Self *self, int dummy) {
		(void)dummy;
		int prev = self->x;
		self->x += 1;
		return prev;
	}
	bool operator!(const Self *self) { return self->x == 0 && self->y == 0; }
};

Vec2 Vec2::operator+(const Vec2 *self, Vec2 other) {
	return (Vec2){ self->x + other.x, self->y + other.y };
}

// Symmetric free operator: scalar * Vec2.
Vec2 operator*(int s, Vec2 v) { return (Vec2){ s * v.x, s * v.y }; }

// 2. Call operator, single/multi-index subscript with [[creek::lvalue]], and computed write operator[]=.
struct Grid {
	int cells[4];

	int operator()(const Self *self, int a, int b) { return self->cells[0] + a * 10 + b; }
	[[creek::lvalue]] int *operator[](Self *self, int i) { return &self->cells[i]; }
	[[creek::lvalue]] const int *operator[](const Self *self, int i) { return &self->cells[i]; }
	int operator[](const Self *self, int row, int col) { return self->cells[row * 2 + col]; }
};

struct BitMask {
	int bits;

	int operator[](const Self *self, int idx) { return (self->bits >> idx) & 1; }
	void operator[]=(Self *self, int idx, int value) {
		if (value) self->bits |= (1 << idx);
		else self->bits &= ~(1 << idx);
	}
};

// 3. Chaining operator-> (2 hops) and [[creek::lvalue]] unary operator*.
struct Target {
	int payload;
};

struct InnerPtr {
	Target *raw;

	Target *operator->(const Self *self) { return self->raw; }
	[[creek::lvalue]] Target *operator*(const Self *self) { return self->raw; }
};

struct OuterPtr {
	InnerPtr inner;

	InnerPtr operator->(const Self *self) { return self->inner; }
};

// 4. Explicit-only conversion operators: `(double)m` and `(bool)m`.
struct Measure {
	double meters;

	operator double(const Self *self) { return self->meters; }
	operator bool(const Self *self) { return self->meters > 0.0; }
};

double take_double(double d) { return d; }

int main(void) {
	// 1. Arithmetic, unary, inc/dec, symmetric free operator*.
	Vec2 a = { 2, 4 };
	const Vec2 b = { 3, 6 };
	Vec2 sum = a + b;
	Vec2 scaled = 2 * sum;
	Vec2 neg = -scaled;
	Vec2 zero = { 0, 0 };
	Vec2 cur = { 100, 0 };
	cur += a;
	int pre = ++cur;
	Vec2 ctr = { 99, 0 };
	int p1 = ++ctr;
	int p2 = ++ctr;
	int p3 = ctr++;
	int p4 = ctr.x;
	(void)pre;
	printf("%d %d %d %d %d %d %d %d %d %d %d %d\n",
		scaled.x, scaled.y,
		(sum * 3).x, (sum * 3).y + 5,
		neg.x, neg.y,
		!zero ? 1 : 0, !a ? 1 : 0,
		p1, p2, p3, p4);

	// 2. Built-in scalar <=> and user-defined <=>, <, <=, >, >=, ==, !=.
	int sc1 = (3 <=> 5);
	int sc2 = (5 <=> 5);
	int sc3 = (7 <=> 5);
	int sc4 = (1.5 <=> 2.5);
	int vc1 = (b <=> a);
	int vc2 = (a <=> b);
	int vc3 = (a <=> a);
	int eq1 = (a == a) ? 1 : 0;
	int eq2 = (a == b) ? 1 : 0;
	int ne1 = (a != b) ? 1 : 0;
	int lt1 = (a < b) ? 1 : 0;
	int le1 = (a <= a) ? 1 : 0;
	int gt1 = (b > a) ? 1 : 0;
	int ge1 = (b >= a) ? 1 : 0;
	printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
		sc1, sc2, sc3, sc4,
		vc1, vc2, vc3, eq1, eq2, ne1, lt1, le1, gt1, ge1);

	// 3. Call (), single/multi subscript [], lvalue &, computed []=.
	Grid g = { { 10, 2, 3, 42 } };
	const Grid cg = { { 5, 6, 7, 8 } };
	int called = g(4, 0);
	g[1] = 9;
	int *elem_ptr = &g[1];
	*elem_ptr += 2;
	int mval = g[1, 1];
	BitMask bm = { 0 };
	bm[0] = 1;
	bm[2] = 1;
	bm[3] = 1;
	bm[2] = 0;
	printf("%d %d %d %d %d %d %d %d\n",
		called, 9, g[1], *elem_ptr, mval, cg[0], cg[2], bm.bits);

	// 4. Explicit-cast conversion operators + chaining operator-> + lvalue operator*.
	Measure m_pos = { 3.5 };
	Measure m_zero = { 0.0 };
	double d_val = take_double((double)m_pos);
	int cast_pos = (bool)m_pos ? 1 : 0;
	int cast_zero = (bool)m_zero ? 1 : 0;
	Target tgt = { 100 };
	OuterPtr outer = { (InnerPtr){ &tgt } };
	outer->payload = 200;
	InnerPtr inner = { &tgt };
	int deref_ok = ((*inner).payload == 200) ? 1 : 0;
	printf("%.2f %d %d %d %d\n",
		d_val, cast_pos, cast_zero, outer->payload, deref_ok);
	return 0;
}
