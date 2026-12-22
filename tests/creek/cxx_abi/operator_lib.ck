#include <stdbool.h>

export struct Vec {
	int x;
	int y;

	Vec operator+(const Self *self, Vec other) { return (Vec){ self->x + other.x, self->y + other.y }; }
	Vec operator-(const Self *self) { return (Vec){ -self->x, -self->y }; }
	int operator+=(Self *self, int delta) {
		self->x += delta;
		self->y += delta;
		return self->x + self->y;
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
	bool operator==(const Self *self, Vec other) { return self->x == other.x && self->y == other.y; }
	int operator<=>(const Self *self, Vec other) { return (self->x + self->y) - (other.x + other.y); }
	int operator()(const Self *self, int a, int b) { return self->x * a + self->y * b; }
	int operator[](const Self *self, int idx) { return idx == 0 ? self->x : self->y; }
	const Vec *operator->(const Self *self) { return self; }
	operator double(const Self *self) { return (double)(self->x + self->y) * 0.5; }
	operator bool(const Self *self) { return self->x != 0 || self->y != 0; }
};

export Vec operator+(int scale, Vec v) { return (Vec){ scale + v.x, scale + v.y }; }
export namespace geom {
	Vec operator-(Vec a, Vec b) { return (Vec){ a.x - b.x, a.y - b.y }; }
}
