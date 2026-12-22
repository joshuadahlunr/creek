#include <cstdio>

struct Vec {
	int x;
	int y;

	Vec operator+(Vec other) const;
	Vec operator-() const;
	int operator+=(int delta);
	int operator++();
	int operator++(int);
	bool operator==(Vec other) const;
	int operator<=>(Vec other) const;
	int operator()(int a, int b) const;
	int operator[](int idx) const;
	const Vec *operator->() const;
	operator double() const;
	explicit operator bool() const;
};

Vec operator+(int scale, Vec v);

namespace geom {
	Vec operator-(Vec a, Vec b);
}

int main() {
	Vec a{3, 5};
	Vec b{2, 4};
	Vec sum = a + b;
	Vec neg = -a;
	Vec scaled = 10 + b;
	Vec diff = geom::operator-(a, b);
	int acc = (a += 2);
	int pre = ++a;
	int post = a++;
	bool eq = (b == Vec{2, 4});
	int cmp = (sum <=> b);
	int called = b(3, 4);
	int elem1 = b[1];
	int arrow_y = b->y;
	double avg = b;
	bool truth = static_cast<bool>(b);
	std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %.2f %d\n",
		sum.x, sum.y, neg.x, neg.y, scaled.x, scaled.y,
		diff.x, diff.y, acc, pre, post,
		eq ? 1 : 0, cmp, called, elem1, arrow_y, avg, truth ? 1 : 0);
	return 0;
}
