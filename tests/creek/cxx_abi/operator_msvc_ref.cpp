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

Vec Vec::operator+(Vec other) const { return Vec{x + other.x, y + other.y}; }
Vec Vec::operator-() const { return Vec{-x, -y}; }
int Vec::operator+=(int delta) { x += delta; y += delta; return x + y; }
int Vec::operator++() { x += 1; return x; }
int Vec::operator++(int) { int prev = x; x += 1; return prev; }
bool Vec::operator==(Vec other) const { return x == other.x && y == other.y; }
int Vec::operator<=>(Vec other) const { return (x + y) - (other.x + other.y); }
int Vec::operator()(int a, int b) const { return x * a + y * b; }
int Vec::operator[](int idx) const { return idx == 0 ? x : y; }
const Vec *Vec::operator->() const { return this; }
Vec::operator double() const { return static_cast<double>(x + y) * 0.5; }
Vec::operator bool() const { return x != 0 || y != 0; }

Vec operator+(int scale, Vec v) { return Vec{scale + v.x, scale + v.y}; }

namespace geom {
	Vec operator-(Vec a, Vec b) { return Vec{a.x - b.x, a.y - b.y}; }
}
