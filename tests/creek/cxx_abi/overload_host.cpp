#include <cstdio>

int compute(int x);
double compute(double x);

extern "C" int hybrid(int x);
double hybrid(double x);

namespace math {
	int mix(int x);
	int mix(int a, int b);
}

struct Counter {
	int value;
	int read();
	int read() const;
	int bump(int delta);
	int bump(int a, int b);
};

int main() {
	Counter c{10};
	const Counter cc{20};
	int r_mut = c.read();
	int r_const = cc.read();
	int b1 = c.bump(5);
	int b2 = c.bump(3, 4);
	std::printf("%d %.2f %d %.2f %d %d %d %d %d %d\n",
		compute(4), compute(2.5),
		hybrid(5), hybrid(3.25),
		math::mix(7), math::mix(4, 9),
		r_mut, r_const, b1, b2);
	return 0;
}
