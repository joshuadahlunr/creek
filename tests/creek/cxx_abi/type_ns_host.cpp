#include <cstdio>

namespace geom {
	struct Vec2 {
		double x;
		double y;

		static int total;
		static const int magic;

		double dot(const Vec2 *other) const;
		void scale(double factor);
		static Vec2 zero();
		static double sum_pair(const Vec2 *a, const Vec2 *b);
	};

	struct Outer {
		int base;
		struct Inner {
			int delta;
		};
		int combine(const Inner *inner) const;
	};
}

int main() {
	geom::Vec2 a{3.0, 4.0};
	geom::Vec2 b{1.0, 2.0};
	double d = a.dot(&b);
	a.scale(2.0);
	geom::Vec2 z = geom::Vec2::zero();
	double sp = geom::Vec2::sum_pair(&a, &b);
	geom::Vec2::total += 5;
	geom::Outer o{30};
	geom::Outer::Inner in{12};
	std::printf("%.0f %.0f,%.0f %.0f %.0f %d %d %d\n",
		d, a.x, a.y, z.x, sp, geom::Vec2::total, geom::Vec2::magic, o.combine(&in));
	return 0;
}
