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

	int Vec2::total = 15;
	const int Vec2::magic = 99;
	double Vec2::dot(const Vec2 *other) const { return x * other->x + y * other->y; }
	void Vec2::scale(double factor) { x *= factor; y *= factor; }
	Vec2 Vec2::zero() { return Vec2{0.0, 0.0}; }
	double Vec2::sum_pair(const Vec2 *a, const Vec2 *b) { return a->x + a->y + b->x + b->y; }

	struct Outer {
		int base;
		struct Inner {
			int delta;
		};
		int combine(const Inner *inner) const;
	};

	int Outer::combine(const Inner *inner) const { return base + inner->delta; }
}
