export namespace geom {
	struct Vec2 {
		double x;
		double y;

		extern int total;
		extern const int magic;

		double dot(const Self *self, const Self *other);
		void scale(Self *self, double factor) {
			self->x *= factor;
			self->y *= factor;
		}
		Self zero() { return (Self){ 0.0, 0.0 }; }
		[[creek::cxx::static_method]] double sum_pair(const Self *a, const Self *b) {
			return a->x + a->y + b->x + b->y;
		}
	};

	struct Outer {
		int base;
		struct Inner {
			int delta;
		};
		int combine(const Self *self, const Inner *inner) {
			return self->base + inner->delta;
		}
	};
}

export int geom::Vec2::total = 15;
export const int geom::Vec2::magic = 99;

export double geom::Vec2::dot(const geom::Vec2 *self, const geom::Vec2 *other) {
	return self->x * other->x + self->y * other->y;
}
