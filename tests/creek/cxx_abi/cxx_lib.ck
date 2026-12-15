// Creek library compiled with `creek -c` and cross-linked directly against `g++` C++ caller.

namespace math {
	int counter = 41;

	int add(int a, int b) { a + b }

	namespace inner {
		int sub(int a, int b) { a - b }
	}

	struct Vec2 {
		double x;
		double y;
	}

	[[creek::method(Vec2)]]
	double norm2(const struct Vec2 *self) {
		self->x * self->x + self->y * self->y
	}

	[[creek::method(Vec2)]]
	void scale(struct Vec2 *self, double factor) {
		self->x = self->x * factor;
		self->y = self->y * factor;
	}

	double dot(const struct Vec2 *a, const struct Vec2 *b) {
		a->x * b->x + a->y * b->y
	}

	[[creek::cxx_class]]
	struct Box {
		int value;
	}

	[[creek::method(Box)]]
	int get(const struct Box *self) { self->value }

	int box_sum(const struct Box *a, const struct Box *b) {
		a->value + b->value
	}

	[[creek::export_specialization(int)]]
	[[creek::export_specialization(double)]]
	T pick(comptime type T, T a, T b) {
		if (a > b) a else b
	}

	[[creek::instantiate(5)]]
	int add_n(comptime int N, int x) { x + N }

	[[creek::unmangled]]
	int plain_c_api(int x) { x * 3 }

	[[creek::link_name("custom_creek_symbol")]]
	int renamed_api(int x) { x + 1000 }
}
