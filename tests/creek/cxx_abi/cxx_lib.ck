// Creek library compiled with `creek -c` and cross-linked directly against `g++` C++ caller.

export namespace math {
	int counter = 41;

	int add(int a, int b) { return a + b; }

	namespace inner {
		int sub(int a, int b) { return a - b; }
	}

	struct Vec2 {
		double x;
		double y;
	};

	[[creek::cxx::method(Vec2)]]
	double norm2(const struct Vec2 *self) {
		return self->x * self->x + self->y * self->y;
	}

	[[creek::cxx::method(Vec2)]]
	void scale(struct Vec2 *self, double factor) {
		self->x = self->x * factor;
		self->y = self->y * factor;
	}

	double dot(const struct Vec2 *a, const struct Vec2 *b) {
		return a->x * b->x + a->y * b->y;
	}

	[[creek::cxx::class]]
	struct Box {
		int value;
	};

	[[creek::cxx::method(Box)]]
	int get(const struct Box *self) { return self->value; }

	int box_sum(const struct Box *a, const struct Box *b) {
		return a->value + b->value;
	}

	[[creek::export_specialization(int)]]
	[[creek::export_specialization(double)]]
	T pick(constexpr type T, T a, T b) {
		return a > b ? a : b;
	}

	[[creek::instantiate(5)]]
	int add_n(constexpr int N, int x) { return x + N; }

	[[creek::unmangled]]
	int plain_c_api(int x) { return x * 3; }

	[[creek::link_name("custom_creek_symbol")]]
	int renamed_api(int x) { return x + 1000; }
}
