import "common.ck";

int secret(int x) { return x * 9; }

export int add_base(int a, int b) {
	common::bump_shared();
	return a + b + common::BASE;
}

export T max_val(constexpr type T, T a, T b) {
	return a > b ? a : b;
}

export constexpr type Box(constexpr type T) {
	return struct {
		T value;
		T get(const Self *self) { return self->value; }
	};
}

export int pick(int x) { return x + 1; }
export double pick(double x) { return x + 0.5; }

export namespace nested {
	int mul(int a, int b) { return a * b; }
	static int hidden_in_ns(void) { return 7; }
}
