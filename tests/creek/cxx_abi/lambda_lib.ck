export inline int test_fn(int x) {
	auto f = [x](int y) { return x + y; };
	auto g = [x](int y) { return (x += y); };
	return f(1) + g(2);
}

export inline double test_explicit(int x) {
	auto f = [x] double(int y) {
		x += y;
		return (double)x;
	};
	return f(3);
}

export namespace ns {
	inline auto make_adder = [](int a, int b) { return a + b; };
}

export int force_emit(int x) {
	return test_fn(x) + (int)test_explicit(x) + ns::make_adder(x, 1);
}
