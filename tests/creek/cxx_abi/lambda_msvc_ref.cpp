inline int test_fn(int x) {
	auto f = [x](int y) { return x + y; };
	auto g = [x](int y) mutable { return (x += y); };
	return f(1) + g(2);
}

inline double test_explicit(int x) {
	auto f = [x](int y) mutable -> double {
		x += y;
		return static_cast<double>(x);
	};
	return f(3);
}

namespace ns {
	inline auto make_adder = [](int a, int b) { return a + b; };
}

int force_emit(int x) {
	return test_fn(x) + static_cast<int>(test_explicit(x)) + ns::make_adder(x, 1);
}
