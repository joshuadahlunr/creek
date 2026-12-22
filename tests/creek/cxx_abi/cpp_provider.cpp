// C++ provider compiled by `g++ -std=c++20 -O2 -c` and called directly from `creek_calls_cpp.ck`.
#include <cstdarg>

namespace cpp_api {
	int global_bias = 10;

	enum OpKind {
		OP_ADD = 1,
		OP_MUL = 2
	};

	struct Point {
		int x;
		int y;
		int mag2() const;
		Point translated(int dx, int dy) const;
	};

	struct Big4 {
		long a, b, c, d;
	};

	class Accum {
	public:
		int total;
		void add(int delta);
		int value() const;
	};

	int combine(int a, int b) {
		return a + b + global_bias;
	}

	int Point::mag2() const {
		return x * x + y * y;
	}

	Point Point::translated(int dx, int dy) const {
		return Point{x + dx, y + dy};
	}

	void Accum::add(int delta) {
		total += delta;
	}

	int Accum::value() const {
		return total;
	}

	Big4 make_big(long seed) {
		return Big4{seed, seed + 1, seed + 2, seed + 3};
	}

	long sum_big(Big4 b) {
		return b.a + b.b + b.c + b.d;
	}

	int apply_op(OpKind op, int lhs, int rhs) {
		return op == OP_ADD ? (lhs + rhs) : (lhs * rhs);
	}

	int invoke_cb(int (*cb)(int), int x) {
		return cb(x);
	}

	int sum_varargs(int count, ...) {
		va_list ap;
		va_start(ap, count);
		int total = 0;
		for (int i = 0; i < count; ++i)
			total += va_arg(ap, int);
		va_end(ap);
		return total;
	}

	template <typename T>
	T cpp_triple(T x) {
		return x * static_cast<T>(3);
	}
	template int cpp_triple<int>(int x);
}
