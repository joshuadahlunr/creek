// Bidirectional C++ ABI regression fixture: Creek calls C++ definitions across namespaces, classes, UFCS methods, structs, enums, function pointers, variadics, and `[[creek::link_name]]` template specializations.
#include <stdio.h>

namespace cpp_api {
	extern int global_bias;

	enum OpKind {
		OP_ADD = 1,
		OP_MUL = 2
	};

	struct Point {
		int x;
		int y;
	};

	struct Big4 {
		long a;
		long b;
		long c;
		long d;
	};

	[[creek::cxx::class]]
	struct Accum {
		int total;
	};

	extern int combine(int a, int b);

	[[creek::cxx::method(Point)]]
	extern int mag2(const struct Point *self);

	[[creek::cxx::method(Point)]]
	extern struct Point translated(const struct Point *self, int dx, int dy);

	[[creek::cxx::method(Accum)]]
	extern void add(struct Accum *self, int delta);

	[[creek::cxx::method(Accum)]]
	extern int value(const struct Accum *self);

	extern struct Big4 make_big(long seed);
	extern long sum_big(struct Big4 b);
	extern int apply_op(enum OpKind op, int lhs, int rhs);
	extern int invoke_cb(int (*cb)(int), int x);
	extern int sum_varargs(int count, ...);

	[[creek::link_name("_ZN7cpp_api10cpp_tripleIiEET_S1_")]]
	extern int cpp_triple_int(int x);
}

static int plus_seven(int x) { return x + 7; }

int main(void) {
	cpp_api::global_bias = cpp_api::global_bias + 2;
	int c = cpp_api::combine(10, 5);

	struct cpp_api::Point p = { 3, 4 };
	int m2 = p.mag2();
	struct cpp_api::Point q = p.translated(1, 2);

	struct cpp_api::Accum acc = { 10 };
	acc->add(15);
	int av = acc.value();

	long sb = cpp_api::sum_big(cpp_api::make_big(5));
	int eo = cpp_api::apply_op(cpp_api::OP_ADD, 6, 7) + cpp_api::apply_op(cpp_api::OP_MUL, 3, 4);
	int cb = cpp_api::invoke_cb(plus_seven, 11);
	int va = cpp_api::sum_varargs(3, 10, 20, 30);
	int tp = cpp_api::cpp_triple_int(14);

	printf("%d %d %d %d,%d %d %ld %d %d %d %d\n",
		cpp_api::global_bias, c, m2, q.x, q.y, av, sb, eo, cb, va, tp);
	return 0;
}
