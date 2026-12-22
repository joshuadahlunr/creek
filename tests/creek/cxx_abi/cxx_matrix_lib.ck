// Extended C++ ABI regression library covering Itanium Linux and MSVC x64 mangling, composite-T templates, deep/cross namespaces, enums, function pointers, variadics, `const volatile` methods, `thread_local`, `alignas(32)`, bitfields, and by-value/sret structs.
#include <stdarg.h>

[[creek::export_specialization(int)]]
export T top_id(constexpr type T, T a, T b) { return a + b; }

export struct Top {
	int v;
};

[[creek::cxx::method(Top)]]
export int get_v(const struct Top *self) { return self->v; }

[[creek::cxx::method(Top)]]
export int cmp(const struct Top *self, const struct Top *other) { return self->v - other->v; }

[[creek::cxx::class]]
export struct TopCls {
	int v;
};

[[creek::cxx::method(TopCls)]]
export int get_cv(const struct TopCls *self) { return self->v * 2; }

export namespace tpl2 {
	struct Box {
		int v;
	};

	[[creek::export_specialization(int)]]
	[[creek::export_specialization(double)]]
	T sum_ptr(constexpr type T, const T *p, int n) {
		T total = (T)0;
		for (int i = 0; i < n; i = i + 1) total = total + p[i];
		return total;
	}

	[[creek::export_specialization(int)]]
	T sum_ptr_rev(constexpr type T, int n, const T *p) {
		T total = (T)0;
		for (int i = 0; i < n; i = i + 1) total = total + p[i];
		return total;
	}

	[[creek::export_specialization(int)]]
	T pair_ptr(constexpr type T, const T *a, const T *b) { return *a + *b; }

	[[creek::export_specialization(int)]]
	const T *ret_ptr(constexpr type T, const T *p) { return p; }

	[[creek::export_specialization(struct tpl2::Box)]]
	T id_box(constexpr type T, T b) { return b; }

	[[creek::export_specialization(int, double)]]
	U add_cast(constexpr type T, constexpr type U, T a, U b) { return (U)a + b; }

	[[creek::instantiate(-3)]]
	[[creek::instantiate(0)]]
	[[creek::instantiate(42)]]
	int shift_n(constexpr int N, int x) { return x + N; }

	[[creek::export_specialization(double, 3)]]
	T mul_n(constexpr type T, constexpr int N, T x) { return x * (T)N; }

	struct Holder {
		int base;
	};

	[[creek::cxx::method(Holder)]]
	[[creek::export_specialization(int)]]
	[[creek::export_specialization(double)]]
	T add_to(constexpr type T, const struct Holder *self, T x) { return (T)self->base + x; }

	[[creek::cxx::method(Holder)]]
	[[creek::export_specialization(struct tpl2::Box)]]
	T echo_box(constexpr type T, const struct Holder *self, T b) { (void)self; return b; }
}

namespace alpha {
	struct Tag {
		int id;
	};

	namespace sub {
		struct DeepTag {
			int id;
		};
	}
}

export namespace beta {
	namespace gamma {
		int g_val = 77;

		struct Item {
			int v;
		};

		int combine(const struct alpha::Tag *a, const struct Item *b, const struct alpha::Tag *c, const struct Item *d) {
			return a->id + b->v + c->id + d->v;
		}

		int combine_deep(const struct alpha::sub::DeepTag *a, const struct Item *b, const struct alpha::sub::DeepTag *c, const struct Item *d) {
			return a->id + b->v + c->id + d->v;
		}

		int take_item(struct Item x, const struct Item *y) {
			return x.v + y->v;
		}

		int prims(bool b, signed char sc, unsigned char uc, long double ld, __int128 i128, int **pp) {
			return (b ? 1 : 0) + (int)sc + (int)uc + (int)ld + (int)i128 + **pp;
		}

		int two_bools(bool a, bool b) { return (a ? 10 : 0) + (b ? 1 : 0); }
		long long two_ll(long long a, long long b) { return a + b; }
	}
}

export namespace extra {
	enum Mode {
		M_A = 1,
		M_B = 2,
		M_C = 7
	};

	struct Vec2 {
		double x;
		double y;
	};

	struct Big4 {
		long a;
		long b;
		long c;
		long d;
	};

	[[creek::cxx::class]]
	struct Box {
		int v;
	};

	struct Vec2 g_vec = { 1.5, 2.5 };
	struct Box g_box = { 9 };
	enum Mode g_mode = M_C;

	struct Vec2 make_vec(double x, double y) {
		struct Vec2 r = { x, y };
		return r;
	}

	struct Big4 make_big(long seed) {
		struct Big4 r = { seed, seed + 1, seed + 2, seed + 3 };
		return r;
	}

	long sum_big(struct Big4 b) { return b.a + b.b + b.c + b.d; }

	[[creek::cxx::method(Vec2)]]
	struct Vec2 scaled(const struct Vec2 *self, double s) {
		struct Vec2 r = { self->x * s, self->y * s };
		return r;
	}

	struct Box make_box(int v) {
		struct Box b = { v };
		return b;
	}

	int take_box_val(struct Box a, struct Box b) { return a.v + b.v; }

	enum Mode make_mode(void) { return M_C; }
	int use_enum(enum Mode m) { return (int)m * 10; }
	int use_enum2(enum Mode a, enum Mode b) { return (int)a + (int)b; }

	int apply_cb(int (*cb)(int), int x) { return cb(x); }
	int apply_cb2(int (*cb1)(int), int (*cb2)(int), int x) { return cb1(x) + cb2(x); }
	int apply_void_cb(void (*cb)(void)) { cb(); return 1; }
	int two_fn_same_ns(void (*f)(struct Vec2 *), void (*g)(struct Vec2 *), struct Vec2 *v) { f(v); g(v); return (int)v->x; }

	int sum_va(int n, ...) {
		va_list ap;
		va_start(ap, n);
		int acc = 0;
		for (int i = 0; i < n; i = i + 1) acc = acc + va_arg(ap, int);
		va_end(ap);
		return acc;
	}

	struct Reg {
		int val;
	};

	[[creek::cxx::method(Reg)]]
	int read_v(const volatile struct Reg *self) { return self->val; }

	[[creek::cxx::method(Reg)]]
	int read_vol(volatile struct Reg *self) { return self->val + 1; }

	int take_pp(int **a, int **b) { return **a + **b; }
	int take_void_ptr(const void *a, const void *b) { return (a != (const void *)0) + (b != (const void *)0); }
}

export namespace abi_ext {
	thread_local int tls_counter = 100;

	struct Aligned32 {
		alignas(32) long a;
		long b;
		long c;
		long d;
	};

	struct Flags {
		unsigned int a : 5;
		unsigned int b : 11;
		unsigned int c : 16;
	};

	int bump_tls(int delta) {
		tls_counter = tls_counter + delta;
		return tls_counter;
	}

	long sum_aligned(const struct Aligned32 *p) { return p->a + p->b + p->c + p->d; }
	unsigned int pack_flags(struct Flags f) { return f.a + f.b * 10u + f.c * 1000u; }
}
