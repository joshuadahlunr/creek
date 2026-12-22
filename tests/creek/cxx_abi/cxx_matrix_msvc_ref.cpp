// Reference C++ definitions compiled with `clang++ --target=x86_64-pc-windows-msvc -std=c++20 -O2 -c` to cross-verify every MSVC symbol emitted by `cxx_matrix_lib.ck` via `mangle.msvc.doir`.
template <typename T> T top_id(T a, T b) { return a + b; }
template int top_id<int>(int, int);

struct Top {
	int v;
	int get_v() const;
	int cmp(const Top *other) const;
};
int Top::get_v() const { return v; }
int Top::cmp(const Top *other) const { return v - other->v; }

class TopCls {
public:
	int v;
	int get_cv() const;
};
int TopCls::get_cv() const { return v * 2; }

namespace tpl2 {
	struct Box { int v; };
	template <typename T> T sum_ptr(const T *p, int n) { return p[0] + n; }
	template int sum_ptr<int>(const int *, int);
	template double sum_ptr<double>(const double *, int);
	template <typename T> T sum_ptr_rev(int n, const T *p) { return p[0] + n; }
	template int sum_ptr_rev<int>(int, const int *);
	template <typename T> T pair_ptr(const T *a, const T *b) { return *a + *b; }
	template int pair_ptr<int>(const int *, const int *);
	template <typename T> const T *ret_ptr(const T *p) { return p; }
	template const int *ret_ptr<int>(const int *);
	template <typename T> T id_box(T b) { return b; }
	template Box id_box<Box>(Box);
	template <typename T, typename U> U add_cast(T a, U b) { return static_cast<U>(a) + b; }
	template double add_cast<int, double>(int, double);
	template <int N> int shift_n(int x) { return x + N; }
	template int shift_n<-3>(int);
	template int shift_n<0>(int);
	template int shift_n<42>(int);
	template <typename T, int N> T mul_n(T x) { return x * static_cast<T>(N); }
	template double mul_n<double, 3>(double);
	struct Holder {
		int base;
		template <typename T> T add_to(T x) const { return static_cast<T>(base) + x; }
		template <typename T> T echo_box(T b) const { return b; }
	};
	template int Holder::add_to<int>(int) const;
	template double Holder::add_to<double>(double) const;
	template Box Holder::echo_box<Box>(Box) const;
}

namespace alpha {
	struct Tag { int id; };
	namespace sub {
		struct DeepTag { int id; };
	}
}

namespace beta {
	namespace gamma {
		int g_val = 77;
		struct Item { int v; };
		int combine(const alpha::Tag *a, const Item *b, const alpha::Tag *c, const Item *d) { return a->id + b->v + c->id + d->v; }
		int combine_deep(const alpha::sub::DeepTag *a, const Item *b, const alpha::sub::DeepTag *c, const Item *d) { return a->id + b->v + c->id + d->v; }
		int take_item(Item x, const Item *y) { return x.v + y->v; }
		int two_bools(bool a, bool b) { return a + b; }
		long long two_ll(long long a, long long b) { return a + b; }
	}
}

namespace extra {
	enum Mode { M_A = 1, M_B = 2, M_C = 7 };
	struct Vec2 {
		double x, y;
		Vec2 scaled(double s) const;
	};
	struct Big4 { long a, b, c, d; };
	class Box { public: int v; };
	Vec2 g_vec = { 1.5, 2.5 };
	Box g_box = { 9 };
	Mode g_mode = M_C;
	Vec2 make_vec(double x, double y) { return {x, y}; }
	Big4 make_big(long seed) { return {seed, seed + 1, seed + 2, seed + 3}; }
	long sum_big(Big4 b) { return b.a + b.b + b.c + b.d; }
	Vec2 Vec2::scaled(double s) const { return {x * s, y * s}; }
	Box make_box(int v) { return {v}; }
	int take_box_val(Box a, Box b) { return a.v + b.v; }
	Mode make_mode() { return M_C; }
	int use_enum(Mode m) { return static_cast<int>(m); }
	int use_enum2(Mode a, Mode b) { return static_cast<int>(a) + static_cast<int>(b); }
	int apply_cb(int (*cb)(int), int x) { return cb(x); }
	int apply_cb2(int (*cb1)(int), int (*cb2)(int), int x) { return cb1(x) + cb2(x); }
	int apply_void_cb(void (*cb)(void)) { cb(); return 1; }
	int two_fn_same_ns(void (*f)(Vec2 *), void (*g)(Vec2 *), Vec2 *v) { f(v); g(v); return static_cast<int>(v->x); }
	int sum_va(int n, ...) { return n; }
	struct Reg {
		int val;
		int read_v() const volatile;
		int read_vol() volatile;
	};
	int Reg::read_v() const volatile { return val; }
	int Reg::read_vol() volatile { return val + 1; }
	int take_pp(int **a, int **b) { return **a + **b; }
	int take_void_ptr(const void *a, const void *b) { return (a != nullptr) + (b != nullptr); }
}

namespace abi_ext {
	thread_local int tls_counter = 100;
	struct alignas(32) Aligned32 { long a, b, c, d; };
	struct Flags {
		unsigned int a : 5;
		unsigned int b : 11;
		unsigned int c : 16;
	};
	int bump_tls(int delta) { return tls_counter + delta; }
	long sum_aligned(const Aligned32 *p) { return p->a + p->b + p->c + p->d; }
	unsigned int pack_flags(Flags f) { return f.a + f.b * 10u + f.c * 1000u; }
}
