// C++20 host compiled by `g++ -std=c++20 -O2` and linked against `cxx_matrix_lib.ck`.
#include <cstdio>

template <typename T> T top_id(T a, T b);

struct Top {
	int v;
	int get_v() const;
	int cmp(const Top *other) const;
};

class TopCls {
public:
	int v;
	int get_cv() const;
};

namespace tpl2 {
	struct Box { int v; };
	template <typename T> T sum_ptr(const T *p, int n);
	template <typename T> T sum_ptr_rev(int n, const T *p);
	template <typename T> T pair_ptr(const T *a, const T *b);
	template <typename T> const T *ret_ptr(const T *p);
	template <typename T> T id_box(T b);
	template <typename T, typename U> U add_cast(T a, U b);
	template <int N> int shift_n(int x);
	template <typename T, int N> T mul_n(T x);
	struct Holder {
		int base;
		template <typename T> T add_to(T x) const;
		template <typename T> T echo_box(T b) const;
	};
}

namespace alpha {
	struct Tag { int id; };
	namespace sub {
		struct DeepTag { int id; };
	}
}

namespace beta {
	namespace gamma {
		extern int g_val;
		struct Item { int v; };
		int combine(const alpha::Tag *a, const Item *b, const alpha::Tag *c, const Item *d);
		int combine_deep(const alpha::sub::DeepTag *a, const Item *b, const alpha::sub::DeepTag *c, const Item *d);
		int take_item(Item x, const Item *y);
		int prims(bool b, signed char sc, unsigned char uc, long double ld, __int128 i128, int **pp);
		int two_bools(bool a, bool b);
		long long two_ll(long long a, long long b);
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
	extern Vec2 g_vec;
	extern Box g_box;
	extern Mode g_mode;
	Vec2 make_vec(double x, double y);
	Big4 make_big(long seed);
	long sum_big(Big4 b);
	Box make_box(int v);
	int take_box_val(Box a, Box b);
	Mode make_mode();
	int use_enum(Mode m);
	int use_enum2(Mode a, Mode b);
	int apply_cb(int (*cb)(int), int x);
	int apply_cb2(int (*cb1)(int), int (*cb2)(int), int x);
	int apply_void_cb(void (*cb)(void));
	int two_fn_same_ns(void (*f)(Vec2 *), void (*g)(Vec2 *), Vec2 *v);
	int sum_va(int n, ...);
	struct Reg {
		int val;
		int read_v() const volatile;
		int read_vol() volatile;
	};
	int take_pp(int **a, int **b);
	int take_void_ptr(const void *a, const void *b);
}

namespace abi_ext {
	extern thread_local int tls_counter;
	struct alignas(32) Aligned32 { long a, b, c, d; };
	struct Flags {
		unsigned int a : 5;
		unsigned int b : 11;
		unsigned int c : 16;
	};
	int bump_tls(int delta);
	long sum_aligned(const Aligned32 *p);
	unsigned int pack_flags(Flags f);
}

static int g_void_hits = 0;
static int add10(int x) { return x + 10; }
static int mul2(int x) { return x * 2; }
static void bump_void(void) { g_void_hits += 5; }
static void inc_x(extra::Vec2 *v) { v->x += 3.0; }
static void dbl_x(extra::Vec2 *v) { v->x *= 2.0; }

int main() {
	int r_top = top_id<int>(11, 31);
	Top t1{55}, t2{13};
	TopCls tc{21};

	int arr[4] = {1, 2, 3, 4};
	double darr[3] = {1.5, 2.5, 3.5};
	int sp_i = tpl2::sum_ptr<int>(arr, 4);
	double sp_d = tpl2::sum_ptr<double>(darr, 3);
	int spr_i = tpl2::sum_ptr_rev<int>(4, arr);
	int pp_i = tpl2::pair_ptr<int>(&arr[1], &arr[3]);
	const int *rp = tpl2::ret_ptr<int>(&arr[2]);
	tpl2::Box bx = tpl2::id_box<tpl2::Box>(tpl2::Box{88});
	double ac = tpl2::add_cast<int, double>(2, 3.5);
	int sn = tpl2::shift_n<-3>(10) + tpl2::shift_n<0>(5) + tpl2::shift_n<42>(1);
	double mn = tpl2::mul_n<double, 3>(2.5);
	tpl2::Holder h{10};
	int h_i = h.add_to<int>(5);
	double h_d = h.add_to<double>(2.5);
	tpl2::Box h_b = h.echo_box<tpl2::Box>(tpl2::Box{99});

	alpha::Tag at1{1}, at2{2};
	alpha::sub::DeepTag dt1{3}, dt2{4};
	beta::gamma::Item it1{10}, it2{20};
	int cb1 = beta::gamma::combine(&at1, &it1, &at2, &it2);
	int cb2 = beta::gamma::combine_deep(&dt1, &it1, &dt2, &it2);
	int ti = beta::gamma::take_item(it1, &it2);
	int leaf = 7;
	int *lp = &leaf;
	int pr = beta::gamma::prims(true, -2, 5, 3.0L, (__int128)8, &lp);
	int tb = beta::gamma::two_bools(true, true);
	long long tl = beta::gamma::two_ll(10000000000LL, 23LL);

	extra::Vec2 v = extra::make_vec(2.0, 3.0).scaled(4.0);
	long sb = extra::sum_big(extra::make_big(10));
	int bv = extra::take_box_val(extra::make_box(12), extra::g_box);
	int em = extra::use_enum(extra::make_mode()) + extra::use_enum2(extra::M_A, extra::g_mode);
	int fp1 = extra::apply_cb(add10, 5) + extra::apply_cb2(add10, mul2, 4) + extra::apply_void_cb(bump_void) + g_void_hits;
	extra::Vec2 mv{4.0, 0.0};
	int fp2 = extra::two_fn_same_ns(inc_x, dbl_x, &mv);
	int va = extra::sum_va(4, 10, 20, 30, 40);
	extra::Reg reg{90};
	int rv = reg.read_v() + reg.read_vol();
	int v1 = 3, v2 = 4;
	int *p1 = &v1, *p2 = &v2;
	int dp = extra::take_pp(&p1, &p2) + extra::take_void_ptr(&v1, &v2);

	abi_ext::tls_counter += 7;
	int tls_r = abi_ext::bump_tls(13);
	alignas(32) abi_ext::Aligned32 al{1, 2, 3, 4};
	long sa = abi_ext::sum_aligned(&al);
	abi_ext::Flags fl{5, 12, 3};
	unsigned int pf = abi_ext::pack_flags(fl);

	std::printf("%d %d %d %d | %d %.1f %d %d %d %d %.1f %d %.1f %d %.1f %d | %d %d %d %d %d %d %lld | %.0f %.0f %ld %d %d %d %d %d %d %d | %d %ld %u\n",
		r_top, t1.get_v(), t1.cmp(&t2), tc.get_cv(),
		sp_i, sp_d, spr_i, pp_i, *rp, bx.v, ac, sn, mn, h_i, h_d, h_b.v,
		beta::gamma::g_val, cb1, cb2, ti, pr, tb, tl,
		v.x, v.y, sb, bv, em, fp1, fp2, va, rv, dp,
		tls_r, sa, pf);
	return 0;
}
