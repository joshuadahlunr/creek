// expect: ok=1
// hdet: true
#include <stdio.h>
#include <string.h>

int add2(int a, int b) { return a + b; }
int abs_v(int x) { return x < 0 ? -x : x; }
void bump(int *p) { *p += 1; }
constexpr int sq(int x) { return x * x; }
static_assert(sq(7) == 49);

constexpr type Box(constexpr type T) {
	return struct { T value; };
}
constexpr type PtrOf(constexpr type T) {
	return type(T *);
}

int to_int(auto x) { return (int) x; }
int read_plus(const auto *p, int k) { return (int)(*p) + k; }
void inc_any(auto *p) { *p += 1; }

int double_it(int x) { return x * 2; }
double pick_num(int c, int a, double b) {
	if (c) return a;
	return b;
}
int explicit_sum(int a, int b) {
	int s = a + b;
	return s;
}
void noop_add(int *p) { *p += 3; }

T add_same(constexpr type T, T a, T b) { return a + b; }
int apply_int_fn(auto fn, int x) { return fn(x); }
int choose_int(constexpr int flag) {
	constexpr if (flag) return 10;
	else return 35;
}

int str_score(constexpr char[] name) {
	constexpr if (name == "alpha") {
		static_assert(creek::length(name) == 5);
		static_assert(name[0] == 'a' && name[4] == 'a');
		return 100 + (int) strlen(name);
	} else constexpr if (creek::length(name) == 2 && name[0] == 'x') {
		return (int) name[1];
	} else {
		return (int) creek::length(name);
	}
}

struct Pair {
	int x;
	double y;
};

int get_int_field(const struct Pair *p, constexpr const char[] field) {
	constexpr if (field == "x") {
		return p->x;
	} else {
		return (int) creek::length(field);
	}
}

double get_dbl_field(const struct Pair *p, constexpr const char[] field) {
	constexpr if (field == "y") {
		return p->y;
	} else {
		return (double) p->x;
	}
}

int main(void) {
	Box(int) bi = { 41 };
	PtrOf(int) bp = &bi.value;
	bump(bp);

	double d = 3.9;
	int i1 = to_int(d);
	int i2 = read_plus(&d, 4);
	int m = 10;
	inc_any(&m);

	auto a1 = double_it(6);
	auto a2 = pick_num(0, 1, 2.5);
	auto a3 = explicit_sum(7, 8);
	noop_add(&m);

	auto g_int = add_same(3, 4);
	auto g_dbl = add_same(double, 3, 4.5);
	auto applied = apply_int_fn(double_it, 9);
	auto cv1 = choose_int(1);
	auto cv2 = choose_int(0);

	int s1 = str_score("alpha");
	int s2 = str_score("xy");
	int s3 = str_score("zzz");

	struct Pair pair = { 17, 6.25 };
	struct Pair *pair_ptr = &pair;
	auto px = pair.get_int_field("x");
	auto px_arrow = pair_ptr->get_int_field("x");
	auto py = pair.get_dbl_field("y");
	auto pz = pair.get_int_field("other");

	int fixed_arr[4] = { 1, 2, 3, 4 };
	static_assert(creek::length(fixed_arr) == 4);
	static_assert(creek::length("hello") == 5);

	int ok = (add2(2, 3) == 5
		&& abs_v(-9) == 9
		&& bi.value == 42
		&& i1 == 3 && i2 == 7 && m == 14
		&& a1 == 12 && a2 == 2.5 && a3 == 15
		&& sizeof(g_int) == 4 && g_int == 7
		&& sizeof(g_dbl) == 8 && g_dbl == 7.5
		&& applied == 18
		&& cv1 == 10 && cv2 == 35
		&& s1 == 105 && s2 == (int) 'y' && s3 == 3
		&& sizeof(px) == 4 && px == 17 && px_arrow == 17
		&& sizeof(py) == 8 && py == 6.25
		&& pz == 5) ? 1 : 0;
	printf("ok=%d\n", ok);
	return ok == 1 ? 0 : 1;
}
