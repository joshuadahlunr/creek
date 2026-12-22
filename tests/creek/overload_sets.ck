// hdet: true
// expect: 11 4.50 18 11
// expect: 100 101 102 103 104 105
// expect: 20 35 12 22 24 70 71
// expect: 41 6.25 14 41 6.25 14 14 55
// expect: 42 5.25

#include <stdio.h>

// 1. Global implicit overloading + early call before second overload is declared.
int bump(int x) { return x + 1; }
int call_early_bump(int v) { return bump(v); }
double bump(double x) { return x + 0.5; }
int bump(int a, int b) { return a + b + 3; }

// 2. Overload ranking: exact > qual widening > numeric conv > generic > variadic.
int rank_ptr(int *p) { (void)p; return 100; }
int rank_ptr(const int *p) { (void)p; return 101; }
int rank_ptr(const void *p) { (void)p; return 102; }
int rank_num(int x) { (void)x; return 103; }
int rank_num(double x) { (void)x; return 104; }
int rank_num(auto x) { (void)x; return 105; }

// 3. Namespace and struct type-namespace overloading (const vs mutating receiver + out-of-line).
namespace math {
	int scale(int x) { return x * 2; }
	int scale(int x, int factor) { return x * factor; }
}

struct Box {
	int value;

	int get(Self *self) { return self->value + 10; }
	int get(const Self *self) { return self->value + 20; }
	int add(const Self *self, int a) { return self->value + a; }
	int add(const Self *self, int a, int b);
	int add_via_self(const Self *self, int x) { return self->add(x, x); }
};

int Box::add(const Box *self, int a, int b) {
	return self->value + a + b + 1;
}

// 4. Explicit overload sets: overload_set(...) (including 0-arg), flattening, inline calls.
int op_int(int x) { return x + 40; }
double op_dbl(double x) { return x + 2.25; }
int op_pair(int a, int b) { return a + b + 4; }
auto manual_set = creek::overload_set(op_int, op_dbl);
auto flattened_set = creek::overload_set(manual_set, op_pair);

// 5. Generic per-specialization dispatch through DOIR TF-Overload.
T call_generic_bump(constexpr type T, T x) { return bump(x); }

int main(void) {
	// Global overloads + retroactive promotion with early call.
	printf("%d %.2f %d %d\n", bump(10), bump(4.0), bump(7, 8), call_early_bump(10));

	// Ranking checks.
	int m = 5;
	const int c = 6;
	double d = 1.0;
	int r0 = rank_ptr(&m);
	int r1 = rank_ptr(&c);
	int r2 = rank_ptr(&d);
	int r3 = rank_num(7);
	int r4 = rank_num(7.0);
	int r5 = rank_num(&m);
	printf("%d %d %d %d %d %d\n", r0, r1, r2, r3, r4, r5);

	// Namespace & type-namespace overloads (`->` selects mutating `Self *`, `.` selects `const Self *`).
	Box mb = { 2 };
	const Box cb = { 4 };
	printf("%d %d %d %d %d %d %d\n",
		math::scale(10), math::scale(5, 7),
		mb->get(), mb.get(), cb.get(),
		mb.add(68), cb.add_via_self(33));

	// Explicit overload sets (0-arg, flattening, and inline immediate call).
	auto empty_set = creek::overload_set();
	auto built_set = creek::overload_set(empty_set, op_int, op_dbl, op_pair);
	printf("%d %.2f %d %d %.2f %d %d %d\n",
		manual_set(1), manual_set(4.0), flattened_set(3, 7),
		built_set(1), built_set(4.0), built_set(3, 7),
		creek::overload_set(op_int, op_pair)(3, 7),
		creek::overload_set(op_int, op_dbl)(15));

	// Generic dispatch with deduced leading `constexpr type T`.
	int g_i = call_generic_bump(41);
	double g_d = call_generic_bump(4.75);
	printf("%d %.2f\n", g_i, g_d);
	return 0;
}
