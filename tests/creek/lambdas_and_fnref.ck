// hdet: true
// expect: 42 49 2.50 55 15 99
// expect: 17 25 100 10 30 35 15
// expect: 7 6.50 18 13.50 107 42 84
// expect: 20 30 14 27 11 10.50
// expect: 105 12 31 120 4 23 150 205

#include <stdio.h>

struct Multiplier {
	int factor;
	int operator()(const Self *self, int x) { return self->factor * x; }
};

int plain_inc(int x) { return x + 1; }
int (*g_triple)(int) = [](int x) { return x * 3; };

int apply_const_ref(creek::FunctionReference(int(int) const) cb, int v) { return cb(v); }
int apply_mut_ref(creek::FunctionReference(int(int)) cb, int v) { return cb(v); }
creek::FunctionReference(int(int) const) passthrough_ref(creek::FunctionReference(int(int) const) cb) { return cb; }
int c_style_invoke(int (*thunk)(const void *, int), const void *userdata, int v) {
	return thunk(userdata, v);
}

int main(void) {
	// 1. Basic leading-return forms, zero-arg shorthand, recursive self-name, pointer return.
	auto answer = [] { return 42; };
	auto sq = [](int x) { return x * x; };
	auto half = [] double(int x) { return x * 0.5; };
	auto fib = [] int self(int n) { return n <= 1 ? n : self(n - 1) + self(n - 2); };
	int step = 3;
	auto sum_steps = [step] int go(int n) { return n <= 0 ? 0 : step + go(n - 1); };
	int target = 99;
	auto id_ptr = [] int *(int *p) { return p; };
	printf("%d %d %.2f %d %d %d\n", answer(), sq(7), half(5), fib(10), sum_steps(5), *id_ptr(&target));

	// 2. Value, reference, init, const/default-mutable capture, [&], mutating rvalue temp.
	int base = 10;
	int ref_val = 20;
	auto by_val = [base](int d) { return base + d; };
	auto by_ref = [&ref_val](int d) { ref_val += d; return ref_val; };
	auto with_init = [z = base * 10]() { return z; };
	int scale = 5;
	auto acc = [n = 0, const scale](int x) { n += x * scale; return n; };
	auto ref_def_cap = [&](int k) { return base + scale + k; };
	auto post_mut = [base](int d) { base += d; return base; };
	int temp_mut = ([n = 10](int k) { n += k; return n; })(5);
	int r_acc1 = acc(2);
	int r_acc2 = acc(4);
	int r_eq = ref_def_cap(20);
	(void)post_mut(1);
	printf("%d %d %d %d %d %d %d\n", by_val(7), by_ref(5), with_init(), r_acc1, r_acc2, r_eq, temp_mut);

	// 3. Generic auto-param lambdas, init capture, constexpr lambda, defer inside lambda.
	auto add = [](auto a, auto b) { return a + b; };
	int factor = 3;
	auto scaled = [factor](auto x) { return x * factor; };
	auto add100 = [k = 100](int x) { return k + x; };
	auto ct_dbl = constexpr [](int x) { return x * 2; };
	constexpr int ct_val = ([](int x) { return x * 2; })(21);
	int defer_log = 0;
	auto with_defer = [&defer_log](int x) {
		defer { defer_log += 4; }
		return x * 2;
	};
	int wd_res = with_defer(40);
	printf("%d %.2f %d %.2f %d %d %d\n", add(3, 4), add(2.5, 4.0), scaled(6), scaled(4.5), add100(7), ct_val, wd_res + defer_log);

	// 4. Captureless C function-pointer decay (local, global, generic) + composite overload_set closures.
	int (*fp_sq)(int) = [](int x) { return x * 2; };
	int (*fp_gen)(int) = [](auto x) { return x + 10; };
	double bias = 0.5;
	auto visitor = creek::overload_set(
		[](int x) { return x + 1; },
		[bias](double d) { return d + bias; }
	);
	printf("%d %d %d %d %d %.2f\n", fp_sq(10), g_triple(10), fp_gen(4), ct_dbl(13) + 1, visitor(10), visitor(10.0));

	// 5. creek::FunctionReference (const + mutable), plain fn, fn ptr, operator() struct, C (thunk, env) unpack, passthrough.
	int offset = 100;
	auto cap_lam = [offset](int x) { return offset + x; };
	auto mut_lam = [count = 0](int x) { count += x; return count; };
	int (*rt_fnptr)(int) = plain_inc;
	Multiplier mult = { 10 };
	creek::FunctionReference(int(int) const) r_cap = cap_lam;
	creek::FunctionReference(int(int) const) r_pass = passthrough_ref(r_cap);
	creek::FunctionReference(int(int) const) r_mult = mult;
	int m1 = apply_mut_ref(mut_lam, 1);
	int m2 = apply_mut_ref(mut_lam, 2);
	int m_after = mut_lam(20);
	int unpacked = c_style_invoke(r_mult.thunk, r_mult.environment, 15);
	printf("%d %d %d %d %d %d %d %d\n",
		apply_const_ref(cap_lam, 5),
		apply_const_ref([](int x) { return x + 2; }, 10),
		apply_const_ref(plain_inc, 30),
		apply_const_ref(rt_fnptr, 119),
		m1 + m2,
		m_after,
		unpacked,
		r_pass(105));
	return 0;
}
