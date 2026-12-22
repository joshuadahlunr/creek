// expect: ok=1
// hdet: true
#include <stdio.h>

struct Box {
	int value;
	const int tag;
};

int read_box(const struct Box *b) {
	return b->value + b->tag;
}

void write_box(struct Box *b, int v) {
	b->value = v;
}

struct Box make_box(int v) {
	struct Box b = { v, 10 };
	return b;
}

int sum_const_ptr(const int *p, const int n) {
	static_assert(!compiles(n = 2));
	static_assert(!compiles(*p = 9));
	const int total = *p + n;
	static_assert(!compiles(total = 0));
	return total;
}

int test_pointers_and_arrays(void) {
	int base = 10;
	const int *const p_ro = &base;
	int *const p_mut_val = &base;
	const int *p_mut_ptr = &base;
	int *p_all_mut = &base;
	static_assert(!compiles(*p_ro = 1));
	static_assert(!compiles(p_ro = &base));
	static_assert(compiles(*p_mut_val = 11));
	static_assert(!compiles(p_mut_val = &base));
	static_assert(!compiles(*p_mut_ptr = 12));
	static_assert(compiles(p_mut_ptr = &base));
	static_assert(compiles(*p_all_mut = 13));
	static_assert(compiles(p_all_mut = &base));
	*p_mut_val = 12;
	p_mut_ptr = &base;
	*p_all_mut = 15;

	const int ro_arr[3] = { 1, 2, 3 };
	int rw_arr[3] = { 4, 5, 6 };
	static_assert(!compiles(ro_arr[0] = 9));
	static_assert(compiles(rw_arr[0] = 9));
	rw_arr[0] = 10;

	const auto auto_ro = 5;
	auto auto_rw = 5;
	static_assert(!compiles(auto_ro = 6));
	static_assert(compiles(auto_rw = 6));
	auto_rw = 8;

	return sum_const_ptr(&base, 2) + ro_arr[2] + rw_arr[0] + auto_ro + auto_rw;
}

int main(void) {
	const struct Box cb = { 5, 10 };
	struct Box mb = { 5, 10 };
	static_assert(!compiles(cb.value = 1));
	static_assert(!compiles(mb.tag = 1));
	static_assert(compiles(mb.value = 9));
	static_assert(compiles(cb.read_box()));
	static_assert(!compiles(cb->write_box(1)));
	static_assert(!compiles(mb.write_box(9)));
	static_assert(compiles(mb->write_box(9)));
	static_assert(!compiles(mb->read_box()));
	static_assert(compiles(make_box(3).read_box()));
	static_assert(!compiles(make_box(3)->write_box(3)));

	mb->write_box(20);
	int r1 = cb.read_box();
	int r2 = mb.read_box();
	int r3 = make_box(3).read_box();
	int r4 = test_pointers_and_arrays();
	int ok = (r1 == 15 && r2 == 30 && r3 == 13 && r4 == 43) ? 1 : 0;
	printf("ok=%d\n", ok);
	return ok == 1 ? 0 : 1;
}
