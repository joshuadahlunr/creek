#include <stdio.h>

namespace cxx = creek::cxx;

int g_destroyed = 0;

struct Res {
	int id;

	[[cxx::constructor]]
	void init(Self *self, int v) {
		self->id = v;
	}

	[[cxx::destructor]]
	void destroy(Self *self) {
		g_destroyed = g_destroyed + self->id;
		self->id = 0;
	}
};

Res make_res(int id) {
	Res out;
	out->init(id);
	return out;
}

int take_moved(Res * [[cxx::rvalue_reference]] r) {
	int v = r->id;
	r->destroy();
	return v;
}

int test_defer_ok(void) {
	Res r = make_res(10);
	defer r->destroy();
	return r.id;
}

int test_all_paths_ok(int flag) {
	Res r;
	r->init(20);
	if (flag) {
		r->destroy();
		return 1;
	}
	r->destroy();
	return 2;
}

int test_if_else_ok(int flag) {
	Res r;
	r->init(30);
	if (flag) {
		r->destroy();
	} else {
		r->destroy();
	}
	return 3;
}

int test_move_ok(void) {
	Res r = make_res(40);
	return take_moved(creek::move(&r));
}

int test_maybe_unused_ok(void) {
	[[maybe_unused]] Res r;
	r->init(50);
	return 5;
}

int main(void) {
	int sum = test_defer_ok() + test_all_paths_ok(1) + test_all_paths_ok(0)
		+ test_if_else_ok(1) + test_move_ok() + test_maybe_unused_ok();
	printf("sum=%d destroyed=%d\n", sum, g_destroyed);
	return 0;
}
