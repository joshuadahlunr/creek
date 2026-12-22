// expect: proto=42,-7,99,1,15,500,-13,88,21,1,0 pdef=0,11,0,1,0 ptrs=10,15,1,20,25,1,1
// hdet: true
#include <stdio.h>

// 1. Custom payload error type (`operator error -> creek::Option(int)`, `operator or`, constructor `operator error(int)`)
struct ErrCodeBox {
	int value;
	int err_code; // 0 = ok, non-zero = error

	creek::Option(int) operator error(const Self *self) {
		if (self->err_code != 0) return .Value(self->err_code);
		return .None;
	}

	int operator or(const Self *self) {
		return self->value;
	}

	Self operator error(int code) {
		return { .value = 0, .err_code = code };
	}
};

// 2. Custom bool-probe lvalue error type (`bool operator error`, `[[creek::lvalue]] int *operator or`, `Self operator error(void)`)
struct MutSlot {
	bool present;
	int slot;

	bool operator error(const Self *self) {
		return !self->present;
	}

	[[creek::lvalue]] int *operator or(Self *self) {
		return &self->slot;
	}

	Self operator error(void) {
		return { .present = false, .slot = 0 };
	}
};

// 3. Status-only error type (no `operator or`, yields `void`)
struct StatusOnly {
	int code;

	creek::Option(int) operator error(const Self *self) {
		if (self->code != 0) return .Value(self->code);
		return .None;
	}

	Self operator error(int c) {
		return { .code = c };
	}
};

struct Item {
	int score;
	int read(const Self *self) { return self->score; }
};

struct ItemBox {
	bool ok;
	Item item;

	bool operator error(const Self *self) { return !self->ok; }
	Item operator or(const Self *self) { return self->item; }
	Self operator error(void) { return { .ok = false, .item = { .score = 0 } }; }
};

ErrCodeBox make_box(bool fail, int v, int e) {
	if (fail) return { .value = 0, .err_code = e };
	return { .value = v, .err_code = 0 };
}

static int g_custom_ed_log = 0;

ErrCodeBox propagate_custom(bool fail, int v, int e) {
	error defer (auto code) { g_custom_ed_log = code; }
	auto x = make_box(fail, v, e) or return;
	return { .value = x + 1, .err_code = 0 };
}

creek::Result(int, int) custom_into_result(bool fail) {
	auto x = make_box(fail, 14, -13) or return;
	return .Ok(x + 1);
}

ErrCodeBox result_into_custom(bool fail) {
	creek::Result(int, int) r = fail ? creek::Result(int, int)::Error(500) : creek::Result(int, int)::Ok(87);
	auto x = r or return;
	return { .value = x + 1, .err_code = 0 };
}

MutSlot bump_mut_slot(bool present) {
	MutSlot m = { .present = present, .slot = 10 };
	int cur = m or return;
	*m->operator or() = cur + 89;
	return m;
}

StatusOnly run_status(bool fail) {
	StatusOnly st = { .code = fail ? 77 : 0 };
	st or return;
	return { .code = 0 };
}

// 4. Predicate `error defer (auto rc) if (cond)` on unwrapped C functions (`int` and `int *`)
static int g_pred_log = 0;

int c_api_write(int x) {
	error defer (auto rc) if (rc < 0) { g_pred_log += -rc; }
	{
		// Inner block fallthrough must NOT fire predicate error defer.
		int tmp = x + 1;
		(void)tmp;
	}
	if (x < 0) return x;
	return x * 2;
}

int c_api_inner_fallthrough(int x) {
	{
		error defer (auto rc) if (rc < 0) { g_pred_log += 999; }
		int tmp = x + 1;
		(void)tmp;
	}
	return -5;
}

int *c_api_alloc(int ok, int *storage) {
	error defer (auto p) if (p == nullptr) { g_pred_log += 1; }
	if (!ok) return nullptr;
	return storage;
}

int main(void) {
	// Custom error protocol: `or fallback`, `or (auto e)`, bare `or return`, lvalue `operator or`, cross-propagation, `?.`, `error defer`.
	int p1 = make_box(false, 42, 0) or -1;
	int p2 = make_box(true, 0, -7) or (auto e) e;
	MutSlot ms = bump_mut_slot(true);
	int p3 = ms.slot;
	MutSlot ms_empty = bump_mut_slot(false);
	int p4 = ms_empty.present ? 0 : 1;

	auto r_ok = custom_into_result(false);
	int p5 = r_ok or -999;
	auto c_err = result_into_custom(true);
	int p6 = c_err.err_code;

	g_custom_ed_log = 0;
	auto ed_fail = propagate_custom(true, 0, -13);
	(void)ed_fail;
	int p7 = g_custom_ed_log;
	g_custom_ed_log = 0;
	auto ed_ok = propagate_custom(false, 87, 0);
	int p8 = ed_ok.value + g_custom_ed_log;

	ItemBox ib_ok = { .ok = true, .item = { .score = 21 } };
	ItemBox ib_bad = { .ok = false, .item = { .score = 99 } };
	int p9 = ib_ok?.read() or 0;
	int p10 = ib_bad?.read().is_none() ? 1 : 0;
	int p11 = run_status(false).code;

	// Predicate `error defer` on C `int` and `int *`
	g_pred_log = 0;
	int r_good = c_api_write(5);
	(void)r_good;
	int d1 = g_pred_log; // 0
	int r_bad = c_api_write(-11);
	(void)r_bad;
	int d2 = g_pred_log; // 11
	int cell = 7;
	g_pred_log = 0;
	int *p_good = c_api_alloc(1, &cell);
	(void)p_good;
	int d3 = g_pred_log; // 0
	int *p_bad = c_api_alloc(0, &cell);
	(void)p_bad;
	int d4 = g_pred_log; // 1
	g_pred_log = 0;
	int inner_rc = c_api_inner_fallthrough(1);
	(void)inner_rc;
	int d5 = g_pred_log; // 0 (inner block fell through, did not return)

	// Option & Result `.as_ptr()`, `.as_const_ptr()`, and direct `operator error` / `operator or`.
	creek::Option(int) o_val = .Value(10);
	creek::Option(int) o_none = .None;
	int o1 = *o_val.as_const_ptr();
	*o_val->as_ptr() = 15;
	int o2 = o_val.operator or();
	int o3 = (o_none->as_ptr() == nullptr && o_none.operator error()) ? 1 : 0;

	creek::Result(int, int) r_val = .Ok(20);
	creek::Result(int, int) r_err = .Error(404);
	int rr1 = *r_val.as_const_ptr();
	*r_val->as_ptr() = 25;
	int rr2 = r_val.operator or();
	int rr3 = (r_err->as_ptr() == nullptr && (r_err.operator error() or 0) == 404) ? 1 : 0;
	int rr4 = (r_val.operator error().is_none()) ? 1 : 0;

	printf("proto=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d pdef=%d,%d,%d,%d,%d ptrs=%d,%d,%d,%d,%d,%d,%d\n",
		p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
		d1, d2, d3, d4, d5,
		o1, o2, o3, rr1, rr2, rr3, rr4);
	return 0;
}
