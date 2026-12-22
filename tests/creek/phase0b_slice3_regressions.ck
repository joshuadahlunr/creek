// expect: edef=1,0,1,42 def=60 wh=4,6 lbl=42 rng=762,255,0,3,2 ptr=60,60,60,69 rec=15,2,9,1 rvoid=10,99,1,0 rptr=77,1,5 sw=9,11 lam=77,5,109,5,30 tmpl=42
#include <stdio.h>
#include <stdint.h>

struct BoxNode {
	int val;
};

struct TreeNode {
	int val;
	TreeNode[] kids;
};

enum union Expr {
	Num(int);
	Box(Expr *inner);
};

struct Pair {
	int x;
	int y;
};

int g_edef_log = 0;

creek::Result(int, int) edef_goto_case(bool fail) {
	int step = 0;
	error defer { g_edef_log += 1; }
	if (!fail) goto finish;
	return .Error(7);
finish:
	step += 1;
	return .Ok(step);
}

int g_edef_unbraced = 0;
int g_edef_err = 0;
creek::Result(int, int) edef_unbraced_case(bool fail) {
	if (true) error defer { g_edef_unbraced += 1; }
	error defer (auto e) { g_edef_err = e; }
	if (fail) return .Error(42);
	return .Ok(1);
}

void defer_labeled_and_switch(int k, int *log) {
	lbl: defer { *log += 10; }
	constexpr if (true) {
		defer { *log += 20; }
	}
	switch (k) {
		default:
			break;
		case 1:
			defer { *log += 30; }
			break;
	}
}

int g_while_inits = 0;
int pull_while_next(int *rem) {
	g_while_inits += 1;
	int cur = *rem;
	if (cur > 0) *rem -= 1;
	return cur;
}

creek::Result(int, void) res_void_err(bool ok) {
	if (!ok) return .Error();
	return .Ok(10);
}

creek::Result(int, void) res_void_prop(bool ok) {
	int v = res_void_err(ok) or return;
	return .Ok(v);
}

creek::Result(void, void) res_void_void(bool ok) {
	if (!ok) return .Error();
	return .Ok();
}

creek::Result(void, void) res_void_void_prop(bool ok) {
	res_void_void(ok) or return;
	return .Ok();
}

int call_const_fnref(creek::FunctionReference(int() const) cb) {
	return cb();
}

int g_tmpl_val = 42;
int tmpl_read(constexpr type T) {
	T tmp = (T)g_tmpl_val;
	return (int)tmp;
}

constexpr int U64_CT = constexpr switch (0xFFFFFFFFFFFFFFFEULL) {
	case 0ULL..=0xFFFFFFFFFFFFFFFFULL => 7;
	default => 0;
};
static_assert(U64_CT == 7);

int main(void) {
	// 1. error defer: goto exit + unbraced + (auto e)
	g_edef_log = 0;
	auto r_ok = edef_goto_case(false);
	int edef1 = g_edef_log;
	auto r_err = edef_goto_case(true);
	int edef2 = g_edef_log;
	(void)r_ok;
	(void)r_err;
	g_edef_unbraced = 0;
	g_edef_err = 0;
	auto u_ok = edef_unbraced_case(false);
	int edef3 = g_edef_err + g_edef_unbraced;
	auto u_err = edef_unbraced_case(true);
	int edef4 = g_edef_err + g_edef_unbraced;
	(void)u_ok;
	(void)u_err;

	// 2. defer in labeled stmt, constexpr if, classic switch
	int def_log = 0;
	defer_labeled_and_switch(1, &def_log);

	// 3. while (const init; cond) re-initializes per iteration and preserves const
	g_while_inits = 0;
	int w_rem = 3;
	int w_sum = 0;
	while (const int n = pull_while_next(&w_rem); n > 0) {
		static_assert(!compiles(n = 1));
		w_sum += n;
	}

	// 4. Labeled block expression target typing
	creek::Option(int) lbl_opt = pick: {
		break pick .Value(42);
	};
	int lbl_v = lbl_opt or 0;

	// 5. Inclusive for..= at max bounds without overflow
	int r_u8 = 0;
	for (uint8_t i : 253..=255) r_u8 += (int)i;
	int r_u8_single = 0;
	for (uint8_t i : 255..=255) r_u8_single += (int)i;
	int r_u8_empty = 0;
	for (uint8_t i : 10..=5) r_u8_empty += 1;
	int r_imax_cnt = 0;
	for (int i : 2147483645..=2147483647) r_imax_cnt += 1;
	int r_u64_cnt = 0;
	for (uint64_t i : 18446744073709551614ULL..=18446744073709551615ULL) r_u64_cnt += 1;

	// 6. Pointer-array range-for
	int pa = 10;
	int pb = 20;
	int pc = 30;
	int *ptrs[3] = { &pa, &pb, &pc };
	int psum1 = 0;
	for (int *p : ptrs) psum1 += *p;
	int psum2 = 0;
	for (auto p : ptrs) psum2 += *p;
	int psum3 = 0;
	for (const int *p : ptrs) psum3 += *p;
	for (auto *pp : ptrs) **pp += 1;
	for (int **pp : ptrs) **pp += 2;
	int psum4 = pa + pb + pc;

	// 7. Recursive erasedPointer slice & enum union
	TreeNode leaves[2] = { { .val = 5, .kids = {} }, { .val = 10, .kids = {} } };
	TreeNode root = { .val = 1, .kids = leaves[0..<2] };
	int tree_sum = root.kids[0].val + root.kids[1].val;
	int tree_len = (int)root.kids.length();
	Expr leaf_expr = .Num(9);
	Expr box1 = .Box(&leaf_expr);
	Expr box2 = .Box(&leaf_expr);
	int expr_val = switch (box1) {
		case .Box(p) => switch (*p) {
			case .Num(n) => n;
			default => 0;
		};
		default => 0;
	};
	int expr_eq = (box1 == box2) ? 1 : 0;

	// 8. Result(T, void) and Result(void, void)
	int rv1 = res_void_prop(true) or 99;
	int rv2 = res_void_prop(false) or 99;
	int rv3 = res_void_void_prop(true).is_ok() ? 1 : 0;
	int rv4 = res_void_void_prop(false).is_ok() ? 1 : 0;

	// 9. Result(T *, E)?->member null-safe chaining
	BoxNode bn = { .val = 77 };
	creek::Result(BoxNode *, int) rp_ok = .Ok(&bn);
	creek::Result(BoxNode *, int) rp_null = .Ok(nullptr);
	creek::Result(BoxNode *, int) rp_err = .Error(5);
	creek::Result(creek::Option(int), int) ch_ok = rp_ok?->val;
	creek::Result(creek::Option(int), int) ch_null = rp_null?->val;
	creek::Result(creek::Option(int), int) ch_err = rp_err?->val;
	int rpv1 = (ch_ok or .None) or 0;
	int rpv2 = switch (ch_null) {
		case .Ok(.None) => 1;
		default => 0;
	};
	int rpv3 = switch (ch_err) {
		case .Error(e) => e;
		default => 0;
	};

	// 10. Float NaN range switch & unsigned 64-bit range switch
	double zero_d = 0.0;
	double nan_v = zero_d / zero_d;
	int nan_sw = switch (nan_v) {
		case 0.0..=1.0 => 1;
		case -100.0..=100.0 => 2;
		default => 9;
	};
	uint64_t big_u = 0xFFFFFFFFFFFFFFF0ULL;
	int u64_sw = switch (big_u) {
		case 0x8000000000000000ULL..=0xFFFFFFFFFFFFFFFFULL => 11;
		default => 0;
	};

	// 11. Lambda capture fixes
	BoxNode *bp = &bn;
	auto ptr_cap_lam = [bp]() { return bp->val; };
	int lam1 = call_const_fnref(ptr_cap_lam);
	int outer_k = 5;
	auto shadow_mut_lam = [outer_k]() {
		{
			int outer_k = 1;
			outer_k = 2;
			(void)outer_k;
		}
		return outer_k;
	};
	int lam2 = call_const_fnref(shadow_mut_lam);
	int outer_x = 10;
	auto scoped_ref_lam = [&]() {
		int a = outer_x;
		{
			int outer_x = 99;
			a += outer_x;
		}
		return a;
	};
	int lam3 = scoped_ref_lam();
	int vla_n = 4;
	auto vla_ref_lam = [&]() {
		int buf[vla_n];
		buf[0] = 5;
		return buf[0];
	};
	int lam4 = vla_ref_lam();
	Pair pt = { .x = 12, .y = 18 };
	int x = 1000;
	int y = 2000;
	(void)x;
	(void)y;
	auto destr_ref_lam = [&]() {
		auto { .x, .y } = pt;
		return x + y;
	};
	int lam5 = destr_ref_lam();

	// 12. Template isolation inside loop + defer + shadowing local
	int tmpl_res = 0;
	for (int i : 0..<1) {
		int g_tmpl_val = 999;
		(void)g_tmpl_val;
		defer { tmpl_res += 0; }
		tmpl_res = tmpl_read(int);
	}

	printf("edef=%d,%d,%d,%d def=%d wh=%d,%d lbl=%d rng=%d,%d,%d,%d,%d ptr=%d,%d,%d,%d rec=%d,%d,%d,%d rvoid=%d,%d,%d,%d rptr=%d,%d,%d sw=%d,%d lam=%d,%d,%d,%d,%d tmpl=%d\n",
		edef2, edef1, edef3 == 0 ? 1 : 0, edef4,
		def_log,
		g_while_inits, w_sum,
		lbl_v,
		r_u8, r_u8_single, r_u8_empty, r_imax_cnt, r_u64_cnt,
		psum1, psum2, psum3, psum4,
		tree_sum, tree_len, expr_val, expr_eq,
		rv1, rv2, rv3, rv4,
		rpv1, rpv2, rpv3,
		nan_sw, u64_sw,
		lam1, lam2, lam3, lam4, lam5,
		tmpl_res);
	return 0;
}
