// expect: optc=5,4,1,0,1,1,12,0,1,1 resc=25,-9,100,-50,1,1 ptrc=42,0,1,1,9,0,1,1,1 orj=30,-1,99,77,1,-7,1,11,7,-11,44,321,35,-1,15,10,20,1,200,99 orfb=8080,42,1,1,1,15,10,25,1,1,1,1 ct=1
// hdet: true
#include <stdio.h>
#include <string.h>

struct SmallErr {
	int code;
};

struct BigErr {
	int detail;
};

struct Point {
	int x;
	int y;
};

struct Status {
	bool ok;
	int code;
};

struct Counter {
	int count;
	void bump(Self *self, int delta) {
		self->count += delta;
	}
	int read(const Self *self) { return self->count; }
};

struct Profile {
	const char[] name;
};

struct User {
	Profile profile;
	creek::Option(Profile) opt_profile(const Self *self) { return .Value(self->profile); }
};

struct Node {
	Node *parent;
	int id;
	int get_id(const Self *self) { return self->id; }
};

struct Server {
	const char *host;
};

struct Config {
	Server *server;
};

int ptr_tag(const Node *node) { return node->id + 100; }

int g_eval_count = 0;
int g_side_effects = 0;
int g_defer_log = 0;

int record_side_effect(void) {
	g_side_effects += 1;
	return 5;
}

creek::Option(int) parse_pos(int x) {
	g_eval_count += 1;
	if (x > 0) return .Value(x);
	return .None;
}

creek::Option(int *) find_elem(int *arr, int len, int target) {
	for (int i = 0; i < len; i++) {
		if (arr[i] == target) return .Value(&arr[i]);
	}
	return .None;
}

creek::Option(User) get_user(int id) {
	if (id == 1) return .Value((User){ .profile = (Profile){ .name = "alice" } });
	if (id == 2) return .Value((User){ .profile = (Profile){ .name = "bob!" } });
	return .None;
}

creek::Result(int, int) div_exact(int a, int b) {
	if (b == 0) return .Error(-9);
	return .Ok(a / b);
}

creek::Result(int, long) step_long_err(int x) {
	if (x < 0) return .Error(-99L);
	return .Ok(x + 5);
}

creek::Result(int, SmallErr) small_fail(int x) {
	if (x < 0) return .Error((SmallErr){ .code = x });
	return .Ok(x * 2);
}

creek::Result(int, BigErr) step_big_err(int x) {
	if (x < 0) return .Error((BigErr){ .detail = x * 10 });
	return .Ok(x + 80);
}

creek::Option(int) opt_from_int(int x) { return x > 0 ? creek::Option(int)::Value(x) : creek::Option(int)::None; }
creek::Result(int, int) res_from_int(int x) { return x > 0 ? creek::Result(int, int)::Ok(x) : creek::Result(int, int)::Error(-3); }

creek::Option(void) opt_guard(int ok) { return ok ? creek::Option(void)::Value() : creek::Option(void)::None; }
creek::Result(void, int) res_guard(int ok) { return ok ? creek::Result(void, int)::Ok() : creek::Result(void, int)::Error(-7); }

// --- `or return` propagation, `or (auto e)`, & explicit values ---
creek::Option(int) sum_two_opts(int a, int b) {
	int x = parse_pos(a) or return;
	int y = parse_pos(b) or return;
	return .Value(x + y);
}

creek::Option(int) deref_found(int *arr, int len, int target) {
	int *p = find_elem(arr, len, target) or return;
	return .Value(*p);
}

creek::Option(int) unwrap_nested(creek::Option(creek::Option(int)) o) {
	auto inner = o or return;
	int v = inner or return;
	return .Value(v);
}

creek::Result(int, long) div_widen_err(int a, int b) {
	int q = div_exact(a, b) or return;
	return .Ok(q + 5);
}

creek::Result(int, BigErr) big_convert(int x) {
	int v = small_fail(x) or (auto e) return .Error((BigErr){ .detail = e.code * 10 });
	return .Ok(v + 80);
}

creek::Result(int, int) chain_res_void(int ok) {
	res_guard(ok) or return;
	return .Ok(1);
}

void void_ptr_guard(const int *p, int *out) {
	const int *q = p or return;
	*out = *q;
}

int explicit_return_val(int a) {
	int x = parse_pos(a) or return -1;
	return x + 1;
}

Status target_braced_return(int a) {
	int x = parse_pos(a) or return { .ok = false, .code = 7 };
	return { .ok = true, .code = x };
}

int add2(int a, int b) { return a + b; }

int arg_list_or_return(int a, int b) {
	int x = parse_pos(a) or return -11;
	int y = parse_pos(b) or return -22;
	return add2(x, y);
}

int diverging_block_or(int a) {
	int x = parse_pos(a) or {
		g_side_effects += 10;
		return 44;
	};
	return x;
}

creek::Option(int) defer_on_or_return(int fail) {
	defer g_defer_log = g_defer_log * 10 + 1;
	defer g_defer_log = g_defer_log * 10 + 2;
	defer g_defer_log = g_defer_log * 10 + 3;
	if (fail) {
		int v = parse_pos(-1) or return;
		return .Value(v);
	}
	return .Value(10);
}

creek::Option(int) explicit_add_opts(int a, int b) {
	int x = parse_pos(a) or return;
	int y = parse_pos(b) or return;
	return .Value(x + y);
}

int explicit_ret_check(int a) {
	int x = parse_pos(a) or return -1;
	return x + 5;
}

creek::Option(int) disamb_or(creek::Option(int) flag_opt, int pick, creek::Option(int) a, creek::Option(int) b) {
	int f = flag_opt or return;
	int r1 = f ? 10 : 20;
	int r2 = 0;
	if (pick) {
		r2 = a or return;
	} else {
		r2 = b or return;
	}
	opt_guard(1) or return;
	return .Value(r1 + r2);
}

int goto_cleanup_or(const int *p) {
	int result = 0;
	const int *q = p or goto cleanup;
	result = *q;
	return result;
cleanup:
	return 99;
}

// Multi-line `?.` + `or return` pipeline
creek::Option(int) multiline_chain(int user_id) {
	size_t len = get_user(user_id)
		?.opt_profile()
		?.name
		?.length()
		or return;
	return .Value((int)len);
}

// `constexpr` (`H-Det` jit == mizu) checks for `?.`, `?->`, `or return`, `or 8080`, `or break`
constexpr creek::Option(int) ct_chain_and_or(int a, int b) {
	creek::Option(int) oa = a > 0 ? creek::Option(int)::Value(a) : creek::Option(int)::None;
	creek::Option(int) ob = b > 0 ? creek::Option(int)::Value(b) : creek::Option(int)::None;
	int x = oa or return;
	int y = ob or 100;
	int total = 0;
	for (int i : 0..<5) {
		creek::Option(int) step = i < 3 ? creek::Option(int)::Value(i) : creek::Option(int)::None;
		int v = step or break;
		total += v;
	}
	return .Value(x + y + total);
}

static_assert((ct_chain_and_or(10, 20) or -1) == 33);
static_assert((ct_chain_and_or(10, -1) or -1) == 113);
static_assert(ct_chain_and_or(-1, 20).is_none());

int main(void) {
	// 1. `?.` / `?->` on Option (field, UFCS, flattening, plain `.`, no Option<->Result mixing, void, zero-copy, skip args)
	int oc1 = (int)(get_user(1)?.profile?.name?.length() or 0);
	int oc2 = multiline_chain(2) or -1;
	int oc3 = ((get_user(99)?.profile?.name or "anon") == "anon") ? 1 : 0;
	int oc4 = get_user(99)?.opt_profile()?.name?.length().is_value() ? 1 : 0;
	// Option?.res_fn() -> Option(Result) (no silent mixing)
	auto opt_of_res = parse_pos(7)?.res_from_int();
	int oc5 = (opt_of_res.is_value() && (opt_of_res.unwrap() or 0) == 7) ? 1 : 0;
	auto opt_of_res_err = parse_pos(0)?.res_from_int();
	int oc6 = opt_of_res_err.is_none() ? 1 : 0;
	// Zero-copy mutable lvalue `opt?->bump(5)` returning `Option(void)`
	creek::Option(Counter) c_opt = .Value((Counter){ .count = 7 });
	creek::Option(void) bump_res = c_opt?->bump(5);
	int oc7 = c_opt?.read() or 0;
	// Short-circuit skips call arguments on `.None`
	g_side_effects = 0;
	creek::Option(Counter) none_ctr = .None;
	none_ctr?->bump(record_side_effect());
	int oc8 = g_side_effects;
	// Ternary zero ambiguity with `?.`
	int pick_t = 1;
	int oc9 = (pick_t ? (c_opt?.read() or 0) : 0) == 12 ? 1 : 0;
	int oc10 = (bump_res.is_value() && (c_opt?.read().is_value() ? 1 : 0) == 1) ? 1 : 0;

	// 2. `?.` / `?->` on Result (flattening, error widening, explicit `.map_error`, Result?.opt_fn() no silent mixing)
	int rc1 = div_exact(40, 2)?.step_long_err() or -1;
	long rc2 = div_exact(40, 0)?.step_long_err().unwrap_error();
	int rc3 = small_fail(10).map_error([](SmallErr e) { return (BigErr){ .detail = e.code * 10 }; })?.step_big_err() or -1;
	int rc4 = small_fail(-5).map_error([](SmallErr e) { return (BigErr){ .detail = e.code * 10 }; })?.step_big_err().unwrap_error().detail;
	// Result?.opt_fn() -> Result(Option, E)
	auto res_of_opt = div_exact(10, 2)?.opt_from_int();
	int rc5 = (res_of_opt.is_ok() && (res_of_opt.unwrap() or 0) == 5) ? 1 : 0;
	creek::Result(Counter, int) c_res = .Ok((Counter){ .count = 3 });
	creek::Result(void, int) c_res_v = c_res?->bump(4);
	int rc6 = (c_res_v.is_ok() && (c_res?.read() or 0) == 7) ? 1 : 0;

	// 3. `?.` / `?->` on raw pointers (multi-hop null-safe, normalization, `?.` UFCS on T *, `Option(Node *)::Value(nullptr)?->id`)
	Node grand = { .parent = nullptr, .id = 42 };
	Node mid = { .parent = &grand, .id = 9 };
	Node *mid_ptr = &mid;
	Node *null_node = nullptr;
	int pc1 = mid_ptr?->parent?->id or 0;
	int pc2 = mid_ptr?->parent?->parent?->id or 0;
	Server srv_ok = { .host = "example" };
	Server srv_null_host = { .host = nullptr };
	Config cfg_ok = { .server = &srv_ok };
	Config cfg_null_host = { .server = &srv_null_host };
	Config *cfg_p1 = &cfg_ok;
	Config *cfg_p2 = &cfg_null_host;
	Config *cfg_null = nullptr;
	const char *h1 = cfg_p1?->server?->host or "localhost";
	const char *h2 = cfg_p2?->server?->host or "localhost";
	const char *h3 = cfg_null?->server?->host or "localhost";
	int pc3 = (strcmp(h1, "example") == 0) ? 1 : 0;
	int pc4 = (strcmp(h2, "localhost") == 0 && strcmp(h3, "localhost") == 0) ? 1 : 0;
	int pc5 = mid_ptr?->get_id() or 0;
	int pc6 = null_node?->get_id() or 0;
	int pc7 = ((mid_ptr?.ptr_tag() or 0) == 109 && null_node?.ptr_tag().is_none()) ? 1 : 0;
	creek::Option(Node *) opt_null_node = .Value(nullptr);
	int pc8 = opt_null_node?->id.is_none() ? 1 : 0;
	creek::Option(Node *) opt_valid_node = .Value(&mid);
	int pc9 = ((opt_valid_node?->id or 0) == 9) ? 1 : 0;

	// 4. `or` diverging jumps, labels, blocks, `defer`, lambdas
	g_eval_count = 0;
	int oj1 = sum_two_opts(12, 18) or -1;
	int oj2 = sum_two_opts(-5, 18) or -1;
	int eval_once = (g_eval_count == 3) ? 1 : 0;
	int nums[3] = { 11, 99, 33 };
	int oj3 = deref_found(nums, 3, 99) or -1;
	creek::Option(creek::Option(int)) nn = .Value(.Value(77));
	int oj4 = unwrap_nested(nn) or -1;
	int oj5 = eval_once;
	int oj6 = chain_res_void(0).unwrap_error();
	int oj7 = chain_res_void(1) or 0;
	int out_ptr = 0;
	int v11 = 11;
	void_ptr_guard(&v11, &out_ptr);
	void_ptr_guard(nullptr, &out_ptr);
	int oj8 = out_ptr;
	int oj10 = target_braced_return(-1).code;
	int oj11 = arg_list_or_return(-1, 5);
	int oj12 = diverging_block_or(-1);
	g_defer_log = 0;
	auto d_ignored = defer_on_or_return(1);
	(void) d_ignored;
	int oj13 = g_defer_log;
	int oj14 = explicit_add_opts(15, 20) or -1;
	int oj15 = explicit_ret_check(-3);
	auto lam = [] creek::Option(int)(int x) {
		int v = parse_pos(x) or return;
		return .Value(v + 5);
	};
	int oj16 = lam(10) or -1;
	int oj17 = disamb_or(.Value(1), 1, .Value(0), .Value(9)) or -1;
	int oj18 = disamb_or(.Value(0), 1, .Value(0), .Value(9)) or -1;
	int oj19 = disamb_or(.None, 1, .Value(1), .Value(2)).is_none() ? 1 : 0;
	// Labeled `or { ... break outer; }`, `or continue outer_c`, `or goto cleanup`, `or break`
	int grid_found = 0;
	outer: for (int r : 0..<3) {
		for (int c : 0..<3) {
			creek::Option(int) cell = (r == 1 && c == 1) ? creek::Option(int)::None : creek::Option(int)::Value(r * 10 + c);
			int v = cell or {
				grid_found = 200;
				break outer;
			};
			(void) v;
		}
	}
	int cont_sum = 0;
	outer_c: for (int r : 0..<3) {
		for (int c : 0..<2) {
			creek::Option(int) cell = (r == 1) ? creek::Option(int)::None : creek::Option(int)::Value(1);
			int v = cell or continue outer_c;
			cont_sum += v;
		}
	}
	int arr_brk = 0;
	int tbl[3] = { 10, 20, 30 };
	for (int i : 0..<4) {
		creek::Option(int) idx_o = i < 3 ? creek::Option(int)::Value(i) : creek::Option(int)::None;
		int idx = idx_o or break;
		arr_brk += tbl[idx];
	}
	int oj20 = grid_found + (cont_sum == 4 && arr_brk == 60 ? 0 : 1000);
	int oj21 = goto_cleanup_or(nullptr);

	// 5. `or` non-diverging fallback values + pointer null-coalescing `or` + strict C23 `||` on scalars
	int fb1 = parse_pos(-1) or 8080;
	int fb2 = parse_pos(42) or 8080;
	const char[] nm1 = get_user(99)?.profile?.name or get_user(1)?.profile?.name or "anonymous";
	const char[] nm2 = get_user(99)?.profile?.name or get_user(88)?.profile?.name or "anonymous";
	int fb3 = (nm1 == "alice") ? 1 : 0;
	int fb4 = (nm2 == "anonymous") ? 1 : 0;
	creek::Option(Point) no_pt = .None;
	Point dp = no_pt or { .x = 3, .y = 4 };
	int fb5 = (dp.x == 3 && dp.y == 4) ? 1 : 0;
	int fb6 = parse_pos(-2) or fb_blk: { int t = 10; break fb_blk t + 5; };
	int fb7 = div_exact(40, 0) or 10;
	// Result(T, E1) or Result(T, E2) chaining
	auto chained_res = div_exact(40, 0) or step_long_err(20);
	int fb8 = chained_res or -1;
	// C23 `||` on scalars yields `int` 0/1; Creek `or` on pointers returns `T *` null-coalescing!
	int sc_or1 = (0 || 42);
	int sc_or2 = (0 || 0);
	Node *ptr_or1 = null_node or mid_ptr;
	Node *ptr_or2 = null_node or null_node;
	int fb9 = (sc_or1 == 1 && sc_or2 == 0) ? 1 : 0;
	int fb10 = (ptr_or1 == mid_ptr && ptr_or2 == nullptr) ? 1 : 0;
	int fb11 = ((div_widen_err(40, 2) or -1) == 25 && (big_convert(10) or -1) == 100 && big_convert(-5).unwrap_error().detail == -50) ? 1 : 0;
	int fb12 = (explicit_return_val(-1) == -1 && explicit_return_val(4) == 5) ? 1 : 0;

	int ct_ok = ((ct_chain_and_or(3, 4) or 0) == 10) ? 1 : 0;

	printf("optc=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d resc=%d,%ld,%d,%d,%d,%d ptrc=%d,%d,%d,%d,%d,%d,%d,%d,%d orj=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d orfb=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d ct=%d\n",
		oc1, oc2, oc3, oc4, oc5, oc6, oc7, oc8, oc9, oc10,
		rc1, rc2, rc3, rc4, rc5, rc6,
		pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9,
		oj1, oj2, oj3, oj4, oj5, oj6, oj7, oj8, oj10, oj11, oj12, oj13, oj14, oj15, oj16, oj17, oj18, oj19, oj20, oj21,
		fb1, fb2, fb3, fb4, fb5, fb6, fb7, fb8, fb9, fb10, fb11, fb12,
		ct_ok);
	return 0;
}
