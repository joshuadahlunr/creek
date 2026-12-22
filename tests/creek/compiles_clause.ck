// hdet: true
// expect: compiles_clause=1,0,1,0,1,0,1,2,42,-1,123,77
#include <stdio.h>

struct Point {
	int x;
	int y;
};

struct Incomplete;

int add2(int a, int b) { return a + b; }

constexpr type Box(constexpr type T) {
	return struct {
		T value;
	};
}

// File-scope static assertions over expressions, types, blocks, and DOIR passthrough.
static_assert(compiles(1 + 2) == 1);
static_assert(compiles(no_such_symbol) == 0);
static_assert(compiles(int) == 1);
static_assert(compiles(struct Point) == 1);
static_assert(compiles(struct Point *) == 1);
static_assert(compiles(NoSuchType) == 0);
static_assert(compiles(Box(int)) == 1);
static_assert(compiles(Box(NoSuchType)) == 0);
static_assert(compiles(sizeof(struct Point)) == 1);
static_assert(compiles(sizeof(struct Incomplete)) == 0);
static_assert(compiles(sizeof(void)) == 0);
static_assert(compiles(add2(1, 2)) == 1);
static_assert(compiles(add2(1)) == 0);
static_assert(compiles(add2(1, 2, 3)) == 0);
static_assert(compiles(1.5 & 2.5) == 0);
static_assert(compiles(~1.5) == 0);
static_assert(compiles(constexpr(10 + 20)) == 1);
static_assert(compiles { int a = 1; int b = a + 2; (void)b; } == 1);
static_assert(compiles { int a = no_such_symbol; (void)a; } == 0);
static_assert(compiles { return 1; } == 0);
static_assert(compiles(doir::std::integer::add(1.5, 2.5)) == 0);
static_assert(compiles(doir::std::float::add(1.5, 2.5)) == 1);
static_assert(compiles {
	language "doir" {
		_probe_ok : std.u64 = 1
	}
} == 1);
static_assert(compiles {
	language "doir" {
		_probe_bad : std.u8 = 999
	}
} == 0);

// File-scope `constexpr if (compiles(...))` skips invalid untaken branch.
constexpr if (compiles(no_such_global_feature)) {
	int broken_decl = undeclared_initializer_here;
} else {
	int file_selected = 123;
}

// Rollback check: a local type/typedef inside `compiles { ... }` must not leak into outer scope.
static_assert(compiles {
	struct ProbeOnly { int k; };
	struct ProbeOnly tmp = { 7 };
	(void)tmp.k;
} == 1);
static_assert(compiles(sizeof(struct ProbeOnly)) == 0);
static_assert(compiles {
	typedef int ProbeAlias;
	ProbeAlias v = 9;
	(void)v;
} == 1);
static_assert(compiles(ProbeAlias) == 0);

// Generic Creek function using `compiles(...)` + `constexpr if` per specialization.
int smart_combine(constexpr type T, T a, T b) {
	constexpr if (compiles(a & b)) {
		return (int)(a & b);
	} else constexpr if (compiles(a + b)) {
		return (int)(a + b);
	} else {
		return -1;
	}
}

int main(void) {
	struct Point p1 = { 3, 4 };
	struct Point p2 = { 5, 6 };
	int x = 10;
	int *ip1 = &x;
	int *ip2 = &x;

	// Function-scope probes on locals, fields, pointers, structs, and `constexpr(runtime)`.
	static_assert(compiles(p1.x) == 1);
	static_assert(compiles(p1.z) == 0);
	static_assert(compiles(p1 + p2) == 0);
	static_assert(compiles(p1 == p2) == 1);
	static_assert(compiles(p1 < p2) == 0);
	static_assert(compiles(ip1 + ip2) == 0);
	static_assert(compiles(ip1 - ip2) == 1);
	static_assert(compiles(ip1 + 1) == 1);
	static_assert(compiles(ip1 + 1.5) == 0);
	static_assert(compiles(constexpr(x)) == 0);
	static_assert(compiles(compiles(no_such)) == 1);

	int c_ok = compiles(p1.x + x);
	int c_bad = compiles(p1.z + x);
	int c_blk_ok = compiles { int local = p1.x + p2.y; (void)local; };
	int c_blk_bad = compiles { struct Point q = p1 + p2; (void)q.x; };
	int c_ty_ok = compiles(struct Point);
	int c_ty_bad = compiles(DoesNotExist);
	int c_nested = compiles {
		int inner = compiles(p1.z);
		(void)inner;
	};

	int r_int = smart_combine(int, 6, 3);
	int r_dbl = smart_combine(double, 12.0, 30.0);
	int r_pt = smart_combine(struct Point, p1, p2);

	int branch_val = 0;
	constexpr if (compiles(p1.z)) {
		branch_val = p1.z + totally_missing;
	} else {
		branch_val = 77;
	}

	printf("compiles_clause=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
		c_ok, c_bad, c_blk_ok, c_blk_bad, c_ty_ok, c_ty_bad, c_nested,
		r_int, r_dbl, r_pt, file_selected, branch_val);
	return 0;
}
