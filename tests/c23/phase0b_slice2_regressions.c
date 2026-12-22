// parity: c23
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <complex.h>

struct SAlign {
	int a;
	alignas(32) int b;
};

struct SQual {
	volatile int v;
	_Atomic int atom;
};

static int vol_atom_param(volatile int vp, _Atomic int ap) {
	vp += 3;
	ap += 4;
	return vp + ap;
}

struct BfA { char x; uint32_t a : 20; };
struct BfB { char x; uint32_t a : 25; };
struct BfC { uint8_t a : 5; uint32_t : 0; char y; };
struct BfD { uint8_t a : 5; uint32_t : 3; char y; };
struct BfE { uint8_t a : 5; uint32_t : 4; char y; };
struct BfF { uint16_t a : 10; uint8_t b : 4; uint8_t c : 4; };
struct BfG { uint64_t a : 40; uint32_t b : 24; };
struct BfH { uint64_t a : 40; uint32_t b : 25; };
struct __attribute__((packed)) BfP { char x; uint32_t a : 25; uint32_t b : 7; };
union BfU { uint8_t a : 3; uint64_t b : 40; };

struct BfInit {
	int s : 5;
	int : 3;
	uint32_t u : 20;
	bool fl : 1;
};

struct Fam1 {
	int len;
	double data[];
};

struct Fam2 {
	short a;
	char b;
	char data[];
};

struct Inner {
	int x;
	int y;
};

struct Outer {
	struct Inner a;
	int z;
};

union BigU {
	uint8_t tag;
	uint64_t big;
};

static struct BfInit g_bf = { -5, 123456, 1 };
static struct Outer g_desig = { .a.x = 10, 20, 30 };
static int g_elide[2][2] = { 1, 2, 3, 4 };
static int g_elide_unsized[][2] = { 5, 6, 7, 8, 9 };
static struct Outer g_over = { .a = { 11, 22 }, .a = { 33 } };
static union BigU g_uover = { .big = 0x123456789ABCDEF0ULL, .tag = 5 };
static bool g_bool = 5;
static int g_f2i = 3.7;
static unsigned int g_uwrap = -1;
static signed char g_swrap = 255;
static double _Complex g_cmplx = CMPLX(1.5, 2.5);
static double _Complex g_cmplx_i = 4;

int g_hidden = 41;
thread_local int g_tls = 10;

static double sum_va_auto(int count, ...) {
	va_list ap;
	va_start(ap, count);
	double total = 0.0;
	for (int i = 0; i < count; ++i) {
		auto elem = va_arg(ap, double);
		total += elem;
	}
	va_end(ap);
	return total;
}

static int run_vla_suite(int rows, int cols) {
	int loop_sum = 0;
	for (int iter = 0; iter < 500; ++iter) {
		int scratch[cols];
		scratch[0] = iter;
		scratch[cols - 1] = iter + 1;
		loop_sum += scratch[cols - 1] - scratch[0];
	}
	int mat[rows][cols];
	for (int r = 0; r < rows; ++r) {
		for (int c = 0; c < cols; ++c)
			mat[r][c] = r * 10 + c;
	}
	int mat_fixed[rows][4];
	mat_fixed[rows - 1][3] = 77;
	int mat_outer[3][cols];
	mat_outer[2][cols - 1] = 88;
	int zeros[cols] = {};
	int zero_ok = 1;
	for (int i = 0; i < cols; ++i)
		if (zeros[i] != 0) zero_ok = 0;
	typeof(zeros) copy_vla = {};
	copy_vla[0] = 9;
	size_t sz_mat = sizeof(mat);
	size_t sz_row = sizeof(mat[0]);
	size_t sz_type = sizeof(int[rows][cols]);
	size_t sz_typeof = sizeof(typeof(zeros));
	return (loop_sum == 500 && mat[1][2] == 12 && mat_fixed[rows - 1][3] == 77
		&& mat_outer[2][cols - 1] == 88 && zero_ok && copy_vla[0] == 9 && copy_vla[cols - 1] == 0
		&& sz_mat == (size_t) (rows * cols) * sizeof(int)
		&& sz_row == (size_t) cols * sizeof(int)
		&& sz_type == sz_mat
		&& sz_typeof == (size_t) cols * sizeof(int)) ? 1 : 0;
}

int main(void) {
	// 1. Per-field alignas + field/param volatile & _Atomic
	struct SAlign sa = { 7, 13 };
	int align_ok = (sizeof(struct SAlign) == 64 && alignof(struct SAlign) == 32
		&& offsetof(struct SAlign, b) == 32 && sa.a == 7 && sa.b == 13) ? 1 : 0;
	struct SQual sq = { 10, 20 };
	sq.v += 5;
	sq.atom += 7;
	int qual_r = sq.v + sq.atom + vol_atom_param(1, 2);

	// 2. SysV bitfield layout & runtime packed/odd-byte read/write
	int bf_layout_ok = (
		sizeof(struct BfA) == 4 && alignof(struct BfA) == 4
		&& sizeof(struct BfB) == 8 && alignof(struct BfB) == 4
		&& sizeof(struct BfC) == 5 && alignof(struct BfC) == 1 && offsetof(struct BfC, y) == 4
		&& sizeof(struct BfD) == 2 && alignof(struct BfD) == 1 && offsetof(struct BfD, y) == 1
		&& sizeof(struct BfE) == 3 && alignof(struct BfE) == 1 && offsetof(struct BfE, y) == 2
		&& sizeof(struct BfF) == 4 && alignof(struct BfF) == 2
		&& sizeof(struct BfG) == 8 && alignof(struct BfG) == 8
		&& sizeof(struct BfH) == 16 && alignof(struct BfH) == 8
		&& sizeof(struct BfP) == 5 && alignof(struct BfP) == 1
		&& sizeof(union BfU) == 8 && alignof(union BfU) == 8
	) ? 1 : 0;
	struct BfP packed_bf = { 0 };
	packed_bf.x = 5;
	packed_bf.a = 0x1234567;
	packed_bf.b = 0x55;
	struct BfA bfa = { 3, 0xABCDE };
	struct BfG bfg = { 0x123456789AULL, 0xABCDEF };
	int bf_rt_ok = (packed_bf.x == 5 && packed_bf.a == 0x1234567 && packed_bf.b == 0x55
		&& bfa.x == 3 && bfa.a == 0xABCDE
		&& bfg.a == 0x123456789AULL && bfg.b == 0xABCDEF
		&& g_bf.s == -5 && g_bf.u == 123456 && g_bf.fl == true) ? 1 : 0;

	// 3. Flexible array members
	int fam_ok = (sizeof(struct Fam1) == 8 && alignof(struct Fam1) == 8 && offsetof(struct Fam1, data) == 8
		&& sizeof(struct Fam2) == 4 && alignof(struct Fam2) == 2 && offsetof(struct Fam2, data) == 3) ? 1 : 0;
	struct Fam2 *f2 = (struct Fam2 *) malloc(sizeof(struct Fam2) + 8);
	f2->a = 12;
	f2->b = 34;
	f2->data[0] = 'O';
	f2->data[1] = 'K';
	f2->data[2] = '\0';
	int fam_rt = (f2->a == 12 && f2->b == 34 && f2->data[0] == 'O' && f2->data[1] == 'K') ? 1 : 0;
	free(f2);

	// 4. Stack-based VLAs
	int vla_ok = run_vla_suite(3, 4);

	// 5. Local & static initializers (union zeroing, nested designator, brace elision, overwrite, scalar conversions)
	union BigU lu = { .big = 0xFFFFFFFFFFFFFFFFULL, .tag = 7 };
	struct Outer l_desig = { .a.x = 10, 20, 30 };
	int l_elide[2][2] = { 1, 2, 3, 4 };
	int l_elide_u[][2] = { 5, 6, 7, 8, 9 };
	struct Outer l_flat = { 7, 8, 9 };
	int init_ok = (
		lu.big == 7 && g_uover.big == 5
		&& l_desig.a.x == 10 && l_desig.a.y == 20 && l_desig.z == 30
		&& g_desig.a.x == 10 && g_desig.a.y == 20 && g_desig.z == 30
		&& l_elide[1][0] == 3 && l_elide[1][1] == 4
		&& g_elide[1][0] == 3 && g_elide[1][1] == 4
		&& sizeof(l_elide_u) == 6 * sizeof(int) && l_elide_u[2][0] == 9 && l_elide_u[2][1] == 0
		&& sizeof(g_elide_unsized) == 6 * sizeof(int) && g_elide_unsized[2][0] == 9 && g_elide_unsized[2][1] == 0
		&& l_flat.a.x == 7 && l_flat.a.y == 8 && l_flat.z == 9
		&& g_over.a.x == 33 && g_over.a.y == 0
		&& g_bool == true && g_f2i == 3 && g_uwrap == 0xFFFFFFFFU && g_swrap == -1
		&& creal(g_cmplx) == 1.5 && cimag(g_cmplx) == 2.5
		&& creal(g_cmplx_i) == 4.0 && cimag(g_cmplx_i) == 0.0
	) ? 1 : 0;

	// 6. Block-scope extern, extern thread_local, and block-scope function prototype
	int g_hidden = 1;
	int blk_ext_val = 0;
	{
		extern int g_hidden;
		g_hidden += 1;
		blk_ext_val = g_hidden;
	}
	int blk_tls_val = 0;
	{
		extern thread_local int g_tls;
		g_tls += 5;
		blk_tls_val = g_tls;
	}
	int late_helper(int);
	int proto_val = late_helper(7);
	int link_ok = (g_hidden == 1 && blk_ext_val == 42 && blk_tls_val == 15 && proto_val == 21) ? 1 : 0;

	// 7. va_arg / CMPLX auto inference & switch case width masking
	double va_s = sum_va_auto(3, 1.5, 2.5, 3.0);
	auto az = CMPLX(2.0, 3.0);
	typeof(CMPLXF(1.0f, 2.0f)) azf = CMPLXF(4.0f, 5.0f);
	unsigned int u_sw = 0xFFFFFFFFU;
	int sw_hit = 0;
	switch (u_sw) {
		case -1: sw_hit += 10; break;
		default: break;
	}
	int i_sw = 5;
	switch (i_sw) {
		case 0x100000005ULL: sw_hit += 20; break;
		default: break;
	}
	int inf_sw_ok = (va_s == 7.0 && creal(az) == 2.0 && cimag(az) == 3.0
		&& sizeof(azf) == 8 && crealf(azf) == 4.0f && sw_hit == 30) ? 1 : 0;

	printf("s2=%d,%d|%d,%d|%d,%d|%d|%d|%d|%d\n",
		align_ok, qual_r, bf_layout_ok, bf_rt_ok, fam_ok, fam_rt, vla_ok, init_ok, link_ok, inf_sw_ok);
	return 0;
}

int late_helper(int v) {
	return v * 3;
}
