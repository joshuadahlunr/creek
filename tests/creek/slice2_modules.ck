// hdet: true
// expect: slice2_mod=105,12,42,11,2.5,15,3,7,23
#include <stdio.h>

import "slice2_mod/math.ck";
import "slice2_mod/geom.ck" as g;
import "slice2_mod/common";

static_assert(common::BASE == 100);
static_assert(!compiles(math::secret(1)));
static_assert(!compiles(math::nested::hidden_in_ns()));
static_assert(!compiles(g::Point::priv_helper()));
static_assert(!compiles(common::hidden_common()));

int main(void) {
	int r1 = math::add_base(2, 3);
	int r2 = math::max_val(7, 12);
	math::Box(int) b = { 42 };
	int r3 = b.get();
	int r4 = math::pick(10);
	double r5 = math::pick(2.0);
	int r6 = math::nested::mul(3, 5);
	g::touch_shared();
	int r7 = common::shared_counter;
	g::Point p1 = {};
	g::Point p2 = { .x = 20 };
	int r8 = p1.sum();
	int r9 = p2.sum() - 1;
	printf("slice2_mod=%d,%d,%d,%d,%.1f,%d,%d,%d,%d\n", r1, r2, r3, r4, r5, r6, r7, r8, r9);
	return 0;
}
