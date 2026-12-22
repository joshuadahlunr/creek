// expect: ifcase=15,-1,20,42 wcase=10,30 zcopy=12,50,150,7 destr=3,4,7,11,99,25,7 cplit=7,10,77,12 cf=2,11 mline=42,15,5,22 adapt=0:10,1:20,2:30|30,20,10|9,6,3
// hdet: true
#include <stdio.h>

struct Point {
	int x;
	int y;
};

struct Stats {
	int hp;
	int shield;
};

struct Hero {
	using Stats stats;
	int level;
};

enum union Shape {
	Circle(int r);
	Rect {
		int w;
		int h;
	};
};

struct Counter {
	int cur;
	int end;
	creek::Option(int) operator next(Self *self) {
		if (self->cur >= self->end) return .None;
		int out = self->cur;
		self->cur += 1;
		return .Value(out);
	}
};

constexpr type Box(constexpr type T) {
	return struct {
		T value;
	};
}

struct CompactLayout {
	int a;
	constexpr if (1) int b;
	constexpr if (0) int skipped;
};

int sum_point(Point p) {
	auto { .x, .y } = p;
	return x + y;
}

int main(void) {
	// 1. `if (case pat = expr)` statement and `*v` pointer mutation.
	creek::Option(int) o_hit = .Value(10);
	creek::Option(int) o_miss = .None;
	int ic1 = 0;
	if (case .Value(v) = o_hit) ic1 = v + 5;
	int ic2 = -1;
	if (case .Value(v) = o_miss) ic2 = v;
	if (case .Value(*vp) = o_hit) *vp += 10;
	int ic3 = o_hit or 0;
	creek::Result(int, int) r_ok = .Ok(42);
	int ic4 = 0;
	if (case .Ok(v) = r_ok) ic4 = v;

	// 2. `while (case pat = expr)` statement with mutating `->operator next()`.
	Counter c1 = { .cur = 1, .end = 5 };
	int wc1 = 0;
	while (case .Value(v) = c1->operator next()) wc1 += v;
	Counter c2 = { .cur = 1, .end = 6 };
	int wc2 = -1;
	while (case .Value(v) = c2->operator next()) {
		if (v == 3) { wc2 = v * 10; break; }
	}

	// 3. Zero-copy lvalue `switch` with `*r` / `const *r` pointer patterns.
	Shape sh = Shape::Circle(7);
	switch (sh) {
		case .Circle(*r) => *r += 5;
		case .Rect { .w = _, .h = _ } => {}
	}
	int zc1 = switch (sh) {
		case .Circle(r) => r;
		case .Rect { .w = _, .h = _ } => 0;
	};
	Shape rsh = Shape::Rect { .w = 5, .h = 10 };
	switch (rsh) {
		case .Circle(_) => {}
		case .Rect { .w = *w, .h = *h } => {
			*w *= 2;
			*h += 5;
		}
	}
	int zc2 = 0;
	int zc3 = 0;
	switch (rsh) {
		case .Rect { .w, .h } => {
			zc2 = w * 5;
			zc3 = w * h;
		}
		case .Circle(_) => {}
	}
	const Shape csh = Shape::Circle(7);
	int zc4 = switch (csh) {
		case .Circle(const *r) => *r;
		case .Rect { .w = _, .h = _ } => 0;
	};

	// 4. Struct destructuring (`auto { ... }`, `const auto`, `*ptr`, `using` fields).
	Point pt = { .x = 3, .y = 4 };
	auto { .x, .y } = pt;
	const auto { .x = cx, .y = cy } = pt;
	auto { .x = mx } = pt;
	mx += 8;
	auto { .x = *px } = pt;
	*px = 99;
	Hero hero = { .stats = { .hp = 20, .shield = 5 }, .level = 3 };
	switch (hero) {
		case { .hp = *hp_ptr } => *hp_ptr += 5;
	}
	auto { .hp, .shield } = hero;
	int ds_sum = sum_point((Point){ .x = 3, .y = 4 });

	// 5. C23 `(Type){ ... }` compound literals (struct, range-for, generic constructor, scalar).
	auto pt2 = (Point){ .x = 2, .y = 5 };
	int cp1 = pt2.x + pt2.y;
	int cp2 = 0;
	for (int v : (Counter){ .cur = 1, .end = 5 }) cp2 += v;
	auto boxed = (Box(int)){ .value = 77 };
	int cp4 = (int){ 12 };

	// 6. Unbraced struct `constexpr if (cond) int field;`.
	CompactLayout cl = { .a = 2, .b = 11 };
	static_assert(sizeof(CompactLayout) == 2 * sizeof(int));

	// 7. Multi-line binary `*` & `&` alongside pointer-deref statement.
	int prod = 6
		* 7;
	int masked = 0x3F
		& 0x0F;
	int tgt = 10;
	int *tp = &tgt;
	int keep = 5;
	*tp = 22;

	// 8. Pure-Creek `creek::enumerate` and `creek::reverse` (fixed array, slice, VLA).
	int seq[3] = { 10, 20, 30 };
	unsigned long ei[3] = {};
	int ev[3] = {};
	int ec = 0;
	for (auto item : creek::enumerate(seq)) {
		ei[ec] = item.index;
		ev[ec] = item.value;
		ec += 1;
	}
	int rv[3] = {};
	int rc = 0;
	const int[] seq_s = seq;
	for (auto val : creek::reverse(seq_s)) {
		rv[rc] = val;
		rc += 1;
	}
	int vn = 3;
	int vla[vn];
	vla[0] = 3;
	vla[1] = 6;
	vla[2] = 9;
	int vr[3] = {};
	int vrc = 0;
	for (auto val : creek::reverse(vla)) {
		vr[vrc] = val;
		vrc += 1;
	}

	printf("ifcase=%d,%d,%d,%d wcase=%d,%d zcopy=%d,%d,%d,%d destr=%d,%d,%d,%d,%d,%d,%d cplit=%d,%d,%d,%d cf=%d,%d mline=%d,%d,%d,%d adapt=%lu:%d,%lu:%d,%lu:%d|%d,%d,%d|%d,%d,%d\n",
		ic1, ic2, ic3, ic4,
		wc1, wc2,
		zc1, zc2, zc3, zc4,
		x, y, cx + cy, mx, pt.x, hp, ds_sum,
		cp1, cp2, boxed.value, cp4,
		cl.a, cl.b,
		prod, masked, keep, tgt,
		ei[0], ev[0], ei[1], ev[1], ei[2], ev[2],
		rv[0], rv[1], rv[2],
		vr[0], vr[1], vr[2]);
	return 0;
}
