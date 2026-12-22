// expect: dot=7,0,11,9,12,1,2,3,7,5,2,1 tuple=0,14,12,30,100,48 void_opt=1,0,1,0,99 void_res=1,0,1,0,1,7,55
// hdet: true
#include <stdio.h>

enum Color {
	RED = 1,
	BLUE = 2,
	GREEN = 3
};

enum union Shape {
	Origin;
	Circle(int r);
	Rect {
		int w;
		int h;
	};
};

struct Holder {
	creek::Option(int) opt;
	Color color;

	int set_opt(Self *self, creek::Option(int) next) {
		self->opt = next;
		return self->opt or 0;
	}
};

creek::Option(int) make_opt(int v) {
	if (v > 0) return .Value(v);
	return .None;
}

int take_opt(creek::Option(int) o) {
	return switch (o) {
		case .Value(x) => x;
		case .None => 0;
	};
}

int color_code(Color c) {
	return switch (c) {
		case .RED => 1;
		case .BLUE => 2;
		case .GREEN => 3;
	};
}

int area(Shape s) {
	return switch (s) {
		case .Origin => 0;
		case .Circle(r) => r * 2;
		case .Rect { .w, .h } => w * h;
	};
}

int special_rect(Shape s) {
	return switch (s) {
		case .Rect { .w = 3 } => 100;
		case .Rect { .w, .h } => w * h;
		case .Circle(r) => r;
		case .Origin => 0;
	};
}

creek::Option(void) check_even(int n) {
	if (n % 2 == 0) return .Value();
	return .None;
}

creek::Result(void, int) validate_positive(int n) {
	if (n > 0) return .Ok();
	return .Error(-n);
}

int main(void) {
	// 1. Target-typed leading-dot shorthand across all contexts.
	creek::Option(int) o1 = .Value(7);
	creek::Option(int) o2 = make_opt(-1);
	int d1 = o1 or 0;
	int d2 = o2 or 0;
	int d3 = take_opt(.Value(11));
	Holder h = { .opt = .Value(5), .color = .BLUE };
	int d4 = h->set_opt(.Value(9));
	o1 = .None;
	o1 = .Value(12);
	int d5 = o1 or 0;

	creek::Option(int) o_if = .None;
	if (1) o_if = .Value(1);
	creek::Option(int) o_tern = 1 ? .Value(2) : .None;
	creek::Option(int) o_sw = switch (2) {
		case 1 => .None;
		case 2 => .Value(3);
		default => .None;
	};
	creek::Option(creek::Option(int)) nested = .Value(.Value(7));
	int d9 = switch (nested) {
		case .Value(.Value(v)) => v;
		case .Value(.None) => -1;
		case .None => -2;
	};
	Holder h2 = { .opt = .Value(5), .color = .BLUE };
	int d10 = h2.opt or 0;
	int d11 = color_code(h2.color);
	int d12 = (h2.color == .BLUE) ? 1 : 0;

	// 2. Inline-struct multi-field `enum union` variants + patterns + in-place `*w, *h` mutation.
	Shape s0 = .Origin;
	Shape s1 = Shape::Circle(7);
	Shape s2 = Shape::Rect { .w = 3, .h = 4 };
	Shape s3 = .Rect { .w = 5, .h = 6 };
	int t0 = area(s0);
	int t1 = area(s1);
	int t2 = area(s2);
	int t3 = area(s3);
	int t4 = special_rect(s2);
	switch (s3) {
		case .Rect { .w = *w, .h = *h } => {
			*w += 1;
			*h += 2;
		}
		case .Circle(_) => {}
		case .Origin => {}
	}
	int t5 = area(s3);

	// 3. `void` payload in `creek::Option(void)` and `creek::Result(void, int)`.
	creek::Option(void) vo1 = check_even(4);
	creek::Option(void) vo2 = check_even(3);
	creek::Option(void) vo3 = .Value;
	vo1.unwrap();
	int vo_mapped = switch (vo3) {
		case .Value => 99;
		case .None => 0;
	};

	creek::Result(void, int) vr1 = validate_positive(5);
	creek::Result(void, int) vr2 = validate_positive(-7);
	creek::Result(void, int) vr3 = .Ok;
	vr1.unwrap();
	int vr_mapped = switch (vr3) {
		case .Ok => 55;
		case .Error(_) => 0;
	};

	printf("dot=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d tuple=%d,%d,%d,%d,%d,%d void_opt=%d,%d,%d,%d,%d void_res=%d,%d,%d,%d,%d,%d,%d\n",
		d1, d2, d3, d4, d5,
		o_if or 0, o_tern or 0, o_sw or 0, d9, d10, d11, d12,
		t0, t1, t2, t3, t4, t5,
		vo1.is_value() ? 1 : 0, vo1.is_none() ? 1 : 0, vo2.is_none() ? 1 : 0, vo2.is_value() ? 1 : 0, vo_mapped,
		vr1.is_ok() ? 1 : 0, vr1.is_error() ? 1 : 0, vr2.is_error() ? 1 : 0, vr2.is_ok() ? 1 : 0, vr3.is_ok() ? 1 : 0, vr2.unwrap_error(), vr_mapped);
	return 0;
}
