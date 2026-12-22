// hdet: true
// expect: shape=0,314,12,1000,15 opt=1,0,21,99,42,31,0,0,7,-1,-2 res=1,0,10,0,-5,15,1,0,-5 rec=60
#include <stdio.h>

struct Box {
	int w;
	int h;
};

enum union Shape : unsigned char {
	Point;
	Circle(int radius);
	Rect(Box b);

	int score(const Self *self) {
		return switch (*self) {
			case .Point => 0;
			case .Circle(r) if (r > 10) => 1000;
			case .Circle(r) => r * r * 3 + 14;
			case .Rect({ .w = w, .h = h }) => w * h;
		};
	}
};

enum union Expr;

struct ExprPair {
	const Expr *lhs;
	const Expr *rhs;
};

enum union Expr {
	Lit(int v);
	Add(ExprPair p);
};

int eval_expr(const Expr *e) {
	return switch (*e) {
		case .Lit(v) => v;
		case .Add({ .lhs = l, .rhs = r }) => eval_expr(l) + eval_expr(r);
	};
}

int double_val(int x) { return x * 2; }
int add_five(int x) { return x + 5; }
int add_ten(int x) { return x + 10; }

int nested_opt(creek::Option(creek::Option(int)) o) {
	return switch (o) {
		case .Value(.Value(v)) => v;
		case .Value(.None) => -1;
		case .None => -2;
	};
}

int main(void) {
	// Lazy load of creek::Option from expression position before any type decl.
	auto opt_a = creek::Option(int)::Value(21);
	creek::Option(int) opt_b = creek::Option(int)::None;

	Shape s0 = Shape::Point;
	Shape s1 = Shape::Circle(10);
	Shape s2 = Shape::Rect({ .w = 3, .h = 4 });
	Shape s3 = Shape::Circle(20);

	int mut_bump = switch (s1) {
		case .Point => 0;
		case .Circle(r) => b_bump: {
			r += 5;
			break b_bump r;
		}
		case .Rect(_) => 0;
	};

	auto opt_m1 = opt_a?.double_val();
	auto opt_m2 = opt_a?.add_ten();
	auto opt_m3 = opt_b?.double_val();
	auto opt_m4 = opt_b?.add_ten();

	auto n1 = creek::Option(creek::Option(int))::Value(creek::Option(int)::Value(7));
	auto n2 = creek::Option(creek::Option(int))::Value(creek::Option(int)::None);
	auto n3 = creek::Option(creek::Option(int))::None;

	auto res_ok = creek::Result(int, int)::Ok(10);
	auto res_err = creek::Result(int, int)::Error(-5);
	auto res_m1 = res_ok?.add_five();
	auto res_m2 = res_err?.add_five();

	Expr e1 = Expr::Lit(10);
	Expr e2 = Expr::Lit(20);
	Expr e3 = Expr::Lit(30);
	Expr e12 = Expr::Add({ .lhs = &e1, .rhs = &e2 });
	Expr root = Expr::Add({ .lhs = &e12, .rhs = &e3 });

	printf("shape=%d,%d,%d,%d,%d opt=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d res=%d,%d,%d,%d,%d,%d,%d,%d,%d rec=%d\n",
		s0.score(), s1.score(), s2.score(), s3.score(), mut_bump,
		opt_a.is_value() ? 1 : 0, opt_a.is_none() ? 1 : 0,
		opt_a.unwrap(), opt_b or 99,
		opt_m1.unwrap(), opt_m2.unwrap(),
		opt_m3.is_value() ? 1 : 0, opt_m4.is_value() ? 1 : 0,
		nested_opt(n1), nested_opt(n2), nested_opt(n3),
		res_ok.is_ok() ? 1 : 0, res_ok.is_error() ? 1 : 0,
		res_ok.unwrap(), res_err or 0, res_err.unwrap_error(),
		res_m1.unwrap(), res_m2.is_error() ? 1 : 0, res_m2.is_ok() ? 1 : 0, res_m2.unwrap_error(),
		eval_expr(&root));
	return 0;
}
