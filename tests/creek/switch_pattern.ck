// expect: tok=0,42,-1,1,99 cls=v,c,d,o,o rng=neg,lo,hi,oth col=10,20,30 boo=1,0 ptr=-1,77 nested=9,5 using=15 mut=11 stmt=42,88 tail=100,200 def=15,20,99 loop=30,9 flt=1,2,3 classic=11
// hdet: true
#include <stdio.h>

enum TokKind {
	TOK_EOF = 0,
	TOK_INT = 1,
	TOK_IDENT = 2,
};

struct Token {
	TokKind kind;
	int value;
};

struct Point {
	int x;
	int y;
};

struct Boxed {
	int id;
	Point pos;
};

struct Wrapper {
	int pad;
	using Point pt;
};

enum Color {
	RED = 0,
	GREEN = 1,
	BLUE = 2,
};

int token_cost(Token tok) {
	auto cost = switch (tok) {
		case { .kind = .TOK_INT, .value = 0 } => 0;
		case { .kind = .TOK_INT, .value } if (value > 50) => 99;
		case { .kind = .TOK_INT, .value } => value;
		case { .kind = .TOK_EOF } => -1;
		default => 1;
	};
	return cost;
}

char classify_char(char ch, bool allow_digits) {
	return switch (ch) {
		case 'a' | 'e' | 'i' | 'o' | 'u' => 'v';
		case 'a'..='z' | 'A'..='Z'       => 'c';
		case '0'..='9' if (allow_digits) => 'd';
		default                          => 'o';
	};
}

const char *classify_range(int x) {
	return switch (x) {
		case -10..=-1 => "neg";
		case 0..=9    => "lo";
		case 10..<20  => "hi";
		default       => "oth";
	};
}

int color_score(Color c) {
	return switch (c) {
		case .RED   => 10;
		case .GREEN => 20;
		case .BLUE  => 30;
	};
}

int bool_score(bool b) {
	return switch (b) {
		case true  => 1;
		case false => 0;
	};
}

int read_ptr(const int *ptr) {
	return switch (ptr) {
		case nullptr => -1;
		case p       => *p;
	};
}

int tail_switch(int x) {
	return switch (x) {
		case 1 => 100;
		default => 200;
	};
}

int defer_in_arm(int x, int *trace) {
	int v = switch (x) {
		case 1 => b_d: {
			defer *trace = *trace + 10;
			break b_d 5;
		}
		case 2 => {
			defer *trace = *trace + 20;
			return 99;
		}
		default => 0;
	};
	return v + *trace;
}

int loop_and_switch(void) {
	int found = -1;
	outer: for (int i = 0; i < 6; ++i) {
		switch (i) {
			case 3 => { found = i * 10; break outer; }
			default => {}
		}
	}

	int sum = 0;
	for (int i = 0; i < 6; ++i) {
		switch (i) {
			case 2 | 4 => continue;
			default => sum = sum + i;
		}
	}
	return found * 100 + sum;
}

int float_switch(double v) {
	return switch (v) {
		case 0.0..=1.5 => 1;
		case 1.5..<3.0 => 2;
		default        => 3;
	};
}

int classic_switch(int code) {
	int acc = 0;
	switch (code) {
		case 0:
			acc = acc + 1;
			[[fallthrough]];
		case 1:
			acc = acc + 10;
			break;
		default:
			acc = -1;
			break;
	}
	return acc;
}

int main(void) {
	int t0 = token_cost((Token){ TOK_INT, 0 });
	int t1 = token_cost((Token){ TOK_INT, 42 });
	int t2 = token_cost((Token){ TOK_EOF, 0 });
	int t3 = token_cost((Token){ TOK_IDENT, 7 });
	int t4 = token_cost((Token){ TOK_INT, 80 });

	char c0 = classify_char('e', true);
	char c1 = classify_char('K', true);
	char c2 = classify_char('7', true);
	char c3 = classify_char('7', false);
	char c4 = classify_char('!', true);

	int xval = 77;
	int p0 = read_ptr(nullptr);
	int p1 = read_ptr(&xval);

	Boxed bx = { 1, { 0, 9 } };
	Boxed bx2 = { 1, { 5, 3 } };
	int n1 = switch (bx) {
		case { .pos = { .x = 0, .y } } => y;
		case { .pos = { .x = vx, .y = _ } } => vx;
	};
	int n2 = switch (bx2) {
		case { .pos = { .x = 0, .y } } => y;
		case { .pos = { .x = vx, .y = _ } } => vx;
	};

	// Destructuring through a `using` struct field.
	Wrapper w = { 0, { 3, 15 } };
	int u1 = switch (w) {
		case { .x = 3, .y } => y;
		default => -1;
	};

	// Mutable pattern binding (C default-mutable).
	int m1 = switch (10) {
		case 0 => 0;
		case n => b_m: {
			n = n + 1;
			break b_m n;
		}
	};

	// Statement-position switch stops at `}` so `*p = 42;` parses as next statement.
	int slot = 0;
	int *sp = &slot;
	int acc = 0;
	switch (1) {
		case 1 => acc = 88;
		default => acc = 0;
	}
	*sp = 42;

	int tr1 = 0;
	int d1 = defer_in_arm(1, &tr1);
	int tr2 = 0;
	int d2 = defer_in_arm(2, &tr2);

	int ls = loop_and_switch();
	int l_found = ls / 100;
	int l_sum = ls % 100;

	printf("tok=%d,%d,%d,%d,%d cls=%c,%c,%c,%c,%c rng=%s,%s,%s,%s col=%d,%d,%d boo=%d,%d ptr=%d,%d nested=%d,%d using=%d mut=%d stmt=%d,%d tail=%d,%d def=%d,%d,%d loop=%d,%d flt=%d,%d,%d classic=%d\n",
		t0, t1, t2, t3, t4,
		c0, c1, c2, c3, c4,
		classify_range(-5), classify_range(0), classify_range(19), classify_range(20),
		color_score(RED), color_score(GREEN), color_score(BLUE),
		bool_score(true), bool_score(false),
		p0, p1, n1, n2, u1, m1,
		slot, acc,
		tail_switch(1), tail_switch(9) + 0,
		d1, tr2, d2,
		l_found, l_sum,
		float_switch(1.5), float_switch(2.5), float_switch(3.0),
		classic_switch(0));
	return 0;
}
