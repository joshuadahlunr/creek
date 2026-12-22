// expect: slice1=ok ptr=42 same_addr=1 wider=8 word=8 tags=1234 labels=112 prec=14 max=25 arr=100,1,4,9
// hdet: true
#include <stdio.h>

// 1. Constexpr functions/variables, lazy &x, and aggregate constexpr.
constexpr int fib(int n) {
	return n <= 1 ? n : fib(n - 1) + fib(n - 2);
}

constexpr int g_answer = 42;
constexpr int g_fib8 = fib(8);
static_assert(g_fib8 == 21);

struct Point {
	int x;
	int y;
};

constexpr struct Point g_origin = { 10, 32 };

// 2. Top-level constexpr switch & constexpr if.
constexpr switch (sizeof(void *)) {
	case 8 => constexpr int g_word_size = 8;
	case 4 => constexpr int g_word_size = 4;
	default => { constexpr int g_word_size = 0; }
}

constexpr if (sizeof(void *) == 8) {
	constexpr type TopWord = long;
} else if (sizeof(void *) == 4) {
	constexpr type TopWord = int;
} else {
	constexpr type TopWord = short;
}

// 3. `constexpr type Alias = constexpr switch (...)` and bare derived type args/patterns.
struct Tag {
	int value;
};

constexpr type Box(constexpr type T) {
	return struct {
		T item;
	};
}

constexpr type Wider = constexpr switch (sizeof(int)) {
	case 4 => long;
	default => int;
};

int tag_rank(constexpr type T) {
	return constexpr switch (T) {
		case Tag * => 1;
		case const Tag => 2;
		case Box(int) * => 3;
		case const int * => 4;
		default => 0;
	};
}

// 4. Struct-level constexpr switch, constexpr if, and constexpr for.
struct DynamicLayout {
	constexpr switch (sizeof(int)) {
		case 4 => int header;
		default => short header;
	}
	constexpr if (g_answer == 42) {
		int extra;
	}
	constexpr for (int i = 0; i < 2; i++) {
		static_assert(i >= 0 && i < 2);
	}
};

// 5. Deduced leading `constexpr type T` generic function.
T pick_max(constexpr type T, T a, T b) {
	return a > b ? a : b;
}

int helper_double(int x) {
	return x * 2;
}

// 6. Multiline operators and semantic labels.
int test_labels_and_semis(int *out_ptr) {
	int base = 10 +
		5;
	*out_ptr = base;

	int early = block: {
		if (base > 10)
			break block 100;
		break block base;
	};

	int grid = -1;
	outer: for (int r = 0; r < 3; ++r) {
		for (int c = 0; c < 3; ++c) {
			if (r == 1 && c == 2) {
				grid = r * 10 + c;
				break outer;
			}
			if (r == 0 && c == 1)
				continue outer;
		}
	}

	return early + grid;
}

int test_break_precedence(int x) {
	int sub = b1: {
		for (int i = 0; i < 3; ++i) {
			if (i == 1) break b1 x - 1;
		}
		break b1 0;
	};
	int called = b2: {
		for (int i = 0; i < 3; ++i) {
			if (i == 1) break b2 helper_double(x);
		}
		break b2 0;
	};
	return sub + called;
}

int main(void) {
	const int *p1 = &g_answer;
	const int *p2 = &g_answer;
	int same_addr = (p1 == p2) ? 1 : 0;

	int rank = tag_rank(Tag *) * 1000 +
		tag_rank(const Tag) * 100 +
		tag_rank(Box(int) *) * 10 +
		tag_rank(const int *);

	int out_v = 0;
	int lbl = test_labels_and_semis(&out_v);
	int prec = test_break_precedence(5);
	int mx = pick_max(12, 25);

	int arr[4] = {};
	for (int i = 0; i < 4; i++) {
		arr[i] = (i == 0) ? 100 : i * i;
	}

	struct DynamicLayout dl = { 1, 2 };
	Wider w = (Wider)dl.header + (Wider)dl.extra + (Wider)(g_origin.x + g_origin.y) - 45;
	TopWord tw = (TopWord)out_v - 15;

	printf(
		"slice1=ok ptr=%d same_addr=%d wider=%zu word=%d tags=%d labels=%d prec=%d max=%d arr=%d,%d,%d,%d\n",
		*p1 + (int)w + (int)tw,
		same_addr,
		sizeof(Wider),
		g_word_size,
		rank,
		lbl,
		prec,
		mx,
		arr[0], arr[1], arr[2], arr[3]
	);
	return 0;
}
