// exit: 0
// hdet: true
// stdout: 10 3 7 15 25 100 99 42 77 12

#include <stdio.h>

int global_bias = 10;

namespace math {
	int add(int a, int b) { a + b }

	namespace inner {
		int sub(int a, int b) { a - b }
	}
}

// Re-open `math` (`R-Merge`) and define `struct Vec2` + `[[creek::method]]` + `static` helper.
namespace math {
	static int secret_offset(void) { 100 }

	struct Vec2 {
		int x;
		int y;
	}

	[[creek::method(Vec2)]]
	int norm2(const struct Vec2 *self) {
		self->x * self->x + self->y * self->y
	}

	[[creek::method(Vec2)]]
	void scale(struct Vec2 *self, int factor) {
		self->x = self->x * factor;
		self->y = self->y * factor;
	}

	int get_secret(void) { secret_offset() }

	int with_global(int x) { x + ::global_bias }
}

// Distinct namespace with its own `static secret_offset` (no DOIR collision).
namespace other {
	static int secret_offset(void) { 99 }
	int get_secret(void) { secret_offset() }
}

// Real struct field shadows UFCS function of the same name.
struct CallbackHolder {
	int (*run)(int);
}

int run(struct CallbackHolder *h) { (void) h; 0 }
static int real_callback(int x) { x * 2 }

// General UFCS on a scalar receiver + parameterized UFCS.
int add_pair(int a, int b) { a + b }
T pick_max(auto type T, T a, T b) { if (a > b) a else b }

namespace m = math::inner;
using math::add;
using IntPairAlias = struct math::Vec2;

int main(void) {
	int r1 = add(4, 6);
	int r2 = m::sub(10, 7);
	int r3 = math::inner::sub(12, 5);
	int r4 = math::with_global(5);

	IntPairAlias v = { 3, 4 };
	int r5 = v.norm2();
	struct math::Vec2 *vp = &v;
	vp->scale(2);
	int scaled = vp->norm2();

	int r6 = math::get_secret();
	int r7 = other::get_secret();

	struct CallbackHolder cb = { real_callback };
	int r8 = cb.run(21);

	int r9 = 70 .add_pair(7);
	int r10 = 12 .pick_max(5);

	{
		using namespace math::inner;
		int scoped = sub(20, 8);
		if (scoped != 12) return 1;
	}
	if (scaled != 100) return 2;

	printf("%d %d %d %d %d %d %d %d %d %d\n", r1, r2, r3, r4, r5, r6, r7, r8, r9, r10);
	0
}
