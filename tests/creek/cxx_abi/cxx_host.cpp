#include <cstdio>

namespace math {
	extern int counter;
	int add(int a, int b);

	namespace inner {
		int sub(int a, int b);
	}

	struct Vec2 {
		double x;
		double y;
		double norm2() const;
		void scale(double factor);
	};

	double dot(const Vec2 *a, const Vec2 *b);

	class Box {
	public:
		int value;
		int get() const;
	};

	int box_sum(const Box *a, const Box *b);

	template <typename T>
	T pick(T a, T b);

	template <int N>
	int add_n(int x);
}

extern "C" {
	int plain_c_api(int x);
	int custom_creek_symbol(int x);
}

int main() {
	int r_add = math::add(19, 23);
	int r_sub = math::inner::sub(50, 8);
	math::counter += 1;
	int r_cnt = math::counter;

	math::Vec2 v{3.0, 4.0};
	double n1 = v.norm2();
	v.scale(2.0);
	double n2 = v.norm2();
	math::Vec2 u{1.0, 2.0};
	double d = math::dot(&v, &u);

	math::Box b1{17};
	math::Box b2{25};
	int bg = b1.get();
	int bs = math::box_sum(&b1, &b2);

	int pi = math::pick<int>(7, 19);
	double pd = math::pick<double>(1.5, 4.5);
	int an = math::add_n<5>(37);

	int pc = plain_c_api(14);
	int rc = custom_creek_symbol(23);

	std::printf("%d %d %d %.0f %.0f %.0f %d %d %d %.1f %d %d %d\n",
		r_add, r_sub, r_cnt, n1, n2, d, bg, bs, pi, pd, an, pc, rc);
	return 0;
}
