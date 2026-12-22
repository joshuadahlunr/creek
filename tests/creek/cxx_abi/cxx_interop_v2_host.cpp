#include <cstdio>

namespace interop {
	extern int g_live_count;
	extern int g_ctor_count;
	extern int g_copy_count;
	extern int g_move_count;
	extern int g_dtor_count;

	int pick_ref(int &x);
	int pick_ref(const int &x);
	int pick_ref(int &&x);
	int &at_slot(int *arr, int index);

	struct RefBox {
		int value;
		int tag() &;
		int tag() const &;
		int tag() &&;
		int tag() const &&;
	};

	struct TrackedBuf {
		int *ptr;
		int val;
		TrackedBuf(int v);
		TrackedBuf(const TrackedBuf &other);
		TrackedBuf(TrackedBuf &&other);
		~TrackedBuf() noexcept;
	};

	TrackedBuf make_buf(int v);
	int consume_buf(TrackedBuf b);

	TrackedBuf cpp_make_buf(int v) {
		return TrackedBuf(v + 5);
	}

	int cpp_consume_buf(TrackedBuf b) {
		return b.val * 2;
	}

	int roundtrip_cpp_buf(int v);

	template <typename T, int N>
	struct FixedVec {
		T data[N];
		int count() const;
	};

	int sum_vec4(const FixedVec<int, 4> &v);

	struct Shape {
		int base;
		Shape(int b);
		virtual int area() const;
		virtual int bonus(int k) const;
	};

	int eval_shape(const Shape *s, int k);
	int creek_internal_checks() noexcept;
}

struct Rect : interop::Shape {
	int h;
	Rect(int b, int hh) : interop::Shape(b), h(hh) {}
	int area() const override { return base * h; }
	int bonus(int k) const override { return base + h + k; }
};

int main() {
	int a = 4;
	const int ca = 9;
	int moved = 11;
	int p1 = interop::pick_ref(a);
	int p2 = interop::pick_ref(ca);
	int p3 = interop::pick_ref(static_cast<int &&>(moved));
	int arr[3] = { 10, 20, 30 };
	interop::at_slot(arr, 2) = 77;

	interop::RefBox rb{ 100 };
	const interop::RefBox crb{ 200 };
	int q1 = rb.tag();
	int q2 = crb.tag();
	int q3 = static_cast<interop::RefBox &&>(rb).tag();
	int q4 = static_cast<const interop::RefBox &&>(crb).tag();

	int buf_sum = 0;
	{
		interop::TrackedBuf b1(7);
		interop::TrackedBuf b2(b1);
		interop::TrackedBuf b3(static_cast<interop::TrackedBuf &&>(b1));
		interop::TrackedBuf b4 = interop::make_buf(13);
		int c1 = interop::consume_buf(b2);
		int rt = interop::roundtrip_cpp_buf(20);
		buf_sum = b2.val + b3.val + b4.val + c1 + rt + b1.val;
	}

	interop::FixedVec<int, 4> fv{{ 10, 20, 30, 40 }};
	int sv = interop::sum_vec4(fv);

	interop::Shape base_shape(7);
	int sh_cpp = base_shape.area() + base_shape.bonus(3);
	int sh_creek = interop::eval_shape(&base_shape, 3);
	Rect rect(6, 5);
	int rc_creek = interop::eval_shape(&rect, 4);

	int internal = interop::creek_internal_checks();

	std::printf(
		"refs=%d,%d,%d,%d,%d,%d qual=%d,%d,%d,%d buf=%d live=%d counts=%d,%d,%d,%d vec=%d shape=%d,%d,%d int=%d\n",
		p1, a, p2, p3, moved, arr[2],
		q1, q2, q3, q4,
		buf_sum, interop::g_live_count,
		interop::g_ctor_count, interop::g_copy_count, interop::g_move_count, interop::g_dtor_count,
		sv, sh_cpp, sh_creek, rc_creek, internal
	);
	return 0;
}
