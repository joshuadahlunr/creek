namespace interop {
	int pick_ref(int &x) { return x; }
	int pick_ref(const int &x) { return x; }
	int pick_ref(int &&x) { return x; }
	int &at_slot(int *arr, int index) { return arr[index]; }

	struct RefBox {
		int value;
		int tag() & { return value + 1; }
		int tag() const & { return value + 2; }
		int tag() && { return value + 3; }
		int tag() const && { return value + 4; }
	};

	struct TrackedBuf {
		int *ptr;
		int val;
		TrackedBuf(int v) : ptr(nullptr), val(v) {}
		TrackedBuf(const TrackedBuf &o) : ptr(o.ptr), val(o.val) {}
		TrackedBuf(TrackedBuf &&o) : ptr(o.ptr), val(o.val) {}
		~TrackedBuf() noexcept { val = 0; }
	};

	TrackedBuf make_buf(int v) { return TrackedBuf(v); }
	int consume_buf(TrackedBuf b) { return b.val; }

	template <typename T, int N>
	struct FixedVec {
		T data[N];
		int count() const { return N; }
	};

	int sum_vec4(const FixedVec<int, 4> &v) { return v.data[0] + v.count(); }

	struct Shape {
		int base;
		Shape(int b) : base(b) {}
		virtual int area() const { return base * 2; }
		virtual int bonus(int k) const { return base + k; }
	};

	int eval_shape(const Shape *s, int k) { return s->area() + s->bonus(k); }
}

void force_emit_refs() {
	interop::RefBox rb{ 1 };
	const interop::RefBox crb{ 2 };
	(void) rb.tag();
	(void) crb.tag();
	(void) static_cast<interop::RefBox &&>(rb).tag();
	(void) static_cast<const interop::RefBox &&>(crb).tag();
	interop::TrackedBuf b1(1);
	interop::TrackedBuf b2(b1);
	interop::TrackedBuf b3(static_cast<interop::TrackedBuf &&>(b1));
	interop::Shape s(3);
	(void) s.area();
	(void) s.bonus(1);
}
