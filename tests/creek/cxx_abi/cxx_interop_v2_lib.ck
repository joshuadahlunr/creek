namespace cxx = creek::cxx;

#if !__has_c_attribute(creek::cxx::class) || !__has_c_attribute(creek::cxx::reference) || !__has_c_attribute(creek::cxx::rvalue_reference)
#error missing creek::cxx basic attributes
#endif
#if !__has_c_attribute(creek::cxx::constructor) || !__has_c_attribute(creek::cxx::copy_constructor) || !__has_c_attribute(creek::cxx::move_constructor) || !__has_c_attribute(creek::cxx::destructor)
#error missing creek::cxx special member attributes
#endif
#if !__has_c_attribute(creek::cxx::non_trivial) || !__has_c_attribute(creek::cxx::template) || !__has_c_attribute(creek::cxx::virtual) || !__has_c_attribute(creek::cxx::vtable) || !__has_c_attribute(creek::cxx::noexcept)
#error missing creek::cxx template/vtable/noexcept attributes
#endif

export namespace interop {
	int g_live_count = 0;
	int g_ctor_count = 0;
	int g_copy_count = 0;
	int g_move_count = 0;
	int g_dtor_count = 0;

	int pick_ref(int * [[cxx::reference]] x) {
		*x = *x + 1;
		return 10 + *x;
	}

	int pick_ref(const int * [[cxx::reference]] x) {
		return 20 + *x;
	}

	int pick_ref(int * [[cxx::rvalue_reference]] x) {
		int v = *x;
		*x = 0;
		return 30 + v;
	}

	int * [[cxx::reference]] at_slot(int *arr, int index) {
		return &arr[index];
	}

	struct RefBox {
		int value;

		int tag(Self * [[cxx::reference]] self) { return self->value + 1; }
		int tag(const Self * [[cxx::reference]] self) { return self->value + 2; }
		int tag(Self * [[cxx::rvalue_reference]] self) { return self->value + 3; }
		int tag(const Self * [[cxx::rvalue_reference]] self) { return self->value + 4; }
	};

	struct TrackedBuf {
		int *ptr;
		int val;

		[[cxx::constructor]]
		void init(Self *self, int v) {
			self->ptr = nullptr;
			self->val = v;
			g_ctor_count = g_ctor_count + 1;
			g_live_count = g_live_count + 1;
		}

		[[cxx::copy_constructor]]
		void copy_from(Self *self, const Self * [[cxx::reference]] other) {
			self->ptr = other->ptr;
			self->val = other->val + 100;
			g_copy_count = g_copy_count + 1;
			g_live_count = g_live_count + 1;
		}

		[[cxx::move_constructor]]
		void move_from(Self *self, Self * [[cxx::rvalue_reference]] other) {
			self->ptr = other->ptr;
			self->val = other->val + 1000;
			other->val = -1;
			g_move_count = g_move_count + 1;
			g_live_count = g_live_count + 1;
		}

		[[cxx::destructor, cxx::noexcept]]
		void destroy(Self *self) {
			self->val = 0;
			g_dtor_count = g_dtor_count + 1;
			g_live_count = g_live_count - 1;
		}
	};

	TrackedBuf make_buf(int v) {
		TrackedBuf out;
		out->init(v);
		return out;
	}

	int consume_buf(TrackedBuf b) {
		return b.val;
	}

	TrackedBuf cpp_make_buf(int v);
	int cpp_consume_buf(TrackedBuf b);

	int roundtrip_cpp_buf(int v) {
		TrackedBuf b = cpp_make_buf(v);
		int saved = b.val;
		int got = cpp_consume_buf(creek::move(&b));
		return got + saved;
	}

	[[cxx::template]]
	constexpr type FixedVec(constexpr type T, constexpr int N) {
		return struct {
			T data[N];

			int count(const Self *self) { return N; }
		};
	}

	int sum_vec4(const FixedVec(int, 4) * [[cxx::reference]] v) {
		int total = 0;
		for (int i = 0; i < 4; ++i)
			total = total + v->data[i];
		return total + v->count();
	}

	[[cxx::vtable]]
	struct Shape {
		const void * const *vptr;
		int base;

		[[cxx::constructor]]
		void init(Self *self, int b) {
			self->vptr = creek::cxx::vtable_pointer(Shape);
			self->base = b;
		}

		[[cxx::virtual(0)]]
		int area(const Self *self) { return self->base * 2; }
		[[cxx::virtual(1)]]
		int bonus(const Self *self, int k) { return self->base + k; }
	};

	int eval_shape(const Shape *s, int k) {
		return s->area() + s->bonus(k);
	}

	[[cxx::noexcept]]
	int creek_internal_checks(void) {
		int x = 5;
		const int cx = 7;
		int r1 = pick_ref(x);
		int r2 = pick_ref(cx);
		int r3 = pick_ref(creek::move(&x));
		int arr[3] = { 1, 2, 3 };
		at_slot(arr, 1) = 42;

		RefBox rb = { 10 };
		const RefBox crb = { 20 };
		int q1 = rb->tag();
		int q2 = crb.tag();
		int q3 = creek::move(&rb)->tag();

		FixedVec(int, 4) fv = { { 1, 2, 3, 4 } };
		int sv = sum_vec4(fv);

		return r1 + r2 + r3 + arr[1] + x + q1 + q2 + q3 + sv;
	}
}
