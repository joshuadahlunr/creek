namespace cxx = creek::cxx;

export inline int shared_inline_add(int a, int b) {
	return a + b + 1;
}

export namespace p3test {
	int g_poly_dtor_count = 0;

	struct Err {
		int code;
	};

	[[cxx::class]]
	struct EmptyCxx {};

	int take_slice(int[] s) { return (int)s.length(); }
	int take_cslice(const int[] s) { return (int)s.length(); }
	int take_opt(creek::Option(int) o) { return o or 0; }
	int take_res(creek::Result(int, Err) r) { return r or 0; }
	int take_fn(creek::FunctionReference(int(int) const) f) { return f(1); }
	int take_mfn(creek::FunctionReference(int(int)) f) { return f(1); }

	[[cxx::template]]
	constexpr type Box(constexpr type T) {
		return struct {
			T val;

			T get(const Self *self) { return self->val; }
		};
	}

	int tu1_use_box(const Box(int) * [[cxx::reference]] b) {
		return b->get() + shared_inline_add(2, 3);
	}

	[[cxx::vtable]]
	struct PolyBase {
		const void * const *vptr;
		int tag;

		[[cxx::constructor]]
		void init(Self *self, int t) {
			self->vptr = creek::cxx::vtable_pointer(PolyBase);
			self->tag = t;
		}

		[[cxx::destructor, cxx::virtual(0), cxx::noexcept]]
		inline void destroy(Self *self) {
			g_poly_dtor_count = g_poly_dtor_count + 1;
			self->tag = -99;
		}

		[[cxx::virtual(2)]]
		inline int score(const Self *self) {
			return self->tag * 10;
		}
	};

	int tu1_score(const PolyBase *p) {
		return p->score();
	}

	struct AssignPair {
		int val;

		Self * [[cxx::reference]] operator=(Self *self, const Self * [[cxx::reference]] other) {
			self->val = other->val + 10;
			return self;
		}

		Self * [[cxx::reference]] operator=(Self *self, Self * [[cxx::rvalue_reference]] other) {
			self->val = other->val + 100;
			other->val = -7;
			return self;
		}
	};

	int creek_assign_check(void) {
		AssignPair a = { 1 };
		AssignPair b = { 5 };
		a = b;
		int s1 = a.val;
		AssignPair c = { 8 };
		a = creek::move(&c);
		return s1 + a.val + c.val;
	}
}
