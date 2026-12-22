namespace cxx = creek::cxx;

export inline int shared_inline_add(int a, int b) {
	return a + b + 1;
}

export namespace p3test {
	extern int g_poly_dtor_count;

	[[cxx::template]]
	constexpr type Box(constexpr type T) {
		return struct {
			T val;

			T get(const Self *self) { return self->val; }
		};
	}

	int tu2_use_box(const Box(int) * [[cxx::reference]] b) {
		return b->get() + shared_inline_add(10, 20);
	}

	[[cxx::vtable]]
	struct PolyBase {
		const void * const *vptr;
		int tag;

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

	int tu2_score(const PolyBase *p) {
		return p->score();
	}
}
