namespace cxx = creek::cxx;

export namespace unwind_demo {
	[[cxx::noexcept]]
	void cpp_log(int tag);

	void cpp_maybe_throw(int mode, int step);

	struct CppGuard {
		int id;

		[[cxx::constructor, cxx::noexcept]]
		void init(Self *self, int id);

		[[cxx::destructor, cxx::noexcept]]
		void destroy(Self *self);
	};

	void middle_throw(int mode) {
		cpp_maybe_throw(mode, 6);
	}

	int run_scoped(int mode, void (*cb)(int, int)) {
		CppGuard g1;
		g1->init(11);
		defer g1->destroy();

		cpp_maybe_throw(mode, 1);

		{
			CppGuard g2;
			g2->init(22);
			defer g2->destroy();
			cpp_maybe_throw(mode, 2);

			defer cpp_log(33);
			cpp_maybe_throw(mode, 3);
		}

		cpp_maybe_throw(mode, 4);

		for (int i = 0; i < 2; ++i) {
			CppGuard gl;
			gl->init(40 + i);
			defer gl->destroy();
			cpp_maybe_throw(mode, 50 + i);
		}

		middle_throw(mode);
		cb(mode, 7);
		return 66;
	}

	int run_noexcept_only(int x) {
		CppGuard gn;
		gn->init(7);
		defer gn->destroy();
		cpp_log(8);
		return x + 5;
	}
}
