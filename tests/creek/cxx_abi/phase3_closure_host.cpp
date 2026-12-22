#include <cstdio>
#include <cstring>
#include <typeinfo>

extern "C" int shared_inline_add(int a, int b);

namespace p3test {
	extern int g_poly_dtor_count;

	struct EmptyCxx {};

	template <typename T>
	struct Box {
		T val;
		T get() const;
	};

	int tu1_use_box(const Box<int> &b);
	int tu2_use_box(const Box<int> &b);

	struct PolyBase {
		int tag;
		PolyBase(int t);
		virtual ~PolyBase() noexcept;
		virtual int score() const;
	};

	int tu1_score(const PolyBase *p);
	int tu2_score(const PolyBase *p);

	struct AssignPair {
		int val;
		AssignPair &operator=(const AssignPair &other);
		AssignPair &operator=(AssignPair &&other);
	};

	int creek_assign_check();
}

struct PolyDerived : p3test::PolyBase {
	int extra;
	PolyDerived(int t, int e) : p3test::PolyBase(t), extra(e) {}
	~PolyDerived() noexcept override { extra = 0; }
	int score() const override { return tag * 10 + extra; }
};

int main() {
	static_assert(sizeof(p3test::EmptyCxx) == 1, "C++ empty struct is 1 byte");

	p3test::Box<int> b{ 7 };
	int b1 = p3test::tu1_use_box(b);
	int b2 = p3test::tu2_use_box(b);
	int inl = shared_inline_add(4, 5);

	p3test::PolyBase *base = new p3test::PolyBase(3);
	const char *base_ti = typeid(*base).name();
	int base_has_name = (std::strstr(base_ti, "PolyBase") != nullptr) ? 1 : 0;
	int base_dyn_null = (dynamic_cast<PolyDerived *>(base) == nullptr) ? 1 : 0;
	int s1 = p3test::tu1_score(base);
	int s2 = p3test::tu2_score(base);
	delete base;

	p3test::PolyBase *der = new PolyDerived(4, 9);
	PolyDerived *down = dynamic_cast<PolyDerived *>(der);
	int der_dyn_ok = (down != nullptr && down->extra == 9) ? 1 : 0;
	int s3 = p3test::tu1_score(der);
	delete der;

	p3test::AssignPair p1{ 1 };
	p3test::AssignPair p2{ 20 };
	p1 = p2;
	int cp = p1.val;
	p3test::AssignPair p3{ 30 };
	p1 = static_cast<p3test::AssignPair &&>(p3);
	int mv = p1.val;
	int ck_assign = p3test::creek_assign_check();

	std::printf(
		"box=%d,%d,%d poly=%d,%d,%d rtti=%d,%d,%d dtors=%d assign=%d,%d,%d,%d\n",
		b1, b2, inl,
		s1, s2, s3,
		base_has_name, base_dyn_null, der_dyn_ok,
		p3test::g_poly_dtor_count,
		cp, mv, p3.val, ck_assign
	);
	return 0;
}
