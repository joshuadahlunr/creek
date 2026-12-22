// expect: sizes=2,8,1,2,0,1,1 tags=-1,300 assign=25,1125,-1

#include <stdio.h>
#include <stdint.h>

enum union Tiny {
	Empty;
	Byte(uint8_t v);
};

enum union ExplicitU32 : uint32_t {
	Empty;
	Byte(uint8_t v);
};

enum union SignedTag {
	Neg = -1;
	Zero = 0;
	Pos = 1;
};

enum union WideTag {
	Lo = 0;
	Hi = 300;
};

struct PlainEmpty {};

[[creek::cxx::class]]
struct CxxEmpty {};

[[creek::cxx::non_trivial]]
struct CxxNtEmpty {};

static_assert(sizeof(Tiny) == 2);
static_assert(sizeof(ExplicitU32) == 8);
static_assert(sizeof(SignedTag) == 1);
static_assert(sizeof(WideTag) == 2);
static_assert(sizeof(PlainEmpty) == 0);
static_assert(sizeof(CxxEmpty) == 1);
static_assert(sizeof(CxxNtEmpty) == 1);

struct AssignBox {
	int value;

	Self * [[creek::cxx::reference]] operator=(Self *self, const Self * [[creek::cxx::reference]] other) {
		self->value = other->value + 5;
		return self;
	}

	Self * [[creek::cxx::reference]] operator=(Self *self, Self * [[creek::cxx::rvalue_reference]] other) {
		self->value = other->value + 1000;
		other->value = -1;
		return self;
	}
};

int main(void) {
	SignedTag s = .Neg;
	int sv = switch (s) {
		case .Neg => -1;
		case .Zero => 0;
		case .Pos => 1;
	};
	WideTag w = .Hi;
	int wv = switch (w) {
		case .Lo => 0;
		case .Hi => 300;
	};

	AssignBox a = { 10 };
	AssignBox b = { 20 };
	a = b;
	int after_copy = a.value;
	AssignBox c = { 125 };
	a = creek::move(&c);
	int after_move = a.value;

	printf(
		"sizes=%zu,%zu,%zu,%zu,%zu,%zu,%zu tags=%d,%d assign=%d,%d,%d\n",
		sizeof(Tiny), sizeof(ExplicitU32), sizeof(SignedTag), sizeof(WideTag),
		sizeof(PlainEmpty), sizeof(CxxEmpty), sizeof(CxxNtEmpty),
		sv, wv, after_copy, after_move, c.value
	);
	return 0;
}
