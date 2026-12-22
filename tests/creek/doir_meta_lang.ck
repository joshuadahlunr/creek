// expect: 32 64 3 19 30 40
// hdet: true
#include <stdio.h>

namespace meta = doir::std::meta;
using doir::std::types::size_bits;

int add3(int a, int b, int c) {
	return a + b + c;
}

language "doir" {
	doir_magic : creek.types.c_int = 19
	doir_triple_t : type = (x: creek.types.c_int) -> creek.types.c_int
	doir_triple : doir_triple_t = {
		three : creek.types.c_int = 3
		three_rt : creek.types.c_int = std.comptime_to_runtime(three)
		out : creek.types.c_int = std.integer.multiply(x, three_rt)
		_ : _ = std.return(out)
	}
}

int bump_twice(int start) {
	int acc = start;
	language "doir" {
		v1 : creek.types.c_int = std.pointers.load(acc)
		d1 : creek.types.c_int = std.integer.add(v1, v1)
		_ : creek.types.c_int = std.pointers.store(acc, d1)
	}
	language "doir" {
		v2 : creek.types.c_int = std.pointers.load(acc)
		d2 : creek.types.c_int = std.integer.add(v2, v2)
		_ : creek.types.c_int = std.pointers.store(acc, d2)
	}
	return acc;
}

int main(void) {
	unsigned long int_bits = size_bits(int);
	unsigned long dbl_align = doir::std::types::align_bits(double);
	unsigned long arity = meta::parameter_count(meta::entity_of(add3));
	int magic = doir_magic;
	int tripled = doir_triple(10);
	int bumped = bump_twice(10);
	printf("%lu %lu %lu %d %d %d\n", int_bits, dbl_align, arity, magic, tripled, bumped);
	return 0;
}
