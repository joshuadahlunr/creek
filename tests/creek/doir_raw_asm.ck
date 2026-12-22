// expect: asm_sq=49 asm_mul=54 raw_i=30 raw_f=6.25
// hdet: true
#include <stdio.h>

namespace x64 = doir::x64;
namespace reg = doir::machine;
namespace asm_ = doir::compiler::assembler;

unsigned long asm_square(unsigned long x) {
	register const unsigned long acc = x;
	asm_::pin_register(unsigned long, acc, reg::rdi);
	x64::imul_gpr(reg::rdi, reg::rdi, reg::rdi);
	return acc;
}

unsigned long asm_mul(unsigned long a, unsigned long b) {
	register const unsigned long left = a;
	register const unsigned long right = b;
	asm_::pin_register(unsigned long, left, reg::rdi);
	asm_::pin_register(unsigned long, right, reg::rsi);
	x64::imul_gpr(reg::rdi, reg::rdi, reg::rsi);
	return left;
}

int main(void) {
	unsigned long sq = asm_square(7);
	unsigned long mp = asm_mul(6, 9);
	int ri = doir::std::integer::add(12, 18);
	double rf = doir::std::float::add(2.5, 3.75);
	printf("asm_sq=%lu asm_mul=%lu raw_i=%d raw_f=%.2f\n", sq, mp, ri, rf);
	return 0;
}
