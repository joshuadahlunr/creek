// parity: c23
#include <stdio.h>
#include <stddef.h>

#pragma pack(push, 1)
struct Pack1Bits {
	unsigned char lead;
	unsigned int a : 5;
	unsigned int b : 6;
	unsigned int c : 5;
	unsigned short d : 3;
	unsigned int : 0;
	unsigned char tail : 4;
};
struct Pack1Zero {
	unsigned char lead;
	unsigned int a : 3;
	unsigned int : 0;
	unsigned char tail : 4;
};
#pragma pack(pop)

#pragma pack(push, 2)
struct Pack2Bits {
	unsigned char lead;
	unsigned int a : 12;
	unsigned int b : 12;
	unsigned int : 0;
	unsigned short end;
};
struct Pack2Big {
	unsigned char lead;
	unsigned int a : 28;
};
#pragma pack(pop)

struct __attribute__((packed)) AttrPackedBits {
	unsigned char lead;
	unsigned int a : 5;
	unsigned int : 0;
	unsigned char tail : 4;
};

struct NaturalBits {
	unsigned char lead;
	unsigned int a : 5;
	unsigned int b : 6;
	unsigned int c : 5;
};

int main(void) {
	struct Pack1Bits p1 = { .lead = 0xAA, .a = 21, .b = 45, .c = 19, .d = 5, .tail = 11 };
	struct Pack2Bits p2 = { .lead = 7, .a = 1234, .b = 2345, .end = 999 };
	struct NaturalBits nat = { .lead = 3, .a = 9, .b = 17, .c = 13 };
	printf("sz=%zu,%zu,%zu,%zu,%zu,%zu al=%zu,%zu,%zu,%zu p1=%u,%u,%u,%u,%u,%u p2=%u,%u,%u,%u nat=%u,%u,%u,%u\n",
		sizeof(struct Pack1Bits), sizeof(struct Pack1Zero), sizeof(struct Pack2Bits), sizeof(struct Pack2Big),
		sizeof(struct AttrPackedBits), sizeof(struct NaturalBits),
		_Alignof(struct Pack1Bits), _Alignof(struct Pack2Bits), _Alignof(struct AttrPackedBits), _Alignof(struct NaturalBits),
		(unsigned)p1.lead, p1.a, p1.b, p1.c, (unsigned)p1.d, (unsigned)p1.tail,
		(unsigned)p2.lead, p2.a, p2.b, (unsigned)p2.end,
		(unsigned)nat.lead, nat.a, nat.b, nat.c);
	return 0;
}
