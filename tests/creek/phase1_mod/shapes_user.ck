#include <stdio.h>
#include "shapes_hdr.hk"
import "shapes_mod.ck";
using shapes_mod::ModShape;
using shapes_mod::mod_area;

int sum_int_slice(IntSlice s) {
	int total = 0;
	for (auto v : s) total += v;
	return total;
}

int token_score(HdrToken t) {
	return switch (t) {
		case .Eof => 0;
		case .Num(v) => v;
		case .Span { .start = s, .length = l } => s + l;
	};
}

int main(void) {
	ModShape ms = ModShape::Box { .w = 4, .h = 5 };
	ModShape md = .Dot(7);
	HdrToken ht1 = HdrToken::Num(9);
	HdrToken ht2 = .Span { .start = 10, .length = 3 };
	int vals[3] = { 2, 4, 6 };
	IntSlice sl = vals;
	printf("mod=%d,%d hdr=%d,%d slice=%d\n",
		mod_area(ms), mod_area(md),
		token_score(ht1), token_score(ht2),
		sum_int_slice(sl));
	return 0;
}
