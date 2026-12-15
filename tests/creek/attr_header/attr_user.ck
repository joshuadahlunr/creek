#include <stdio.h>
#include "attr_defs.hk"

[[attrlib::tagged]]
struct Widget {
	[[attrlib::bounds(.lo = 10, .hi = 25)]] int width;
}

static_assert(doir::std::attributes::has(Widget, attrlib::tagged));
static_assert(doir::std::attributes::get(Widget.width, attrlib::bounds).hi == 25);

int main(void) {
	int ok = doir::std::attributes::has(Widget, attrlib::tagged) ? 1 : 0;
	int lo = doir::std::attributes::get(Widget.width, attrlib::bounds).lo;
	int hi = doir::std::attributes::get(Widget.width, attrlib::bounds).hi;
	printf("hdr_attr=%d,%d,%d\n", ok, lo, hi);
	0
}
