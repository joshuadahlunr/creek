#include <stdio.h>
#include "attr_defs.hk"

[[attrlib::tagged]]
struct Widget {
	[[attrlib::bounds(.lo = 10, .hi = 25)]] int width;
};

static_assert(creek::has_attribute(Widget, attrlib::tagged));
static_assert(creek::get_attribute(Widget::width, attrlib::bounds).hi == 25);

int main(void) {
	int ok = creek::has_attribute(Widget, attrlib::tagged) ? 1 : 0;
	int lo = creek::get_attribute(Widget::width, attrlib::bounds).lo;
	int hi = creek::get_attribute(Widget::width, attrlib::bounds).hi;
	printf("hdr_attr=%d,%d,%d\n", ok, lo, hi);
	return 0;
}
