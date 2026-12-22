#include <stdio.h>
#include "using_defs.hk"

void HdrPos::shift(HdrPos *self, int dx, int dy) {
	self->x += dx;
	self->y += dy;
}

int main(void) {
	HdrActor a = { .x = 3, .y = 4, .hp = 100 };
	a->shift(2, 5);
	HdrActor::Coord total = a.x + a.y;
	printf("hdr_using=%d,%d,%d,%d,%d\n", a.x, a.y, a.hp, HdrActor::AXES, total);
	return 0;
}
