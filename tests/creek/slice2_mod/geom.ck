import "common.ck";

export struct Point {
	int x = 3;
	int y = 4;

	int sum(const Self *self) { return self->x + self->y; }
	static int priv_helper(void) { return 0; }
};

export void touch_shared(void) {
	common::bump_shared();
}
