// error: const
struct Transform {
	int x;
	void bump(Self *self) { self->x = self->x + 1; }
};
struct Sprite {
	using Transform xform;
};

int main(void) {
	const Sprite s = { { 5 } };
	s->bump();
	return 0;
}
