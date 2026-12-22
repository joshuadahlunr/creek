// error: member access requires a struct or union
struct Box {
	int v;
	int get(const Self *self) { return self->v; }
};
int main(void) {
	Box b = { 1 };
	Box *p = &b;
	return p.get();
}
