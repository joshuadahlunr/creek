// error: conflicts with struct/union data field
struct Point {
	int x;
	int x(const Self *self) { return self->x; }
};

int main(void) {
	return 0;
}
