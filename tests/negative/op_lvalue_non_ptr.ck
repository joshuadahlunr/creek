// error: `[[creek::lvalue]]` requires a pointer return type
struct Arr {
	int data[2];
	[[creek::lvalue]] int operator[](const Self *self, int i) { return self->data[i]; }
};

int main(void) {
	Arr a = { { 1, 2 } };
	return a[0];
}
