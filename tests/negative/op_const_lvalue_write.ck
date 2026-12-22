// error: cannot assign to `const` lvalue
struct ReadOnlyArr {
	int data[2];
	[[creek::lvalue]] const int *operator[](const Self *self, int i) { return &self->data[i]; }
};

int main(void) {
	const ReadOnlyArr a = { { 1, 2 } };
	a[0] = 9;
	return 0;
}
