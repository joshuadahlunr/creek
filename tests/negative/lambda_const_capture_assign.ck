// error: cannot assign to `const` lvalue
int main(void) {
	int x = 10;
	auto f = [const x](int y) { x = y; return x; };
	return f(5);
}
