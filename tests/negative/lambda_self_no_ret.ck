// error: self-named
int main(void) {
	auto f = [] self(int n) { return n <= 1 ? n : self(n - 1); };
	return f(3);
}
