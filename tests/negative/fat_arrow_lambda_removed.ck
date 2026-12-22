// error: syntax error
int main(void) {
	auto f = [](int x) => x + 1;
	return f(1);
}
