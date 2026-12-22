// error: `[=]` default by-value capture is removed in Creek
int main(void) {
	static int counter = 7;
	auto f = [=](int x) { return counter + x; };
	return f(1);
}
