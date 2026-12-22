// error: CK-LambdaEscape
int main(void) {
	auto bad_ref = [](int x) {
		int local = x + 1;
		return [&local](int y) { return local + y; };
	};
	auto f = bad_ref(1);
	return f(2);
}
