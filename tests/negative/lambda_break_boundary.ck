// error: CK-LambdaEscape
int main(void) {
	for (int i = 0; i < 3; ++i) {
		auto f = [] { break; };
		f();
	}
	return 0;
}
