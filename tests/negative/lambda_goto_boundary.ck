// error: CK-LambdaEscape
int main(void) {
	auto f = [] { goto done; };
	f();
done:
	return 0;
}
