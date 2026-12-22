// error: CK-LambdaEscape
creek::FunctionReference(int(int) const) bad_local_fnref(int x) {
	auto f = [x](int y) { return x + y; };
	creek::FunctionReference(int(int) const) r = f;
	return r;
}

int main(void) {
	auto r = bad_local_fnref(1);
	return r(2);
}
