// error: CK-LambdaEscape
creek::FunctionReference(int(int) const) bad_temp_fnref(int x) {
	return [x](int y) { return x + y; };
}

int main(void) {
	auto r = bad_temp_fnref(1);
	return r(2);
}
