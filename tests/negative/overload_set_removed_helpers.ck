// error: undeclared identifier `creek::create_overload_set`
int add1(int x) { return x + 1; }
int main(void) {
	auto s = creek::create_overload_set();
	creek::add_overload(s, add1);
	return s(1);
}
