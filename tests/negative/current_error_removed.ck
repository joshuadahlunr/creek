// error: undeclared identifier
creek::Result(int, int) fail_it(void) { return .Error(7); }

int main(void) {
	int x = fail_it() or { return creek::current_error(); };
	return x;
}
