// error: cannot escape a `defer` body
creek::Option(int) f(creek::Option(int) o) {
	defer {
		int v = o or return;
		(void) v;
	}
	return .Value(1);
}

int main(void) { return 0; }
