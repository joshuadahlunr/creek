// error: to_option
creek::Option(int) f(creek::Result(int, int) r) {
	int v = r or return;
	return .Value(v);
}

int main(void) { return 0; }
