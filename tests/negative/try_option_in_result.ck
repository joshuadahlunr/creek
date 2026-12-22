// error: ok_or
creek::Result(int, int) f(creek::Option(int) o) {
	int v = o or return;
	return .Ok(v);
}

int main(void) { return 0; }
