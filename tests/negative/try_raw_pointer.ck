// error: pointer_to_option
creek::Option(int) f(const int *p) {
	const int *q = p or return;
	return .Value(*q);
}

int main(void) { return 0; }
