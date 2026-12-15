int creek_add(int a, int b) {
	return a + b;
}

int creek_fact(int n) {
	int out = 1;
	while (n > 1) {
		out *= n;
		--n;
	}
	return out;
}
