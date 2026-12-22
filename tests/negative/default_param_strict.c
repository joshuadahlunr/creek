// error: syntax
int f(int a, int b = 1) {
	return a + b;
}

int main(void) { return f(1, 2); }
