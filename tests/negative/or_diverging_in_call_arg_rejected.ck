// error: diverging `or`
int add(int a, int b) { return a + b; }

int main(void) {
	creek::Option(int) o = .Value(1);
	return add(o or return 0, 2);
}
