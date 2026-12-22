// error: syntax error
int main(void) {
	int x = ([](int n) { return n + 1; })(5);
	return x;
}
