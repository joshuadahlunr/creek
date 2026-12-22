// error: capturing lambda cannot convert to a plain C function pointer
int main(void) {
	int k = 5;
	int (*fp)(int) = [k](int x) { return x + k; };
	return fp(1);
}
