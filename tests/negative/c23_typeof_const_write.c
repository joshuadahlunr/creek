// error: const
int main(void) {
	const int a = 1;
	typeof(a) b = 2;
	b = 3;
	return b;
}
