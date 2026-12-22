// error: no such member field
int main(void) {
	int a[2] = { 1, 2 };
	const int[] s = a;
	const int *p = s.pointer;
	return *p;
}
