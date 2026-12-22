// error: value-yielding range
int main(void) {
	int a[3] = { 1, 2, 3 };
	for (auto *p : creek::reverse(a)) *p += 1;
	return a[0];
}
