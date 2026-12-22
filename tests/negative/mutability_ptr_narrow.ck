// error: cannot implicitly discard
int main(void) {
	const int x = 1;
	int *p = &x;
	return *p;
}
