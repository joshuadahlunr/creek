// error: variably modified
int main(void) {
	int n = 4;
	goto skip;
	int a[n];
skip:
	return n;
}
