// error: syntax error
int main(void) {
	int x = for (int i = 0; i < 3; ++i) {
		if (i == 2) break i;
	} else -1;
	return x;
}
