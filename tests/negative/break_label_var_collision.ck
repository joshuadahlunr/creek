// error: ambiguous `break` target
int main(void) {
	int outer = 5;
	outer: for (int i = 0; i < 3; i++) {
		if (i == 1) break outer;
	}
	return outer;
}
