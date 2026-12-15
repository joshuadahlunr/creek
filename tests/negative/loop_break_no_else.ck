// error: CK-LoopBreak
int main(void) {
	int x = for (int i = 0; i < 4; ++i) {
		if (i == 2) break 42;
	};
	return x;
}
