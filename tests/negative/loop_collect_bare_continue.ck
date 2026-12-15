// error: CK-LoopCollect
int main(void) {
	int *arr = for (int i = 0; i < 4; ++i) {
		if (i == 1) continue;
		i * 2
	};
	return 0;
}
