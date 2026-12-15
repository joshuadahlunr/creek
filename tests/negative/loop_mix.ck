// error: CK-LoopMix
int main(void) {
	int *arr = for (int i = 0; i < 4; ++i) {
		if (i == 2) break 99;
		i * i
	};
	return 0;
}
