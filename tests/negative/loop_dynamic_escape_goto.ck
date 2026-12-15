// error: CK-LoopEscape
int main(void) {
	int *arr = for (int c = 0; c < 4; ++c) {
		if (c == 2) goto escaped;
		c
	};
	creek::free_loop_result(arr);
escaped:
	return 0;
}
