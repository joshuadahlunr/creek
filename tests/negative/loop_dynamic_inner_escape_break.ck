// error: CK-LoopEscape
int main(void) {
	outer: for (int r = 0; r < 3; ++r) {
		int *arr = for (int c = 0; c < 4; ++c) {
			for (int k = 0; k < 2; ++k) {
				if (k == 1) break outer:;
			}
			c
		};
		creek::free_loop_result(arr);
	}
	return 0;
}
