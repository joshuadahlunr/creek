// error: const
int main(void) {
	int arr[3] = { 1, 2, 3 }
	const int[] cs = arr
	for (mutable auto *p : cs) {
		*p = 1
	}
	return 0
}
