// error: const
int main(void) {
	int arr[3] = { 1, 2, 3 }
	const int[] s = arr
	s[0] = 9
	return 0
}
