// error: const
int main(void) {
	int arr[3] = { 1, 2, 3 }
	const int[] cs = arr
	int[] ms = cs
	return ms[0]
}
