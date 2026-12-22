// error: upper bound
int main(void) {
	int arr[3] = { 1, 2, 3 };
	int *p = arr;
	int[] s = p[1..];
	return (int)s.length();
}
