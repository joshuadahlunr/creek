// error: CK-LoopCollect
int main(void) {
	int arr[4] = for (int i = 0; i < 3; ++i) {
		i
	};
	return arr[0];
}
