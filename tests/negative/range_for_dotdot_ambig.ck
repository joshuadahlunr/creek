// error: ambiguous range
int main(void) {
	int s = 0;
	for (int i : 0..5) s += i;
	return s;
}
