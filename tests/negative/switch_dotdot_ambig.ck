// error: ambiguous range
int main(void) {
	int x = 3;
	return switch (x) {
		case 0..5 => 1;
		default => 0;
	};
}
