// error: empty or reversed range
int main(void) {
	int x = switch (3) {
		case 5..=2 => 1;
		default    => 0;
	};
	return x;
}
