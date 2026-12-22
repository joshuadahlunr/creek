// error: OR pattern
int main(void) {
	int x = switch (3) {
		case 1 | bound => 2;
		default        => 0;
	};
	return x;
}
