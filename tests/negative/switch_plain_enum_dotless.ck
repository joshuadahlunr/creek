// error: `enum` pattern in `=>` `switch` requires a leading `.`
enum Color { RED, GREEN, BLUE };

int main(void) {
	Color c = RED;
	int r = switch (c) {
		case RED => 1;
		case .GREEN => 2;
		case .BLUE => 3;
	};
	return r;
}
