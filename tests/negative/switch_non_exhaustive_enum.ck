// error: CK-SwitchExhaustive
enum Color {
	RED = 0,
	GREEN = 1,
	BLUE = 2,
};

int score(Color c) {
	return switch (c) {
		case .RED   => 1;
		case .GREEN => 2;
	};
}

int main(void) { return score(RED); }
