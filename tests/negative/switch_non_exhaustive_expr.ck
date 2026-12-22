// error: CK-SwitchExhaustive
int score(int x) {
	return switch (x) {
		case 0 => 10;
		case 1 => 20;
	};
}

int main(void) { return score(0); }
