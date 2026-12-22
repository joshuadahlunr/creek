// error: CK-SwitchBreak
int main(void) {
	for (int i = 0; i < 4; ++i) {
		switch (i) {
			case 2 => break;
			default => {}
		}
	}
	return 0;
}
