// error: CK-SwitchMix
int main(void) {
	int x = 1;
	switch (x) {
		case 0 => x = 2;
		case 1:
			x = 3;
			break;
	}
	return x;
}
