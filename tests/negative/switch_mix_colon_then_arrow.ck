// error: CK-SwitchMix
int main(void) {
	int x = 1;
	switch (x) {
		case 0:
			x = 2;
			break;
		case 1 => 3;
	}
	return x;
}
