// error: CK-DeferJump
int main(void) {
	int x = 0;
	switch (1) {
	case 0:
		defer { x = 1; }
		break;
	case 1:
		break;
	}
	return x;
}
