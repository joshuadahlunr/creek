// error: duplicate
int main(void) {
	int x = 1;
	switch (x) {
		case 1: return 1;
		case 0x100000001ULL: return 2;
		default: return 0;
	}
}
