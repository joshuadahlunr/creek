// error: CK-DeferJump
int main(void) {
	int x = 0;
	goto skipped;
	defer { x = 1; }
skipped:
	return x;
}
