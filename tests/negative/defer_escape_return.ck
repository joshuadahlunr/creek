// error: CK-DeferEscape
int main(void) {
	defer { return 1; }
	return 0;
}
