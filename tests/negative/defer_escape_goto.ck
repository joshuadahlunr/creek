// error: CK-DeferEscape
int main(void) {
	{
		defer { goto out; }
	}
out:
	return 0;
}
