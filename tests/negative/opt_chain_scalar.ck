// error: requires `creek::Option`, `creek::Result`, or a pointer
struct Box { int x; };

int main(void) {
	Box b = { 1 };
	auto y = b?.x;
	(void) y;
	return 0;
}
