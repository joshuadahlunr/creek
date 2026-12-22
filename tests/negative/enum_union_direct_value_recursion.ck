// error: incomplete or recursive value type
enum union Bad {
	Wrap(Bad);
	Empty;
};

int main(void) {
	return 0;
}
