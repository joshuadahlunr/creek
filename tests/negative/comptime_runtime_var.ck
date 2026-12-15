// error: runtime variable

int main(void) {
	int x = 5;
	int y = comptime { x + 1 };
	return y;
}
