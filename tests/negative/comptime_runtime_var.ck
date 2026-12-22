// error: runtime variable

int main(void) {
	int x = 5;
	int y = constexpr { return x + 1; };
	return y;
}
