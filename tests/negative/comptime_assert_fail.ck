// error: bad comptime assert
int main(void) {
	constexpr {
		creek::assert(1 == 2, "bad comptime assert");
	}
	return 0;
}
