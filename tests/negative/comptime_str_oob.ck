// error: out of bounds
int bad(constexpr char[] s) {
	return (int) s[5];
}
int main(void) {
	return bad("hi");
}
