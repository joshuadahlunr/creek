// error: compile-time string
int bad(constexpr char[] s) {
	return (int) creek::length(s);
}
int main(void) {
	const char *p = "hi";
	return bad(p);
}
