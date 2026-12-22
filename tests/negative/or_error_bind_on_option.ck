// error: only valid on `creek::Result
int main(void) {
	creek::Option(int) o = .None;
	int x = o or (auto e) return 0;
	return x;
}
