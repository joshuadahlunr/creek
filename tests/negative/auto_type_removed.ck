// error: `auto type` parameters are not supported
T id(auto type T, T x) {
	return x;
}
int main(void) {
	return id(1);
}
