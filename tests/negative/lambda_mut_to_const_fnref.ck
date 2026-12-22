// error: cannot bind mutating lambda to `const` `creek::FunctionReference`
int call_const(creek::FunctionReference(int(int) const) cb, int v) { return cb(v); }
int main(void) {
	auto f = [n = 0](int x) { n += x; return n; };
	return call_const(f, 1);
}
