// error: Result
creek::Option(int) opt_fn(void) {
	error defer (auto e) { (void)e; }
	return .None;
}

int main(void) {
	return opt_fn() or 0;
}
