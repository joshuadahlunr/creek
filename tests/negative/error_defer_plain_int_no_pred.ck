// error: requires a return-value predicate
int bad_plain_error_defer(int x) {
	error defer { (void)x; }
	return x;
}
int main(void) { return bad_plain_error_defer(1); }
