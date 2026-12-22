// error: requires a return-value predicate
int bad_else_error_defer(int x) {
	error defer (auto rc) if (rc < 0) { (void)x; } else { (void)x; }
	return x;
}
int main(void) { return bad_else_error_defer(1); }
