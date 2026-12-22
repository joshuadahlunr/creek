// error: incompatible error types
struct ErrA { int a; };
struct ErrB { int b; };

creek::Result(int, ErrB) step_b(int x) { return .Error((ErrB){ .b = x }); }

int main(void) {
	creek::Result(int, ErrA) start = .Ok(1);
	auto bad = start?.step_b();
	(void) bad;
	return 0;
}
