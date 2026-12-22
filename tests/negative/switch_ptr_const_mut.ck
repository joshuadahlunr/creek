// error: cannot assign to `const` lvalue
enum union Box {
	Val(int x);
	Empty;
};

int main(void) {
	const Box b = Box::Val(5);
	switch (b) {
		case .Val(*p) => *p += 1;
		case .Empty => {}
	}
	return 0;
}
