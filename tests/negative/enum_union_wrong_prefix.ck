// error: unknown variant name in `enum union` pattern
enum union A { Foo(int); Bar; };
enum union B { Foo(int); Baz; };

int main(void) {
	A a = .Foo(1);
	return switch (a) {
		case B::Foo(x) => x;
		default => 0;
	};
}
