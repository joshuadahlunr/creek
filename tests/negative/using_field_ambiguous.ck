// error: CK-UsingField
struct A { int x; };
struct B { int x; };
struct C {
	using A a;
	using B b;
};

int main(void) {
	C c = { { 1 }, { 2 } };
	return c.x;
}
