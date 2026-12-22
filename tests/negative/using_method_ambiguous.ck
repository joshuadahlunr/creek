// error: CK-UsingField
struct A { int ping(const Self *self) { return 1; } };
struct B { int ping(const Self *self) { return 2; } };
struct C {
	using A a;
	using B b;
};

int main(void) {
	C c = { {}, {} };
	return c.ping();
}
