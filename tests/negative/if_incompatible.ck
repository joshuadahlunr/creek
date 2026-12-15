// error: incompatible
struct A { int x; }

int main(void) {
	struct A a = { 1 };
	int x = if (1) { a } else { 2 };
	return x;
}
