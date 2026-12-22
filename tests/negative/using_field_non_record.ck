// error: embedded value struct or union
struct Bad {
	using int x;
};

int main(void) { return 0; }
