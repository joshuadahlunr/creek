// error: pointer
struct Base {
	int x;
};

struct Proxy {
	using Base *inner;
};

int main(void) {
	return 0;
}
