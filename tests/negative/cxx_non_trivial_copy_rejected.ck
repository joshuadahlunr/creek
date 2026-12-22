// error: non_trivial

struct Buf {
	int x;

	[[creek::cxx::destructor]]
	void destroy(Self *self) {
		self->x = 0;
	}
};

void consume(Buf b) {}

int main(void) {
	Buf b = { 1 };
	consume(b);
	return 0;
}
