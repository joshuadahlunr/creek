// error: requires `->`
struct Counter {
	int n;
	void inc(Self *self) { self->n += 1; }
};

int main(void) {
	Counter c = { .n = 0 };
	c.inc();
	return c.n;
}
