// error: read-only
struct Counter {
	int n;
	int read(const Self *self) { return self->n; }
};

int main(void) {
	Counter c = { .n = 5 };
	return c->read();
}
