struct Handle {
	int fd;
	[[creek::cxx::destructor]]
	void destroy(Self *self) {
		self->fd = -1;
	}
};

int main(void) {
	Handle a = { 1 };
	defer a->destroy();
	Handle b = a;
	defer b->destroy();
	b = a;
	return 0;
}
