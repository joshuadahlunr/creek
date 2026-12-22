struct Handle {
	int fd;
	[[creek::cxx::destructor]]
	void destroy(Self *self) {
		self->fd = -1;
	}
};

Handle make_handle(void) {
	Handle h = { 9 };
	return h;
}

int main(void) {
	int x = make_handle().fd;
	return x == 9 ? 0 : 1;
}
