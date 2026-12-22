struct Handle {
	int fd;
	[[creek::cxx::destructor]]
	void destroy(Self *self) {
		self->fd = -1;
	}
};

int leak_simple(void) {
	Handle h = { 7 };
	return h.fd;
}

int main(void) {
	return leak_simple() == 7 ? 0 : 1;
}
