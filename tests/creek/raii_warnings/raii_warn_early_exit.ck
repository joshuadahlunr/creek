struct Handle {
	int fd;
	[[creek::cxx::destructor]]
	void destroy(Self *self) {
		self->fd = -1;
	}
};

int leak_early_exit(int err) {
	Handle h = { 7 };
	if (err) return -1;
	h->destroy();
	return 0;
}

int main(void) {
	return leak_early_exit(0);
}
