// error: deleting destructor

[[creek::cxx::vtable]]
struct BadVtable {
	const void * const *vptr;

	[[creek::cxx::destructor, creek::cxx::virtual(0)]]
	void destroy(Self *self) {}

	[[creek::cxx::virtual(1)]]
	int collides(const Self *self) { return 1; }
};

int main(void) {
	return 0;
}
