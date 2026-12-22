// error: copy_constructor
// dialect: creek

struct Bad {
	int x;
	[[creek::cxx::copy_constructor]]
	void copy(Self *self, int not_a_ref) {
		self->x = not_a_ref;
	}
};

int main(void) {
	return 0;
}
