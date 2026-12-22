// error: destructor
// dialect: creek

struct Bad {
	int x;
	[[creek::cxx::destructor]]
	void destroy(Self *self, int extra) {
		self->x = extra;
	}
};

int main(void) {
	return 0;
}
