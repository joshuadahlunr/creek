// error: syntax error
struct Swiz {
	int x;
	int operator.(const Self *self, constexpr char[] name) {
		(void)name;
		return self->x;
	}
};

int main(void) {
	return 0;
}
