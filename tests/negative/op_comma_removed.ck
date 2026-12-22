// error: syntax error
struct Flag {
	int v;
	int operator,(const Self *self, int x) { return self->v + x; }
};

int main(void) {
	return 0;
}
