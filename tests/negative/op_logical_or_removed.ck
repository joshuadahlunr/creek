// error: syntax error
struct Flag {
	int v;
	bool operator||(const Self *self, Flag o) { return self->v || o.v; }
};

int main(void) {
	return 0;
}
