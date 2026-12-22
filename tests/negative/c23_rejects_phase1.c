// error: syntax error
struct P {
	int x;
};

int main(void) {
	struct P p = P{ .x = 1 };
	return p.x;
}
