// error: incomplete or recursive value type
struct Bad {
	struct Bad self;
};

int main(void) {
	return 0;
}
