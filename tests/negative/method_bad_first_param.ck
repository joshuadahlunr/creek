// error: TYPE *
// dialect: creek

struct Point {
	int x;
};

[[creek::cxx::method(Point)]]
int bad_self(int not_a_pointer) {
	return not_a_pointer;
}

int main(void) { return 0; }
