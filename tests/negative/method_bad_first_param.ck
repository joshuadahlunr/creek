// error: TYPE *
// dialect: creek

struct Point {
	int x;
}

[[creek::method(Point)]]
int bad_self(int not_a_pointer) {
	not_a_pointer
}

int main(void) { 0 }
