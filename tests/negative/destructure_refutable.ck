// error: refutable pattern in struct destructuring declaration
struct Point {
	int x;
	int y;
};

int main(void) {
	Point p = { 5, 6 };
	auto { .x = 5, .y } = p;
	return y;
}
