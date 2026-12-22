// error: syntax error
enum union Shape {
	Point,
	Circle(int r)
};
int main(void) { return 0; }
