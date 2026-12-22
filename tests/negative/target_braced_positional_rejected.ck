// error: designated
struct Point {
	int x;
	int y;
};

int take(Point p) { return p.x + p.y; }

int main(void) {
	return take({ 1, 2 });
}
