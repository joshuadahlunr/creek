// error: pointer
struct Point {
	int x;
};

int main(void) {
	Point p = { .x = 1 };
	return p->x;
}
