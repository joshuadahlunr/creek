// error: was not declared with
namespace my {
	struct Vec2 { int x; int y; };
}

[[my::Vec2]]
struct Bad {};

int main(void) { return 0; }
