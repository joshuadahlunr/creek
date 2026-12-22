// error: enum struct
enum struct Color { Red = 1, Blue = 2 };

int main(void) {
	int x = Color::Red;
	return x;
}
