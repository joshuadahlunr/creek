// error: enum struct
enum struct Color { Red = 1, Blue = 2 };

int main(void) {
	auto x = Color::Red + 1;
	return (int)x;
}
