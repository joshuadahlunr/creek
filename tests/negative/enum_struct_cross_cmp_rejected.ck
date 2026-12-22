// error: enum struct
enum struct Color { Red = 1 };
enum struct Kind { A = 1 };

int main(void) {
	return (Color::Red == Kind::A) ? 1 : 0;
}
