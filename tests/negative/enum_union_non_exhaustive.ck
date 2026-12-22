// error: non-exhaustive
enum union Shape {
	Point;
	Circle(int r);
};

int area(Shape s) {
	return switch (s) {
		case .Point => 0;
	};
}

int main(void) { return area(Shape::Point); }
