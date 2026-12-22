// error: unit variant
enum union Shape {
	Point;
	Circle(int r);
};

int area(Shape s) {
	return switch (s) {
		case .Point(x) => x;
		case .Circle(r) => r;
	};
}

int main(void) { return area(Shape::Point); }
