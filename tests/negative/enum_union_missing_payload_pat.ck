// error: payload
enum union Shape {
	Point,
	Circle(int r)
}

int area(Shape s) {
	switch (s) {
		case .Point => 0
		case .Circle => 1
	}
}

int main(void) { return area(Shape::Point); }
