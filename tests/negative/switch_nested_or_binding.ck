// error: pattern variable binding is not allowed inside an OR pattern
enum union Wrap {
	A(creek::Option(int));
	B;
};

int main(void) {
	Wrap w = .A(.Value(3));
	return switch (w) {
		case .A(.Value(x)) | .B => 1;
		default => 0;
	};
}
