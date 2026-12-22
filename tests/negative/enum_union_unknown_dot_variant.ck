// error: unknown variant
int main(void) {
	creek::Option(int) o = .None;
	return switch (o) {
		case .Value(v) => v;
		case .Non => 0;
		default => 1;
	};
}
