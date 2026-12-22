// error: leading `.`
int main(void) {
	creek::Option(int) o = .Value(5);
	return switch (o) {
		case Value(v) => v;
		case .None => 0;
	};
}
