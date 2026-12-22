// error: leading `.`
int main(void) {
	creek::Option(int) o = .None;
	return switch (o) {
		case .Value(v) => v;
		case None => 0;
	};
}
