// error: creek::from_cstr
int main(void) {
	const char *s = "hi";
	return switch (s) {
		case "hi" => 1;
		default => 0;
	};
}
