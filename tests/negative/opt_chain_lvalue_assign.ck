// error: lvalue
struct Box { int x }

int main(void) {
	creek::Option(Box) opt = .Value(Box{ .x = 1 })
	opt?.x = 5
	0
}
