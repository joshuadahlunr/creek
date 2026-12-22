// error: const
struct Counter {
	int value
	void bump(mutable Self *self) { self->value += 1 }
}

int main(void) {
	const creek::Option(Counter) opt = .Value(Counter{ .value = 1 })
	opt?.bump()
	0
}
