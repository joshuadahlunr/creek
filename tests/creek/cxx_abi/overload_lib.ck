// Global overloads: first is retroactively C++-mangled when the second overload arrives.
export int compute(int x) { return x * 3; }
export double compute(double x) { return x + 1.5; }
// Mixed linkage overload set: one unmangled C symbol + one C++-mangled overload.
[[creek::unmangled]] export int hybrid(int x) { return x + 7; }
export double hybrid(double x) { return x * 2.0; }
export namespace math {
	int mix(int x) { return x + 10; }
	int mix(int a, int b) { return a * 10 + b; }
}

export struct Counter {
	int value;

	int read(Self *self) { return self->value + 1; }
	int read(const Self *self) { return self->value + 2; }
	int bump(Self *self, int delta) {
		self->value += delta;
		return self->value;
	}
	int bump(Self *self, int a, int b) {
		self->value += a + b;
		return self->value;
	}
};
