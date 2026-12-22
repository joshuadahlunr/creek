int compute(int x) { return x * 3; }
double compute(double x) { return x + 1.5; }

extern "C" int hybrid(int x) { return x + 7; }
double hybrid(double x) { return x * 2.0; }

namespace math {
	int mix(int x) { return x + 10; }
	int mix(int a, int b) { return a * 10 + b; }
}

struct Counter {
	int value;
	int read();
	int read() const;
	int bump(int delta);
	int bump(int a, int b);
};

int Counter::read() { return value + 1; }
int Counter::read() const { return value + 2; }
int Counter::bump(int delta) { value += delta; return value; }
int Counter::bump(int a, int b) { value += a + b; return value; }
