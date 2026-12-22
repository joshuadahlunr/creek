// error: ambiguous call to overloaded function

int pick(int a, double b) { return a; }
int pick(double a, int b) { return b; }
int main(void) {
	return pick(1, 2);
}
