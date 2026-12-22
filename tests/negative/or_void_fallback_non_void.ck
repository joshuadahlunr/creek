// error: `or` fallback expression must produce a value or diverge
int g = 0;
void side(void) { g += 1; }

int main(void) {
	creek::Option(int) o = .None;
	int x = o or { side(); };
	return x;
}
