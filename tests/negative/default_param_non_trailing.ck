// error: non-default parameter cannot follow a parameter with a default value
int bad(int a = 1, int b) {
	return a + b;
}

int main(void) { return bad(1, 2); }
