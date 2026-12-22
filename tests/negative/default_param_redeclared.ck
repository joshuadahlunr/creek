// error: default argument redeclared for parameter
int dup(int a, int b = 1);
int dup(int a, int b = 2) {
	return a + b;
}

int main(void) { return dup(1); }
