// error: ambiguous
int f(int a) { return a; }
int f(int a, int b = 10) { return a + b; }

int main(void) { return f(1); }
