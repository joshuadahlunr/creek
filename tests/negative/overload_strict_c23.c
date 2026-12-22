// error: overloading is disabled

int f(int x) { return x; }
double f(double x) { return x; }

int main(void) { return f(1); }
