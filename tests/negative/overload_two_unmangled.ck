// error: at most one overload of a function may be marked

[[creek::unmangled]] int shared(int x) { return x; }
[[creek::unmangled]] double shared(double x) { return x; }
int main(void) { return shared(1); }
