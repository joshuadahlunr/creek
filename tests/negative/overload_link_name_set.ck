// error: cannot apply `[[creek::link_name]]` to an overload set

int f1(int x) { return x; }
double f2(double x) { return x; }
[[creek::link_name("bad_set")]] auto my_set = creek::overload_set(f1, f2);

int main(void) { return my_set(1); }
