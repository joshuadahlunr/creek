// error: cannot combine `export` and `static`
export static int f(void) { return 1; }
int main(void) { return f(); }
