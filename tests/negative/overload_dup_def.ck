// error: duplicate function definition with identical signature

int dup_fn(int x) { return x + 1; }
int dup_fn(int y) { return y + 2; }
int main(void) { return dup_fn(1); }
