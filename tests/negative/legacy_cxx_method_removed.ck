// error: unknown attribute
struct P { int x; };
[[creek::method(P)]]
int get(const P *self) { return self->x; }
int main(void) { return 0; }
