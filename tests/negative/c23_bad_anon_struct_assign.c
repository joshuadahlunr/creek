// error: incompatible struct/union
int main(void) {
	struct { int x; } a = { 1 };
	struct { int x; } b = a;
	return b.x;
}
