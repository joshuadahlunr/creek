// error: member access requires a struct or union
int f(int a[]) {
	return (int)a.length();
}
int main(void) {
	int x[2] = { 1, 2 };
	return f(x);
}
