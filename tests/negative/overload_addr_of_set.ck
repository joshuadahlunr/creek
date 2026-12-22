// error: cannot take address of overload set

int f(int x) { return x; }
double f(double x) { return x; }
int main(void) {
	void *p = (void *)&f;
	return p != nullptr;
}
