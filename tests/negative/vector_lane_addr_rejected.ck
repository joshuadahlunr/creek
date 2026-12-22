// error: creek::Vector
int main(void) {
	creek::Vector(int, 4) v = { 1, 2, 3, 4 };
	int *p = &v[0];
	return *p;
}
