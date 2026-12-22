// error: invalid operands to binary operator
union U {
	int a;
	float b;
};
int main(void) {
	U x = { .a = 1 };
	U y = { .a = 1 };
	return (x == y) ? 1 : 0;
}
