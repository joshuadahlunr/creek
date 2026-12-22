// error: bit-field
struct S {
	int bf : 3;
};
int main(void) {
	struct S s = { 1 };
	return (int) sizeof(s.bf);
}
