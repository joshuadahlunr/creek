// error: runtime variable

comptime int ct_double(int n) { n * 2 }

int main(void) {
	int rt = 5;
	return ct_double(rt);
}
