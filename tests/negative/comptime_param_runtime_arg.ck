// error: runtime variable

int add_k(comptime int K, int x) { x + K }

int main(void) {
	int rt = 3;
	return add_k(rt, 10);
}
