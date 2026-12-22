// error: runtime variable

int add_k(constexpr int K, int x) { return x + K; }

int main(void) {
	int rt = 3;
	return add_k(rt, 10);
}
