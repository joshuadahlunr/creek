// error: runtime variable

[[creek::comptime_only]]
constexpr int ct_double(int n) { return n * 2; }

int main(void) {
	int rt = 5;
	return ct_double(rt);
}
