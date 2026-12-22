// error: creek::move_only
[[creek::move_only]]
struct Token {
	int id;
};
int main(void) {
	Token a = { .id = 1 };
	Token b = a;
	return b.id;
}
