// error: use of moved
[[creek::move_only]]
struct Token {
	int id;
};
int main(void) {
	Token a = { .id = 1 };
	Token b = creek::move(&a);
	return a.id + b.id;
}
