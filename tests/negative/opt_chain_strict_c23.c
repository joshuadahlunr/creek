// error: syntax error
struct Node { int x; };

int main(void) {
	struct Node n = { 1 };
	struct Node *p = &n;
	return p?->x;
}
