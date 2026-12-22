// error: explicit `return`
int bad_fn(int x) {
	int y = x + 1;
}

int main(void) {
	return bad_fn(1);
}
