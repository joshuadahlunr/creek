// error: null statement
int bad(void) {
	[[fallthrough]] int x = 1;
	return x;
}

int main(void) { return bad(); }
