// error: null statement
int bad(void) {
	[[fallthrough]] int x = 1;
	x
}

int main(void) { bad() }
