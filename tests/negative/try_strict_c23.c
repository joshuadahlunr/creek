// error: syntax error
int main(void) {
	int x = 1;
	int y = x || return 0;
	return y;
}
