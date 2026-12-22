// error: syntax error
int main(void) {
	int x = blk: {
		int y = 1;
		break blk y;
	};
	return x;
}
