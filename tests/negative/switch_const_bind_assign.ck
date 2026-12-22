// error: `const` lvalue
int main(void) {
	int out = switch (10) {
		case 0 => 0;
		case const n => blk: {
			n = n + 1;
			break blk n;
		}
	};
	return out;
}
