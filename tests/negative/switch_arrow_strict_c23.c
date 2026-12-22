// error: CK-SwitchExpr
int main(void) {
	int x = 1;
	int y = switch (x) {
		case 1 => 10;
		default => 20;
	};
	return y;
}
