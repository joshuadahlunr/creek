// error: CK-SwitchExhaustive
int main(void) {
	bool flag = true;
	int out = 0;
	switch (flag) {
		case true => out = 1;
	}
	return out;
}
