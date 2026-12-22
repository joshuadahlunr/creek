// error: diverging `or`
int main(void) {
	creek::Option(int) o = .Value(1);
	int x = (o or return 0) + 1;
	return x;
}
