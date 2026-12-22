// error: operator next
struct Counter {
	int i;
	creek::Option(int) operator++(Self *self) {
		(void)self;
		return .None;
	}
};
int main(void) {
	for (int x : (Counter){ 0 }) { (void)x; }
	return 0;
}
