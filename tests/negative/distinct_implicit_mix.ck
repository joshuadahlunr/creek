// error: creek::Distinct
typedef creek::Distinct(int) Meters;
int main(void) {
	Meters m = (Meters)5;
	int raw = m;
	return raw;
}
