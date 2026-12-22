// error: member
int main(void) {
	creek::Option(int) o = .Value(1);
	return o.unwrap_or(0);
}
