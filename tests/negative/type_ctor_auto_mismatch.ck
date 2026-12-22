// error: argument type does not match generic parameter pattern
int take_opt(creek::Option(auto) o) {
	return o or 0;
}

int main(void) {
	return take_opt(42);
}
