// error: error defer
int not_result(void) {
	error defer { (void)0; }
	return 1;
}

int main(void) {
	return not_result();
}
