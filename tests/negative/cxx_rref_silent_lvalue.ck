// error: creek::move
// dialect: creek

void take_rref(int * [[creek::cxx::rvalue_reference]] x) {
	*x = 1;
}

int main(void) {
	int v = 5;
	take_rref(v);
	return 0;
}
