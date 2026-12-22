// error: nullptr
// dialect: creek

void take_ref(int * [[creek::cxx::reference]] x) {
	*x = 1;
}

int main(void) {
	take_ref(nullptr);
	return 0;
}
