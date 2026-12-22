// error: pointer

int main(void) {
	int x = 1;
	int *p = creek::move(x);
	return *p;
}
