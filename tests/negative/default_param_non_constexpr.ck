// error: default function argument must be a compile-time `constexpr` expression
int runtime_val(void) { return 5; }

int bad(int a, int b = runtime_val()) {
	return a + b;
}

int main(void) { return bad(1); }
