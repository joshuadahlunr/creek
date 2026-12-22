// error: syntax error
namespace math {
	int add(int a, int b) { return a + b; }
}

int main(void) {
	using namespace math;
	return add(1, 2);
}
