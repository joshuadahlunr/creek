// error: argument to a `constexpr` pointer parameter must be `nullptr`
static int g_value = 0;

static T first_unless(constexpr type T, T value, constexpr T sentinel, T fallback) {
	return value == sentinel ? fallback : value;
}

int main(void) {
	int *p = first_unless(&g_value, (int *)8, &g_value);
	return *p;
}
