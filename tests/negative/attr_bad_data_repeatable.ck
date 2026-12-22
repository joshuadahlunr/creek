// error: cannot use
namespace my {
	[[creek::attribute(creek::target::type, creek::attribute_policy::repeatable)]]
	struct Bad {};
}

int main(void) { return 0; }
