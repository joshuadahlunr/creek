// error: cannot use
namespace my {
	[[creek::attribute(creek::target::type, creek::attr_policy::repeatable)]]
	struct Bad {}
}

int main(void) { 0 }
