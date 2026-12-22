// error: not permitted on this target
namespace my {
	[[creek::attribute(creek::target::type)]]
	struct serializable {};
}

[[my::serializable]]
int wrong_target(void) { return 1; }

int main(void) { return wrong_target(); }
