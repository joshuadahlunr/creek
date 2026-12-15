// error: not permitted on this target
namespace my {
	[[creek::attribute(creek::target::type)]]
	struct serializable {}
}

[[my::serializable]]
int wrong_target(void) { 1 }

int main(void) { wrong_target() }
