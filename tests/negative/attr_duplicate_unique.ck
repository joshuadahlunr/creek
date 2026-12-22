// error: duplicate attribute
namespace my {
	[[creek::attribute(creek::target::type)]]
	struct serializable {};
}

[[my::serializable]]
[[my::serializable]]
struct Dup {};

int main(void) { return 0; }
