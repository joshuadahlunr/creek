// error: unknown attribute
namespace my {
	[[creek::attribute(creek::target::type)]]
	struct serializable {};
}

[[my::serializble]]
struct Bad {};

int main(void) { return 0; }
