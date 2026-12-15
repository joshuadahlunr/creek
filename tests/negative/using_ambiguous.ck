// error: ambiguous
// dialect: creek

namespace a {
	int clash(void) { 1 }
}

namespace b {
	int clash(void) { 2 }
}

using namespace a;
using namespace b;

int main(void) {
	clash()
}
