// error: argument to `constexpr` parameter must be known at compile time
#include <fcntl.h>

int main(void) {
	int failure = -1;
	int fd = creek::from_errno(open("/dev/null", O_RDONLY), failure) or -1;
	return fd;
}
