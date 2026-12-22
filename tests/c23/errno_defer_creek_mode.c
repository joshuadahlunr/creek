// expect: creek_mode_errno:rc=-1 enoent=1 cleanups=2
// flags: --std=creek
#include <stdio.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>

// `CK-ErrnoPreserve` in a `.c` file opted into Creek: `_Defer` / `_Error _Defer` bodies cannot overwrite the `errno` the caller reads.
// Strict C23 has no predicate `_Error _Defer`, so preservation only arises with `--std=creek`.
static int cleanups = 0;

static void clobbering_cleanup(void) {
	errno = EBADF;
	cleanups += 1;
}

static int open_both(const char *first, const char *second) {
	int a = open(first, O_RDONLY);
	if (a < 0) return -1;
	_Defer clobbering_cleanup();
	_Error _Defer (auto rc) if (rc < 0) { close(a); clobbering_cleanup(); }
	int b = open(second, O_RDONLY);
	if (b < 0) return -1;
	close(b);
	return a;
}

int main(void) {
	errno = 0;
	int rc = open_both("/dev/null", "/nonexistent/creek-errno-strict");
	printf("creek_mode_errno:rc=%d enoent=%d cleanups=%d\n", rc, errno == ENOENT, cleanups);
	return 0;
}
