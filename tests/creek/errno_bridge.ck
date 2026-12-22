// expect: bridge=2,1,1,1,0,1 cleared=34,42,0 code=11,1,0 preserve=-1,1,2,0 generic=5,1,7,6,42
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>

// 1. Failure-value bridge: the C call's result and its `errno` become one `creek::Result(T, creek::Errno)` (`CK-Errno`).
static int open_errno(const char *path) {
	int fd = creek::from_errno(open(path, O_RDONLY), -1) or (auto e) return -(int)e;
	return fd;
}

// 2. `errno` survives cleanup in a C-shaped function that reports failure as `-1` + `errno` (`CK-ErrnoPreserve`).
static int g_cleanups = 0;

static void clobbering_cleanup(void) {
	errno = EBADF; // stands in for `close()` / `printf()` overwriting `errno` on the error path
	g_cleanups += 1;
}

static int open_both(const char *first, const char *second) {
	int a = open(first, O_RDONLY);
	if (a < 0) return -1;
	defer clobbering_cleanup();
	error defer (auto rc) if (rc < 0) { close(a); clobbering_cleanup(); }
	int b = open(second, O_RDONLY);
	if (b < 0) return -1;
	close(b);
	return a;
}

// 3. A `constexpr T` parameter takes its type from an earlier argument, including `nullptr` for pointers.
static T first_unless(constexpr type T, T value, constexpr T sentinel, T fallback) {
	return value == sentinel ? fallback : value;
}

// 4. Regression: a caller's `Fn` must not shadow `creek::Result`'s own `map_error(constexpr type Fn, ...)`.
static creek::Result(creek::detail::InvokeNoArgumentsResult(Fn), int) call_checked(constexpr type Fn, Fn call) {
	return .Ok(call());
}

int main(void) {
	// 1.
	int missing = -open_errno("/nonexistent/creek-errno-test");
	int fd = creek::from_errno(open("/dev/null", O_RDONLY), -1) or -100;
	FILE *file = creek::from_errno(fopen("/nonexistent/creek-errno-test", "r"), nullptr) or nullptr;
	auto opened = creek::from_errno(fopen("/dev/null", "r"), nullptr);
	creek::Errno enoent = (creek::Errno)ENOENT;
	bool same = creek::from_errno(open("/nonexistent/creek-errno-test", O_RDONLY), -1).unwrap_error() == enoent;
	printf("bridge=%d,%d,%d,%d,%d,%d", missing, (int)(fd >= 0), (int)(file == nullptr), (int)opened.is_ok(), (int)opened.is_error(), (int)same);
	fclose(opened.unwrap());
	close(fd);

	// 2. `from_cleared_errno`: functions with no failure value, detected by `errno` alone.
	// The `strtol` call inside the lambda is also the first use of `strtol` (regression: declarations first seen while deducing a lambda's return type).
	char *end = nullptr;
	long too_big = creek::from_cleared_errno([&]() { return strtol("99999999999999999999999", &end, 10); }) or (auto e) (long)(int)e;
	long fine = creek::from_cleared_errno([&]() { return strtol("42", &end, 10); }) or -1;
	errno = EINVAL;
	long reset = creek::from_cleared_errno([&]() { return strtol("0", &end, 10); }) or -1;
	printf(" cleared=%ld,%ld,%ld", too_big, fine, reset);

	// 3. `from_error_code`: functions that return the error number themselves (`pthread_*`, `posix_spawn`).
	creek::Errno again = creek::from_error_code(EAGAIN).unwrap_error();
	printf(" code=%d,%d,%d", (int)again, (int)creek::from_error_code(0).is_ok(), (int)creek::from_error_code(0).is_error());

	// 4.
	errno = 0;
	int both = open_both("/dev/null", "/nonexistent/creek-errno-test");
	int kept = errno == ENOENT;
	int cleanups_after_failure = g_cleanups;
	errno = 0;
	int other = open_both("/nonexistent/creek-errno-test", "/dev/null");
	printf(" preserve=%d,%d,%d,%d", both, kept, cleanups_after_failure, (int)(other == -1 && g_cleanups == 2) - 1);

	// 5.
	int number = 5;
	int *pointer = &number;
	int *null_pointer = nullptr;
	int from_value = first_unless(number, -1, 0);
	int *from_pointer = first_unless(null_pointer, nullptr, pointer);
	int explicit_type = first_unless(int, 7, 0, 1);
	long x = 5;
	long y = call_checked([&]() { return x + 1; }) or -1;
	printf(" generic=%d,%d,%d,%ld,%d\n", from_value, (int)(from_pointer == pointer), explicit_type, y, *first_unless(pointer, nullptr, null_pointer) * 0 + 42);
	return 0;
}
