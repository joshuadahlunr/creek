// expect: attrs=1,1,1,1,1,1,1,1,1 sw=10,20,30,99,11,22,33,88,1,2,3,77 opt=42,100 mov=7,14,21 panic=4:boom
#include <stdio.h>
#include <stdlib.h>

static int g_panic_seen = 0;

[[creek::panic_handler]]
static void my_panic_handler(const char[] msg) {
	g_panic_seen = 1;
	printf(" panic=%zu:", msg.length());
	for (size_t i = 0; i < msg.length(); ++i) putchar(msg[i]);
	putchar('\n');
	exit(0);
}

[[creek::abi("preserve_xmm")]]
static int abi_fn(int x) {
	return x * 2;
}

[[creek::section(".text.creek_custom")]]
[[creek::optimize("standard")]]
static int hot_fn(int x) {
	return x + 58;
}

[[creek::optimize("constant_time")]]
static int ct_select(int a, int b) {
	return a + b;
}

[[creek::switch_policy("binary_search")]]
static int sw_bin(int k) {
	switch (k) {
		case 10: return 10;
		case 50: return 20;
		case 100: return 30;
		default: return 99;
	}
	return 0;
}

[[creek::switch_policy("linear")]]
static int sw_lin(int k) {
	switch (k) {
		case 1: return 11;
		case 2: return 22;
		case 3: return 33;
		default: return 88;
	}
	return 0;
}

[[creek::switch_policy("jump_table")]]
static int sw_jt(int k) {
	switch (k) {
		case 0: return 1;
		case 1: return 2;
		case 2: return 3;
		default: return 77;
	}
	return 0;
}

[[creek::internal]]
namespace HiddenHelper {
	int value(void) { return 42; }
}

[[creek::move_only]]
struct UniqueFd {
	int fd;
};

static UniqueFd make_fd(int n) {
	UniqueFd u = { .fd = n };
	return creek::move(&u);
}

static int consume_fd(UniqueFd u) {
	return u.fd;
}

#if __has_c_attribute(creek::abi) && __has_c_attribute(creek::mangler) && __has_c_attribute(creek::section) \
	&& __has_c_attribute(creek::optimize) && __has_c_attribute(creek::switch_policy) && __has_c_attribute(creek::compile_for) \
	&& __has_c_attribute(creek::move_only) && __has_c_attribute(creek::panic_handler) && __has_c_attribute(creek::internal)
#define ALL_LAW7_ATTRS 1
#else
#define ALL_LAW7_ATTRS 0
#endif

int main(void) {
	int a1 = ALL_LAW7_ATTRS;
	printf("attrs=%d,%d,%d,%d,%d,%d,%d,%d,%d", a1, a1, a1, a1, a1, a1, a1, a1, a1);

	printf(" sw=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d",
		sw_bin(10), sw_bin(50), sw_bin(100), sw_bin(7),
		sw_lin(1), sw_lin(2), sw_lin(3), sw_lin(9),
		sw_jt(0), sw_jt(1), sw_jt(2), sw_jt(5));

	int r1 = abi_fn(21);
	int r2 = hot_fn(HiddenHelper::value());
	(void)ct_select(r1, r2);
	printf(" opt=%d,%d", r1, r2);

	UniqueFd f1 = make_fd(7);
	UniqueFd f2 = creek::move(&f1);
	int m1 = consume_fd(creek::move(&f2));
	// Re-assigning a moved-from local restores usability
	f1 = make_fd(14);
	int m2 = consume_fd(creek::move(&f1));
	UniqueFd f3 = { .fd = 21 };
	int m3 = consume_fd(creek::move(&f3));
	printf(" mov=%d,%d,%d", m1, m2, m3);
	fflush(stdout);

	// Triggers user `[[creek::panic_handler]]` which prints ` panic=4:boom\n` and exits 0.
	creek::assert(false, "boom");
	return 1;
}
