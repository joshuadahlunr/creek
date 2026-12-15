// expect: hit=1 se=0 uv=99 pl=6 g=10,40 emb=6:1,10,40,2 emp=77
#include <stdio.h>
#define EMBED_CAP 4

constexpr int LIMIT = 4;
static_assert(LIMIT == 4);
static_assert(_Generic(1.0, double: 1, default: 0), "double generic");
static_assert(sizeof("abc") == 4, "string literal sizeof");

struct Checked {
	int a;
	static_assert(sizeof(int) == 4);
};

static int side_effects = 0;

int bump(void) {
	side_effects += 1;
	return 7;
}

#if __has_embed("payload.bin") != __STDC_EMBED_FOUND__
#error payload.bin missing
#endif
#if __has_embed("empty.bin") != __STDC_EMBED_EMPTY__
#error empty.bin not empty
#endif
#if __has_embed("no_such_file.bin") != __STDC_EMBED_NOT_FOUND__
#error missing file reported found
#endif

int main(void) {
	constexpr int CASE_VAL = LIMIT * 2;
	int hit = 0;
	switch (8) {
	case CASE_VAL:
		hit = 1;
		break;
	default:
		hit = 0;
	}
	auto d = 1 + 2.5;
	auto msg = "ok";
	typeof(bump()) unused_val = 99;
	const volatile int cv = 5;
	typeof_unqual(cv) plain = cv + 1;
	int g_d = _Generic(d, double: 10, int: 20, default: 30);
	int g_s = _Generic(msg, char *: 40, default: 50);
	const unsigned char raw[] = {
#embed "payload.bin" limit(EMBED_CAP) prefix(1,) suffix(,2)
	};
	const unsigned char empty_arr[] = {
#embed "empty.bin" if_empty(77)
	};
	printf("hit=%d se=%d uv=%d pl=%d g=%d,%d emb=%lu:%u,%u,%u,%u emp=%u\n",
		hit, side_effects, unused_val, plain, g_d, g_s,
		(unsigned long) sizeof(raw), raw[0], raw[1], raw[4], raw[5], empty_arr[0]);
	fflush(stdout);
	return 0;
}
