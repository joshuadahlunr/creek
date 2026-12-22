// parity: c23
// expect: esc=3,10 macro=ok
#include <stdio.h>
#include <string.h>

#define STRICT_WORD "ok"

int main(void) {
	/* In strict ISO C23, `"""a\nb"""` is adjacent `"" "a\nb" ""` with normal escape decoding. */
	const char *s = """a\nb""";
	/* In strict ISO C23, `"""" STRICT_WORD """"` is `"" "" STRICT_WORD "" ""` so STRICT_WORD expands. */
	const char *m = """" STRICT_WORD """";
	printf("esc=%zu,%d macro=%s\n", strlen(s), (int)(unsigned char)s[1], m);
	return 0;
}
