// error: exceeds width
#include <stdbool.h>
struct S { bool x : 2; };
int main(void) { return 0; }
