// expect: p=11,13 a=0,6 z=0 s=hi,ok g=30 c=101,102
#include <stdio.h>

struct Pair {
	int x;
	int y;
};

static int g_nums[4] = { 10, 20, 30, 40 };
static int *const g_ptr2 = &g_nums[2];
static const struct Pair g_pair = { .y = 9, .x = 4 };
static const char g_tag[] = "ok";

int next_id(void) {
	static int counter = 100;
	counter += 1;
	return counter;
}

int main(void) {
	int arr[] = { [2] = 5, 6 };
	int mat[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
	int zeroed[3] = {};
	char msg[] = "hi";
	struct Pair p = (struct Pair){ .x = arr[2] + mat[1][2], .y = g_pair.x + g_pair.y };
	int c1 = next_id();
	int c2 = next_id();
	printf("p=%d,%d a=%d,%d z=%d s=%s,%s g=%d c=%d,%d\n",
		p.x, p.y, arr[0], arr[3], zeroed[1], msg, g_tag, *g_ptr2, c1, c2);
	fflush(stdout);
	return 0;
}
