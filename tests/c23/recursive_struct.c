// expect: list_sum=60
#include <stdio.h>

struct Node {
	int value;
	struct Node *next;
};

int main(void) {
	struct Node c;
	struct Node b;
	struct Node a;
	c.value = 30;
	c.next = 0;
	b.value = 20;
	b.next = &c;
	a.value = 10;
	a.next = &b;
	int sum = 0;
	struct Node *cursor = &a;
	while (cursor) {
		sum += cursor->value;
		cursor = cursor->next;
	}
	printf("list_sum=%d\n", sum);
	fflush(stdout);
	return 0;
}
