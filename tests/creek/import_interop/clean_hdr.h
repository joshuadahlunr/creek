#ifndef CLEAN_HDR_H
#define CLEAN_HDR_H

#define SECRET_MACRO 99

typedef struct {
	int a;
	int b;
} Pair;

enum Mode {
	MODE_OK = 5,
};

static inline int hdr_add_one(int x) {
	return x + 1;
}

#endif
