/* A plain C header, as DOIR v2 includes the system's. */
#ifndef STAGE0_PLATFORM_H
#define STAGE0_PLATFORM_H
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define STAGE0_LIMIT 40
typedef struct stage0_counters { uint32_t live; uint32_t total; uint32_t refuse_after; } stage0_counters;

static inline uint32_t stage0_mix(uint32_t seed, uint16_t a, uint16_t b) {
	return (seed ^ (uint32_t)(uint16_t)(a * (uint32_t)b)) * 16777619u;
}
#endif
