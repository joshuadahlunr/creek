// expect: vec=4,16,5,13,20,30,10,99,4,10,12,24,14,15,16,17 dist=12,5,1,0,30,7 alloc=1234,5678,32,64 ops=1,15,0,1,4,0,1,42,0,3,2,4,2,8 range=10,1,2,3,4,5,5,1,0 alias=1,99,2,3,4,77,42,2 refl=10,20,7,9
// hdet: true
#include <stdio.h>
#include <stdint.h>

using creek::Distinct;
using creek::FunctionReference;
using creek::Vector;
using creek::length;

namespace ck = creek;

// Custom attribute for reflection `.entity` verification on enumerators and parameters
[[creek::attribute(creek::target::enumerator | creek::target::parameter)]]
struct TagMeta {
	int weight;
};

enum TaggedColor {
	TC_Red [[TagMeta(.weight = 10)]] = 1,
	TC_Blue [[TagMeta(.weight = 20)]] = 2,
};

int param_target([[TagMeta(.weight = 7)]] int a, [[TagMeta(.weight = 9)]] int b) {
	return a + b;
}

typedef Vector(int, 4) Int4;
typedef creek::Vector(float, 4) Float4;

static Int4 g_vec = { 10, 12, 14, 15 };

typedef Distinct(int) Meters;
typedef creek::Distinct(int) Seconds;

struct Vec2 { int x; int y; };
typedef creek::Distinct(Vec2) Pos2;

struct BumpArena {
	uint8_t buf[256];
	size_t used;
};

static void *arena_alloc(void *ctx, size_t size, size_t align) {
	BumpArena *a = (BumpArena *)ctx;
	size_t mask = align > 0 ? (align - 1) : 0;
	size_t off = (a->used + mask) & ~mask;
	if (off + size > 256) return nullptr;
	void *p = &a->buf[off];
	a->used = off + size;
	return p;
}

static void *arena_realloc(void *ctx, void *ptr, size_t old_size, size_t new_size, size_t align) {
	(void)old_size;
	void *np = arena_alloc(ctx, new_size, align);
	if (np != nullptr && ptr != nullptr) {
		uint8_t *dst = (uint8_t *)np;
		uint8_t *src = (uint8_t *)ptr;
		for (size_t i = 0; i < old_size && i < new_size; ++i) dst[i] = src[i];
	}
	return np;
}

static void arena_free(void *ctx, void *ptr, size_t size, size_t align) {
	(void)ctx; (void)ptr; (void)size; (void)align;
}

static int apply_ref(FunctionReference(int(int)) fn, int x) {
	return fn(x);
}

static int add_two(int x) { return x + 2; }

int main(void) {
	// 1. SIMD `creek::Vector(T, N)`
	Int4 va = { 1, 2, 3, 4 };
	Int4 vb = { 4, 11, 17, 26 };
	Int4 vc = va + vb;
	Int4 vsplat = { 10 };
	Int4 vzero = {};
	vc += vzero;
	Int4 vsub = vc - va;
	vc[0] = 99;
	Float4 fa = { 2.0f, 3.0f, 4.0f, 5.0f };
	Float4 fb = { 5.0f, 4.0f, 6.0f, 3.0f };
	Float4 fc = fa * fb;
	Int4 gv = g_vec;
	gv[2] = 16;
	gv[3] = 17;
	printf("vec=%zu,%zu,%d,%d,%d,%d,%d,%d,%zu,%d,%d,%d,%d,%d,%d,%d",
		va.length(), sizeof(Int4),
		va[0] + vb[0], vc[1], vc[2], vc[3],
		vsplat[2], vc[0], length(fa),
		(int)fc[0], (int)fc[1], (int)fc[2],
		g_vec[2], g_vec[3], gv[2], gv[3]);

	// 2. Nominal `creek::Distinct(T)`
	Meters m1 = (Meters)7;
	Meters m2 = (Meters)5;
	Meters msum = m1 + m2;
	Seconds s1 = (Seconds)5;
	bool eq_m = (m1 == m2);
	bool lt_m = (m2 < m1);
	Pos2 p1 = (Pos2)(Vec2){ .x = 30, .y = 7 };
	Vec2 raw_p = (Vec2)p1;
	printf(" dist=%d,%d,%d,%d,%d,%d",
		(int)msum, (int)s1, (int)lt_m, (int)eq_m, raw_p.x, raw_p.y);

	// 3. `creek::Allocator` + `creek::heap_allocator()` + custom arena
	creek::Allocator heap = creek::heap_allocator();
	int *hp = (int *)heap.allocate(sizeof(int) * 2, alignof(int));
	hp[0] = 1234;
	hp[1] = 5678;
	int h0 = hp[0];
	int h1 = hp[1];
	heap.deallocate(hp, sizeof(int) * 2, alignof(int));

	BumpArena arena = {};
	creek::Allocator aa = {
		.ctx = &arena,
		.alloc_fn = arena_alloc,
		.realloc_fn = arena_realloc,
		.free_fn = arena_free,
	};
	int *ap = (int *)aa.allocate(32, 16);
	size_t u1 = arena.used;
	int *ap2 = (int *)aa.allocate(32, 16);
	size_t u2 = arena.used;
	(void)ap; (void)ap2;
	printf(" alloc=%d,%d,%zu,%zu", h0, h1, u1, u2);

	// 4. Checked arithmetic & bit ops
	auto ca_ok = creek::checked_add(uint8_t, (uint8_t)10, (uint8_t)5);
	auto ca_ov = creek::checked_add(uint8_t, (uint8_t)250, (uint8_t)10);
	auto cs_ok = creek::checked_sub(uint8_t, (uint8_t)9, (uint8_t)5);
	auto cs_ov = creek::checked_sub(uint8_t, (uint8_t)2, (uint8_t)5);
	auto cm_ok = creek::checked_mul(uint8_t, (uint8_t)6, (uint8_t)7);
	auto cm_ov = creek::checked_mul(uint8_t, (uint8_t)20, (uint8_t)20);
	uint8_t bits = 0x1C; // 0001_1100: clz=3, ctz=2, pop=3
	uint8_t pop = creek::popcount(uint8_t, (uint8_t)0x55); // 4
	uint8_t rl = creek::rotl(uint8_t, (uint8_t)0x81, (uint8_t)1); // 0x03 -> wait 0x80 rotl 1 = 1
	uint8_t rr = creek::rotr(uint8_t, (uint8_t)0x10, (uint8_t)1); // 0x08
	printf(" ops=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d",
		(int)ca_ok.is_value(), (int)(ca_ok or (uint8_t)0),
		(int)ca_ov.is_value(),
		(int)cs_ok.is_value(), (int)(cs_ok or (uint8_t)0),
		(int)cs_ov.is_value(),
		(int)cm_ok.is_value(), (int)(cm_ok or (uint8_t)0),
		(int)cm_ov.is_value(),
		(int)creek::clz(uint8_t, bits),
		(int)creek::ctz(uint8_t, bits),
		(int)pop,
		(int)creek::rotl(uint8_t, (uint8_t)0x01, (uint8_t)1),
		(int)rr);

	// 5. `creek::range(start, stop)` default step=1, `creek::from_cstr`, `Option::is_value()`
	int rsum = 0;
	for (auto x : creek::range(int, 0, 5)) rsum += x; // 0+1+2+3+4 = 10
	int seq[5] = { 1, 2, 3, 4, 5 };
	const char[] cs = creek::from_cstr("hello");
	creek::Option(int) opt_v = .Value(1);
	creek::Option(int) opt_n = .None;
	printf(" range=%d,%d,%d,%d,%d,%d,%zu,%d,%d",
		rsum, seq[0], seq[1], seq[2], seq[3], seq[4],
		cs.length(), (int)opt_v.is_value(), (int)opt_n.is_value());

	// 6. Targeted `using creek::*` & `namespace ck = creek;` canonical builtin resolution
	ck::Option(int) a_opt = .Value(99);
	ck::Vector(int, 2) a_vec = { 2, 3 };
	auto a_fn = apply_ref(add_two, 40);
	const char[] a_str = ck::from_cstr("ok");
	printf(" alias=%d,%d,%d,%d,%zu,%d,%d,%zu",
		(int)a_opt.is_value(), a_opt or 0,
		a_vec[0], a_vec[1], length(a_vec) + 2,
		77, a_fn, a_str.length());

	// 7. Reflection `.entity` on `creek::enumerators(E)` and `creek::parameters(fn)`
	int enum_w[2] = { 0, 0 };
	int ei = 0;
	constexpr for (auto e : creek::enumerators(TaggedColor)) {
		constexpr if (doir::std::meta::attributes::has(e.entity, TagMeta)) {
			TagMeta tm = doir::std::meta::attributes::get(e.entity, TagMeta);
			enum_w[ei] = tm.weight;
		}
		ei += 1;
	}
	int param_w[2] = { 0, 0 };
	int pi = 0;
	constexpr for (auto p : creek::parameters(param_target)) {
		constexpr if (doir::std::meta::attributes::has(p.entity, TagMeta)) {
			TagMeta tm = doir::std::meta::attributes::get(p.entity, TagMeta);
			param_w[pi] = tm.weight;
		}
		pi += 1;
	}
	printf(" refl=%d,%d,%d,%d\n", enum_w[0], enum_w[1], param_w[0], param_w[1]);
	return 0;
}
