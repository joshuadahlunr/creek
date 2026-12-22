// hdet: true
// expect: vec=40,780,none paged=60,1770,stable map=100,9900,none refused=1,0 node=7,-6,-36,0 token=ident:5,number:42,end switch=exact,small,large ids=3 fields=3,16 mix=ok wrap=65025,-2147483648 live=0
// Phase 0B gate: the subset of Creek 1.0 DOIR v2 is written in, run natively and through C11 under sanitizers.
#include <stdio.h>
#include "stage0_mod/platform.h"

import "stage0_mod/containers.ck" as containers;

using containers::ContainerError;
using containers::Map;
using containers::PagedVec;
using containers::Vec;

typedef creek::Distinct(uint32_t) EntityId;

// A counting allocator that can refuse, so the error paths run and every release is checked.
static void *counted_allocate(void *context, size_t size, size_t align) {
	stage0_counters *counters = (stage0_counters *)context;
	(void)align;
	if (counters->total == counters->refuse_after) return nullptr;
	void *fresh = malloc(size);
	if (fresh == nullptr) return nullptr;
	counters->live += 1;
	counters->total += 1;
	return fresh;
}

static void counted_release(void *context, void *pointer, size_t size, size_t align) {
	(void)size;
	(void)align;
	((stage0_counters *)context)->live -= 1;
	free(pointer);
}

static void *counted_reallocate(void *context, void *pointer, size_t old_size, size_t new_size, size_t align) {
	void *fresh = counted_allocate(context, new_size, align);
	if (fresh == nullptr) return nullptr;
	if (pointer != nullptr) {
		memcpy(fresh, pointer, old_size < new_size ? old_size : new_size);
		counted_release(context, pointer, old_size, align);
	}
	return fresh;
}

static creek::Allocator counting(stage0_counters *counters) {
	return { .ctx = counters, .alloc_fn = counted_allocate, .realloc_fn = counted_reallocate, .free_fn = counted_release };
}

// A tree with payload variants, matched exhaustively.
enum struct Operator : uint8_t { Add = 1, Subtract, Multiply };

enum union Node {
	Constant(int value);
	Negate(const Node *operand);
	Binary {
		Operator operation;
		const Node *left;
		const Node *right;
	};
	Nothing;
};

static int evaluate(const Node *node) {
	return switch (*node) {
		case .Constant(value) => value;
		case .Negate(operand) => -evaluate(operand);
		case .Binary { .operation, .left, .right } => switch (operation) {
			case .Add => evaluate(left) + evaluate(right);
			case .Subtract => evaluate(left) - evaluate(right);
			case .Multiply => evaluate(left) * evaluate(right);
		};
		case .Nothing => 0;
	};
}

// A tokenizer over a slice.
enum union Token {
	Identifier(const char[] text);
	Number(int value);
	End;
};

static Token next_token(const char[] source, size_t *at) {
	while (*at < source.length() && source[*at] == ' ') *at += 1;
	if (*at == source.length()) return .End;
	size_t start = *at;
	if (source[start] >= '0' && source[start] <= '9') {
		int value = 0;
		while (*at < source.length() && source[*at] >= '0' && source[*at] <= '9') {
			value = value * 10 + (source[*at] - '0');
			*at += 1;
		}
		return .Number(value);
	}
	while (*at < source.length() && source[*at] != ' ') *at += 1;
	return .Identifier(source[start..<*at]);
}

static const char *size_class(int value) {
	return switch (value) {
		case 7 => "exact";
		case 0..=9 => "small";
		default => "large";
	};
}

// `error defer` hands back what was built only when a later step fails.
static creek::Result(Vec(int), ContainerError) counted_up(creek::Allocator allocator, int count) {
	Vec(int) built = { .allocator = allocator };
	error defer built->release();
	for (int i : 0..<count) built->push(i) or return;
	return .Ok(built);
}

struct Record {
	uint8_t kind;
	EntityId owner;
	uint64_t offset;
};

static_assert(!compiles { EntityId id = (EntityId)1u; uint16_t *p = id; });
static_assert(!compiles { int bad = Operator::Add; });

int main(void) {
	stage0_counters counters = { .refuse_after = 0xFFFFFFFFu };
	creek::Allocator allocator = counting(&counters);

	{
		Vec(int) numbers = counted_up(allocator, STAGE0_LIMIT) or return 1;
		defer numbers->release();
		int sum = 0;
		for (int number : numbers->items()) sum += number;
		const char *beyond = numbers.at(40).is_none() ? "none" : "some";
		printf("vec=%zu,%d,%s", numbers.length, sum, beyond);
	}
	{
		PagedVec(int) paged = { .allocator = allocator };
		defer paged->release();
		int *first = paged->push(0) or return 2;
		for (int i : 1..<60) paged->push(i) or return 3;
		int sum = 0;
		for (size_t i : 0..<paged.length) sum += *paged->at(i);
		printf(" paged=%zu,%d,%s", paged.length, sum, first == paged->at(0) ? "stable" : "moved");
	}
	{
		Map(uint32_t, int) map = { .allocator = allocator };
		defer map->release();
		for (uint32_t key : 0u..<100u) map->put(key * 97u, (int)key * 2) or return 4;
		int sum = 0;
		for (uint32_t key : 0u..<100u) sum += map.get(key * 97u) or -1;
		printf(" map=%zu,%d,%s", map.count, sum, map.get(1u).is_none() ? "none" : "some");
	}
	{
		// The second growth is refused, so `error defer` must release the first.
		stage0_counters limited = { .refuse_after = 1 };
		creek::Result(Vec(int), ContainerError) outcome = counted_up(counting(&limited), 5);
		int refused = switch (outcome) {
			case .Ok(_) => 0;
			case .Error(error) => error == ContainerError::OutOfMemory ? 1 : 2;
		};
		printf(" refused=%d,%u", refused, limited.live);
	}
	{
		Node seven = .Constant(7);
		Node minus = .Negate(&seven);
		Node one = .Constant(1);
		Node sum = .Binary { .operation = .Add, .left = &minus, .right = &one };
		Node difference = .Binary { .operation = .Subtract, .left = &seven, .right = &one };
		Node product = .Binary { .operation = .Multiply, .left = &sum, .right = &difference };
		Node nothing = .Nothing;
		printf(" node=%d,%d,%d,%d", evaluate(&seven), evaluate(&sum), evaluate(&product), evaluate(&nothing));
	}
	{
		size_t at = 0;
		const char[] source = "count 42";
		printf(" token=");
		while (true) {
			Token token = next_token(source, &at);
			switch (token) {
				case .Identifier(text) => printf("ident:%zu,", text.length());
				case .Number(value) => printf("number:%d,", value);
				case .End => printf("end");
			}
			if (case .End = token) break;
		}
	}
	printf(" switch=%s,%s,%s", size_class(7), size_class(3), size_class(70));
	{
		Record record = { .kind = 1, .owner = (EntityId)3u, .offset = 9 };
		int fields = 0;
		constexpr for (auto field : creek::fields(Record)) fields += 1;
		printf(" ids=%u fields=%d,%zu", (uint32_t)record.owner, fields, sizeof(Record));
	}
	{
		// The promotions and overflows C11 leaves undefined unless the backend is careful.
		volatile uint16_t wide = 65535;
		volatile uint8_t narrow = 255;
		volatile int smallest = -2147483647 - 1;
		uint16_t squared = (uint16_t)(wide * (uint32_t)wide);
		uint32_t mixed = stage0_mix(2166136261u, wide, wide);
		printf(" mix=%s wrap=%d,%d", squared == 1 && mixed == (2166136261u ^ 1u) * 16777619u ? "ok" : "bad", narrow * narrow, smallest);
	}
	printf(" live=%u\n", counters.live);
	return 0;
}
