// expect: attr=1,1,99,2,55,30,1,0,1,1,5,16,1,0,1,1,50,0,7,1,9
// hdet: true
#include <stdio.h>

#if !defined(__has_c_attribute) || !defined(__has_attribute)
#error "feature test macros __has_c_attribute and __has_attribute must be defined"
#endif
#if __has_c_attribute(nodiscard) != 202311L
#error "__has_c_attribute(nodiscard) must report 202311L"
#endif
#if __has_c_attribute(creek::attribute) != 1 || __has_c_attribute(creek::ecrs) != 1
#error "__has_c_attribute(creek::*) must report 1"
#endif
#if __has_c_attribute(gnu::packed) != 1 || __has_attribute(aligned) != 1
#error "GNU attribute feature test checks must report 1"
#endif
#if __has_c_attribute(clang::nonexistent_vendor_attr) != 0
#error "unknown vendor attribute must report 0"
#endif

language "doir" {
	export raw_ecrs_tag : type = {}
}

namespace my {
	[[creek::attribute(creek::target::type)]]
	struct serializable {};

	[[creek::attribute(creek::target::field | creek::target::parameter)]]
	struct range {
		int min;
		int max;
	};

	[[creek::attribute(creek::target::type, creek::attribute_policy::last_wins)]]
	struct version {
		int v;
	};

	[[creek::attribute(creek::target::namespace)]]
	struct ns_tag {};

	[[creek::attribute(creek::target::enumerator)]]
	struct enum_tag {
		int code;
	};

	[[creek::attribute(creek::target::variable)]]
	struct var_tag {
		int tag;
	};

	[[creek::attribute(creek::target::type_alias)]]
	struct alias_tag {};

	[[creek::attribute(creek::target::test)]]
	struct test_tag {};

	struct FnCode {
		int code;
	};

	struct HookSum {
		int total;
	};

	[[creek::attribute(creek::target::function)]]
	constexpr void tag_fn(doir::std::meta::entity fn, int code) {
		struct FnCode info = { .code = code };
		doir::std::meta::attributes::set(fn, FnCode, info);
	}

	[[creek::attribute(.targets = creek::target::function, .policy = creek::attribute_policy::repeatable)]]
	constexpr void add_weight(doir::std::meta::entity fn, int weight) {
		int prev = creek::has_attribute(fn, HookSum) ? creek::get_attribute(fn, HookSum).total : 0;
		struct HookSum next = { .total = prev + weight };
		doir::std::meta::attributes::set(fn, HookSum, next);
	}

	struct NonNullTag {};

	[[creek::attribute(creek::target::type_use)]]
	constexpr type nonnull(constexpr type T) {
		constexpr type D = doir::std::types::distinct_copy(T);
		doir::std::attributes::mark(D, NonNullTag);
		return D;
	}
}

[[my::serializable]]
[[my::version(1), my::version(2)]]
struct Player {
	[[my::range(.min = 1, .max = 99)]] int hp;
	int level;
};

using my::serializable;
struct [[serializable]] UnprefixedRecord {
	int value;
};

[[creek::ecrs(raw_ecrs_tag)]]
struct EcrsBridged {
	int x;
};

__attribute__((__packed__, __aligned__(16)))
struct PackedAligned {
	char a;
	int b;
};

enum [[my::serializable]] Color {
	COLOR_RED [[my::enum_tag(7)]] = 1,
	COLOR_GREEN = 2
};

namespace [[my::ns_tag]] sub {
	int helper(void) {
		return 9;
	}
}

constexpr type AttributedInt [[my::alias_tag]] = int;

[[my::var_tag(9)]]
static int global_tagged = 3;

[[my::tag_fn(55)]]
[[my::add_weight(10)]]
[[my::add_weight(20)]]
[[nodiscard("check result")]]
[[clang::optnone]]
int hooked_fn(int x) {
	return x + 1;
}

[[deprecated("old api")]]
[[gnu::weak]]
[[gnu::visibility("hidden")]]
int heal([[my::range(1, 50)]] int amount) {
	return amount;
}

int damage(int amount) {
	return amount;
}

unittest [[my::test_tag]] "custom attr unittest" {
	creek::expect(doir::std::attributes::has(Player, my::serializable));
}

static_assert(doir::std::attributes::has(Player, my::serializable), "Player must carry my::serializable");
static_assert(doir::std::attributes::get(Player.hp, my::range).max == 99, "Player.hp range max must be 99");
static_assert(doir::std::attributes::get(Player, my::version).v == 2, "last_wins version must be 2");
static_assert(doir::std::attributes::has(UnprefixedRecord, my::serializable), "unprefixed using attr must apply");
static_assert(doir::std::attributes::has(EcrsBridged, raw_ecrs_tag), "creek::ecrs bridge must attach DOIR tag");
static_assert(sizeof(struct PackedAligned) == 5, "packed struct must omit padding");
static_assert(alignof(struct PackedAligned) == 16, "aligned(16) must raise alignment");

int switch_fallthrough(int k) {
	[[maybe_unused]] int acc = 0;
	switch (k) {
		case 1:
			acc += 5;
			[[fallthrough]];
		case 2:
			acc += 4;
			break;
		default:
			break;
	}
	return acc;
}

int main(void) {
	int x = 12;
	int * [[my::nonnull]] nn_ptr = &x;
	int *plain_ptr = &x;
	[[my::var_tag(4)]] int local_tagged = *nn_ptr + *plain_ptr;
	(void) local_tagged;

	int has_ser = doir::std::attributes::has(Player, my::serializable) ? 1 : 0;
	int hp_min = doir::std::attributes::get(Player.hp, my::range).min;
	int hp_max = doir::std::attributes::get(Player.hp, my::range).max;
	int ver = doir::std::attributes::get(Player, my::version).v;
	int fn_code = doir::std::attributes::get(hooked_fn, my::FnCode).code;
	int hook_sum = doir::std::attributes::get(hooked_fn, my::HookSum).total;
	int nn_has = doir::std::attributes::has(typeof(nn_ptr), my::NonNullTag) ? 1 : 0;
	int plain_has = doir::std::attributes::has(typeof(plain_ptr), my::NonNullTag) ? 1 : 0;
	int unpref_has = doir::std::attributes::has(UnprefixedRecord, my::serializable) ? 1 : 0;
	int ecrs_has = doir::std::attributes::has(EcrsBridged, raw_ecrs_tag) ? 1 : 0;
	int packed_sz = (int) sizeof(struct PackedAligned);
	int packed_al = (int) alignof(struct PackedAligned);
	int enum_has = doir::std::attributes::has(enum Color, my::serializable) ? 1 : 0;
	int int_has = doir::std::attributes::has(int, my::serializable) ? 1 : 0;
	int ns_has = doir::std::attributes::has(sub, my::ns_tag) ? 1 : 0;
	int nodisc_has = doir::std::attributes::has(hooked_fn, doir::creek::attr::nodiscard) ? 1 : 0;
	int heal_pmax = doir::std::meta::attributes::get(
		doir::std::meta::parameter(doir::std::meta::entity_of(heal), 0),
		my::range
	).max;
	int dmg_phas = doir::std::meta::attributes::has(
		doir::std::meta::parameter(doir::std::meta::entity_of(damage), 0),
		my::range
	) ? 1 : 0;
	int ev_code = doir::std::attributes::get(COLOR_RED, my::enum_tag).code;
	int gvar_has = doir::std::attributes::has(global_tagged, my::var_tag) ? 1 : 0;
	int ft_val = switch_fallthrough(1);

	printf(
		"attr=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
		has_ser, hp_min, hp_max, ver, fn_code, hook_sum, nn_has, plain_has,
		unpref_has, ecrs_has, packed_sz, packed_al, enum_has, int_has, ns_has,
		nodisc_has, heal_pmax, dmg_phas, ev_code, gvar_has, ft_val
	);
	return 0;
}
