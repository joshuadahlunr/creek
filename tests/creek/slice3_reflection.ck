// hdet: true
// expect: unroll=6,6 fields=3,1,32,2,100,150,1,1,1 enums=3,30,3,2,8 params=3,1,2 gen=60
#include <stddef.h>
#include <stdio.h>
#include <string.h>

[[creek::attribute(creek::target::field)]]
struct Serialize {};

struct MetaBase {
	int id;
};

struct Player {
	using MetaBase base;
	[[Serialize]] int hp;
	double speed;
};

enum Color : int {
	Red = 10,
	Green = 20,
	Blue = 30
};

enum union Packet {
	Ping;
	Data(int payload);
	Pair(double d);
};

int sample_fn(constexpr type T, T a, int b) {
	return (int)a + b;
}

struct Generated {
	constexpr for (int k : 0..<3) {
		constexpr if (k == 0) { int a; }
		constexpr if (k == 1) { int b; }
		constexpr if (k == 2) { int c; }
	}
};

int main(void) {
	int u1 = 0;
	constexpr for (int i : 0..<4) {
		u1 += i;
	}
	int u2 = 0;
	constexpr for (int j : 1..=3) {
		u2 += j;
	}

	Player pl = { .base = { .id = 5 }, .hp = 100, .speed = 2.5 };
	Player *pl_ptr = &pl;
	const Player cpl = pl;

	int field_count = 0;
	int using_count = 0;
	int int_fields_sum = 0;
	int ser_hp = 0;
	int name_ok = 0;
	int offset_ok = 0;
	int type_bits = 0;
	int hp_len = 0;

	constexpr for (auto f : creek::fields(Player)) {
		field_count += 1;
		if (f.is_using) using_count += 1;
		constexpr if (f.index == 1) {
			if (strcmp(f.name, "hp") == 0) name_ok = 1;
			if (f.offset == offsetof(Player, hp)) offset_ok = 1;
			hp_len = (int)creek::length(f.name);
		}
		constexpr switch (f.type) {
			case int => {
				int_fields_sum += creek::field(cpl, f);
				pl_ptr->creek::field(f) += 50;
				type_bits += 20;
				constexpr type FT = f.type;
				FT *addr = &pl.creek::field(f);
				ser_hp = *addr;
			}
			case double => {
				type_bits += 12;
			}
			default => {}
		}
	}

	int has_ser_count = 0;
	constexpr for (auto f : creek::fields(Player)) {
		constexpr if (creek::has_attribute(f.entity, Serialize)) {
			has_ser_count += 1;
		}
	}

	int color_count = 0;
	int color_max = 0;
	constexpr for (auto e : creek::enumerators(Color)) {
		color_count += 1;
		if (e.value > color_max) color_max = (int)e.value;
	}

	int pkt_count = 0;
	int pkt_payloads = 0;
	int pair_payload_size = 0;
	constexpr for (auto e : creek::enumerators(Packet)) {
		pkt_count += 1;
		constexpr if (e.has_payload) {
			pkt_payloads += 1;
			constexpr if (e.index == 2) {
				pair_payload_size = (int)sizeof(e.payload_type);
			}
		}
	}

	int param_count = 0;
	int ct_params = 0;
	int rt_params = 0;
	constexpr for (auto p : creek::parameters(sample_fn)) {
		param_count += 1;
		if (p.is_constexpr) ct_params += 1;
		else rt_params += 1;
	}

	Generated g = { .a = 10, .b = 20, .c = 30 };
	int gen_sum = g.a + g.b + g.c;

	printf("unroll=%d,%d fields=%d,%d,%d,%d,%d,%d,%d,%d,%d enums=%d,%d,%d,%d,%d params=%d,%d,%d gen=%d\n",
		u1, u2,
		field_count, using_count, type_bits, hp_len, int_fields_sum, ser_hp,
		name_ok, offset_ok, has_ser_count,
		color_count, color_max, pkt_count, pkt_payloads, pair_payload_size,
		param_count, ct_params, rt_params, gen_sum);
	return 0;
}
