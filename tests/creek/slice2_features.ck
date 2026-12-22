// hdet: true
// expect: ufcs=30,40,30,10,5,99,1,100,200,15 def=8080,3,1,9000,0,77,1,3000,3,4,1234,3 tgt=7000,8080,7001,6000,8080,5555,8080,4444 scoped=20,106,40,22
#include <stdio.h>

struct Vec2 {
	int x;
	int y;
	int sum(const Self *self) { return self->x + self->y; }
};

namespace ns_a {
	int scale(const Vec2 *v, int k) { return (v->x + v->y) * k; }
}

namespace ns_b {
	int scale(const Vec2 *v, int k) { return (v->x + v->y) * (k + 1); }
}

int by_val_sum(Vec2 v) { return v.x + v.y; }
int ptr_tag(const Vec2 *p) { return p != nullptr ? 99 : 0; }
int reset_ptr(Vec2 **pp) { *pp = nullptr; return 1; }

struct Health {
	int hp;
	int label(const Self *self) { return self->hp * 10; }
};

struct Armor {
	int shield;
	int label(const Self *self) { return self->shield * 10; }
};

struct Hero {
	using Health h;
	using Armor a;
};

struct Transform {
	int x;
	int y;
	void translate(Self *self, int dx, int dy) {
		self->x += dx;
		self->y += dy;
	}
};

struct Camera {
	using Transform target;
};

int g_def_calls = 0;
int next_default(void) {
	g_def_calls += 1;
	return 77;
}

struct Config {
	int port = 8080;
	int retries = 3;
	bool tls = true;
};

struct Tracked {
	int v = next_default();
};

struct Server {
	Config cfg;
	int workers = 4;

	int apply_cfg(Self *self, Config c) {
		self->cfg = c;
		return self->cfg.port;
	}
};

Config g_cfg = { .port = 1234 };

int read_port(Config c) { return c.port; }
Config make_custom(int p) { return { .port = p }; }
Config make_empty(void) { return {}; }
Config make_desig(int p) { return { .port = p }; }

int twice(int n) { return n * 2; }

int main(void) {
	// 1. Qualified UFCS & strict `->` rule (both pointer deref and value mutation).
	Vec2 v = { 4, 6 };
	Vec2 *vp = &v;
	int u1 = v.ns_a::scale(3);
	int u2 = v.ns_b::scale(3);
	int u3 = vp->ns_a::scale(3);
	int u4 = vp->by_val_sum();
	int u5 = vp->sum() - 5;
	int u6 = vp.ptr_tag();
	static_assert(!compiles(vp.sum()));
	static_assert(!compiles(vp.by_val_sum()));
	static_assert(compiles(vp->sum()));
	static_assert(compiles(vp->by_val_sum()));
	int u7 = reset_ptr(&vp);

	Hero hero = { { 10 }, { 20 } };
	int u8 = hero.Health::label();
	int u9 = hero.Armor::label();

	Camera cam = { .target = { .x = 5, .y = 2 } };
	cam->translate(4, 4);
	int u10 = cam.x + cam.y;

	// 2. Default struct field values.
	Config c1 = {};
	Config c2 = { .port = 9000, .tls = false };
	Tracked t_over = { .v = 5 };
	int calls_after_over = g_def_calls;
	Tracked t_def = {};
	int calls_after_def = g_def_calls;
	Server srv = { .cfg.port = 3000 };
	int srv_init_port = srv.cfg.port;
	int srv_init_retries = srv.cfg.retries;

	// 3. Target-typed `{ .field = val }` / `{}` in calls, UFCS, return, assignment.
	int tg1 = read_port({ .port = 7000 });
	int tg2 = read_port({});
	int tg3 = srv->apply_cfg({ .port = 7001 });
	c1 = { .port = 6000 };
	int tg4 = c1.port;
	c1 = {};
	int tg5 = c1.port;
	Config c_ret = make_custom(5555);
	Config c_emp = make_empty();
	Config c_tail = make_desig(4444);

	// 4. Scoped `if (init; cond)` and `switch (init; expr)`.
	int sc1 = 0;
	if (int x = twice(5); x > 5) {
		sc1 = x * 2;
	} else {
		sc1 = x;
	}
	static_assert(!compiles(x));

	int sc2 = 0;
	if (int y = twice(3); y == 6) sc2 = y + 100;
	else sc2 = y - 100;
	static_assert(!compiles(y));

	int sc3 = switch (int k = twice(2); k) {
		case 4 => k * 10;
		default => 0;
	};
	static_assert(!compiles(k));

	int sc4 = 0;
	switch (int m = twice(11); m) {
		case 22: sc4 = m; break;
		default: sc4 = -1; break;
	}
	static_assert(!compiles(m));

	printf("ufcs=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d def=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d tgt=%d,%d,%d,%d,%d,%d,%d,%d scoped=%d,%d,%d,%d\n",
		u1, u2, u3, u4, u5, u6, u7, u8, u9, u10,
		c1.port, c1.retries, c1.tls ? 1 : 0, c2.port, calls_after_over, t_def.v, calls_after_def,
		srv_init_port, srv_init_retries, srv.workers, g_cfg.port, g_cfg.retries,
		tg1, tg2, tg3, tg4, tg5, c_ret.port, c_emp.port, c_tail.port,
		sc1, sc2, sc3, sc4);
	return 0;
}
