// expect: pos=13.5,8.5 desig=5,6,7 constsum=11 shadow=999,11 trans=42 multi=10,20,300 mixin=77,4,6 ns=2,1,0
// hdet: true
#include <stdio.h>

struct Transform {
	float x;
	float y;

	constexpr type Scalar = float;
	constexpr int DIM = 2;

	enum Mode {
		SLOW = 0,
		FAST = 1,
	};

	Self zero(void) { return (Self){ 0.0f, 0.0f }; }
	void translate(Self *self, Scalar dx, Scalar dy) {
		self->x = self->x + dx;
		self->y = self->y + dy;
	}
	int sum(const Self *self) { return (int)(self->x + self->y); }
};

struct Sprite {
	int header;
	using Transform xform;
	int texture_id;

	int read_dim(const Self *self) { return DIM + self->header - self->header; }
};

struct NamedSprite {
	using Transform xform;
	int sum(const Self *self) { (void)self; return 999; }
};

struct LevelA {
	int deep_val;
	int get_deep(const Self *self) { return self->deep_val; }
};

struct LevelB {
	int pad;
	using LevelA inner_a;
};

struct LevelC {
	int tag;
	using LevelB inner_b;
};

struct Health {
	int hp;
	int heal(Self *self, int amount) {
		self->hp = self->hp + amount;
		return self->hp;
	}
	int label(const Self *self) { (void)self; return 100; }
};

struct Armor {
	int shield;
	int label(const Self *self) { (void)self; return 200; }
};

struct Hero {
	using Health health;
	using Armor armor;
	// Own method resolves sibling `label` collision.
	int label(const Self *self) { return self->health.label() + self->armor.label(); }
};

constexpr type WithId(constexpr type T) {
	return struct {
		int id;
		using T inner;
	};
}

int takes_xform(const Transform *t) { return (int)t->x; }
int takes_xform_val(Transform t) { return (int)t.x; }

int main(void) {
	Sprite s = { 1, { 10.0f, 3.0f }, 9 };
	s->translate(1.5f, 2.5f);
	Sprite::translate(&s, 2.0f, 3.0f);
	auto sx = s.x;
	auto sy = s.y;

	// Designated initializer targeting value `using` sub-fields.
	Sprite s2 = { .x = 5.0f, .y = 6.0f, .texture_id = 7 };

	// Constant Sprite allows const promoted methods; rejects mutable methods and implicit upcasts.
	const Sprite cs = { 0, { 4.0f, 7.0f }, 1 };
	int csum = cs.sum();
	static_assert(!compiles(s.translate(1.0f, 2.0f)));
	static_assert(!compiles(cs->translate(1.0f, 2.0f)));
	static_assert(!compiles(takes_xform_val(cs)));
	static_assert(_Generic(&cs, const Sprite *: 1, const Transform *: 2, default: 0) == 1);
	static_assert(compiles(takes_xform(&cs.xform)));

	// Own member shadows promoted `using` member.
	NamedSprite ns = { { 4.0f, 7.0f } };
	int sh1 = ns.sum();
	int sh2 = ns.xform.sum();

	// Transitive `using` chain (C -> B -> A).
	LevelC lc = { 1, { 2, { 42 } } };
	int tr = lc.get_deep();

	// Multiple sibling `using` fields + own-method conflict resolution.
	Hero hero = { { 5 }, { 20 } };
	int h1 = hero->heal(5);
	int h2 = hero.shield;
	int h3 = hero.label();

	// `constexpr type` mixin decorator with `using T inner;`.
	WithId(Transform) w = { .id = 77, .x = 3.0f, .y = 4.0f };
	w->translate(1.0f, 2.0f);

	// Type-namespace promotion: constants, typedefs, nested enums, static functions.
	Sprite::Scalar z_x = Sprite::zero().x;
	int dim = Sprite::DIM;
	int mode = (int)Sprite::Mode::FAST;

	printf("pos=%.1f,%.1f desig=%.0f,%.0f,%d constsum=%d shadow=%d,%d trans=%d multi=%d,%d,%d mixin=%d,%.0f,%.0f ns=%d,%d,%.0f\n",
		(double)sx, (double)sy,
		(double)s2.x, (double)s2.y, s2.texture_id,
		csum, sh1, sh2, tr, h1, h2, h3,
		w.id, (double)w.x, (double)w.y,
		dim, mode, (double)z_x);
	return 0;
}
