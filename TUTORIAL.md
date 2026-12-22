# Creek Extensions Tutorial

Creek is a **10x simpler C++**: 100% backwards compatible with **ISO C23**, directly **ABI-compatible with C++** (Itanium SysV & MSVC Win64), and grounded in C's **"no hidden" discipline** with modern ergonomics on DOIR.
Plain `.c` and `.h` files compile under standard C23 rules without surprises, while `.ck` and `.hk` files unlock Creek's extensions by default.

## The Seven Guiding Laws of Creek

1. **One language, no hidden modes:** `.c`/`.h` is strict ISO C23; `.ck`/`.hk` is Creek, with no CLI flags or mid-file toggles that flip mutability or overloading rules.
2. **No hidden execution:** No hidden destructors, copy/move constructors, heap allocations, implicit user conversions, hidden code behind `x.field`, or short-circuit-breaking `&&`/`||` overloads.
3. **Readability at a glance:** Named functions state explicit return types, mutating UFCS requires `->` (`v->push(x)`), `.` never dereferences a pointer, diverging `or` exits stay at statement/initializer/assignment level, target-typed struct `{ ... }` requires `.field = val`, `const char *` is always a pointer, and wildcard `using namespace` is omitted.
4. **One canonical way per job:** Explicit `return` in functions, C23 `(Type){ ... }` + target-typed `{ ... }`, and inline `{ ... }` structs for multi-field `enum union` variants.
5. **C++ ABI compatibility is an explicit boundary:** All C++ class/reference/vtable/template interop lives cleanly under `[[creek::cxx::*]]` with explicit `defer` / `error defer` cleanup.
6. **Declaration mirrors use, uniformly:** `enum` / `enum struct` / `enum union`, `T[N]` / `T[]`, and `or (auto e)` / `error defer (auto e)` follow one predictable shape everywhere.
7. **Everything is customizable:** Language ergonomics (`or`, `error defer`, `operator error`/`operator or`, `for (x : r)`, `==`, `[]`, `[]=` / `+=`), runtime policies (`[[creek::panic_handler]]`, explicit `creek::Allocator`), and target/ABI lowering (`[[creek::abi(...)]]`, `[[creek::mangler(...)]]`, `[[creek::section(...)]]`, `[[creek::optimize(...)]]`, `[[creek::switch_policy(...)]]`, `[[creek::compile_for(...)]]`, `language "doir"`) are open, opt-in protocols rather than closed compiler magic.

This tutorial walks through every Creek extension with concise, runnable examples.

---

## 0. Building Creek & Choosing a Dialect

Build the compiler from the `creek` repository root:

```sh
dub build --config=creek --compiler=ldc2 --build=release
```

Compile and run a Creek program:

```sh
./bin/creek hello.ck -o hello
./hello
```

### File extensions and dialect flags

| Input | Default dialect | Override |
| --- | --- | --- |
| `.c`, `.h` | Strict ISO C23 | Pass `--std=creek` to enable plain Creek syntax/keywords |
| `.ck`, `.hk` | Creek dialect | Pass `--std=c23` to force strict C23 |

### Predefined macros and headerless standard integers

Creek always predefines `__CREEK__` (`1`) and `__CREEK_EXTENSIONS__` (`1`).
In Creek dialect mode (`.ck`/`.hk` or `--std=creek`), it also predefines `__CREEK_DIALECT__` (`1`):

```c
#ifdef __CREEK__
// Compiled by Creek (either C23 or Creek dialect).
#endif

#ifdef __CREEK_DIALECT__
// Plain Creek keywords (`defer`, `export`, `import`, `namespace`, ...) are active.
#endif
```

In `.ck`/`.hk` mode, standard fixed-width integer and size typedefs (`int8_t`, `int16_t`, `int32_t`, `int64_t`, `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t`, `size_t`, `ptrdiff_t`, `intptr_t`, `uintptr_t`) are predeclared automatically without `#include <stdint.h>` or `<stddef.h>`.
Including `<stdint.h>` or `<stddef.h>` remains 100% compatible because redeclaring identical typedefs is valid ISO C.

### Adopting extensions inside strict `.c` files

In strict C23 mode, plain words like `defer`, `export`, or `namespace` remain ordinary C identifiers so legacy C code never breaks.
Every Creek keyword also has an underscore-reserved alias that works in strict `.c` files:

| Creek keyword | Strict C23 alias |
| --- | --- |
| `compiles` | `_Compiles` |
| `defer` | `_Defer` |
| `error defer` | `_Error _Defer` |
| `export` | `_Export` |
| `import` | `_Import` |
| `language` | `_Language` |
| `namespace` | `_Namespace` |
| `operator` | `_Operator` |
| `type` | `_Type` |
| `unittest` | `_Unittest` |
| `using` | `_Using` |

Creek intentionally reuses C23's own `constexpr` for all compile-time evaluation and `const` for immutability—there are no duplicate keywords and no `--always-const` or `mutable` dialect toggles.
C23 `<iso646.h>` remains an ordinary opt-in header in strict C23 mode; in Creek mode (`.ck`/`.hk`), `or` is reserved as Creek's dedicated `Option`/`Result`/pointer/custom-error unwrapping keyword (`||` stays strictly C23 boolean logical OR).

```c
#include <stdio.h>

static void cleanup(void) {
	printf("cleaned up\n");
}

int main(void) {
	int defer = 42;
	_Defer cleanup();
	printf("value=%d\n", defer);
	return 0;
}
```

### Useful CLI options

- `-o <path>` — output executable (or `.o` path with `-c`).
- `-c` — emit a relocatable ELF `.o` object file (linkable with `cc` or `g++`).
- `creek test <file.ck>` — compile and run all `unittest` and `constexpr unittest` blocks.
- `--emit-doir` — print the lowered DOIR IR.
- `--emit-doir-module` — emit a standalone importable `.doir` module from a `.ck` module or header.
- `--module-root <dir>` — enable on-disk pure-ECRS `.bin.doir` module and header caching.
- `--constexpr-host=auto|jit|mizu` — choose which DOIR compile-time engine evaluates `constexpr` code (`--comptime-host` accepted as alias).
- `--comptime-timeout <seconds>` — let one compile-time evaluation run this long before it is stopped (`IL-Steps`); without it the limit is guessed from the program's size.
- `-ffreestanding` — compile freestanding code (`__STDC_HOSTED__=0`, no default `libc.so.6`), pairing cleanly with `[[creek::panic_handler]]`.
- `-Wall`, `-Werror`, `-Wconversion`, `-Wsign-compare`, `-Wsuggest-const` — opt-in safety warnings (`-Wsuggest-const` warns when a non-`const` pointer parameter or member `Self *self` receiver is never mutated).

---

## 1. Semicolons, Prefix Arrays (`T[N]`), Defaults, and Target-Typed `{ ... }`

### Standard C semicolons and explicit `return`

Creek uses standard C mandatory `;` terminators on statements, declarations, imports, `using` declarations, `static_assert`s, expression `=>` switch arms, struct fields, `enum union` variants, and `struct`/`union`/`enum`/`enum struct`/`enum union` definitions.
Named functions always state an explicit return type and always use explicit `return expr;` statements (non-void functions other than `main` cannot fall off the end without returning).
Trailing commas are accepted in Creek mode on parameter lists, call arguments, type-constructor arguments, pattern lists, and braced initializers.

### Prefix fixed-size array types (`T[N]`)

Alongside C's classic postfix `int a[4]`, Creek supports left-to-right prefix array syntax `T[N]` that pairs directly with runtime slices `T[]`:

```c
int[4] arr = { 1, 2, 3, 4 };
const int[4] *ptr = &arr;    // pointer to an array of 4 const ints, read left to right
int[2][3] matrix = { { 1, 2, 3 }, { 4, 5, 6 } };
```

### Default struct field values and target-typed `{ ... }`

Struct fields can declare default values (evaluated only for omitted fields when initialized with `{ ... }`; bare `Config c;` remains uninitialized just like C).
In declarations (`Config c = { 8080, 3 };`) and C23 compound literals (`(Config){ 8080, 3 }`), both positional and designated `{ .field = val }` initializers work as in ISO C23.
In **target-typed** expression positions (function arguments, `return { ... };`, `=` assignments, variant payloads), Creek requires explicit designated `.field = val` field names (or `{}` for all defaults) so the struct's fields remain readable at a glance without jumping to the struct definition:

```c
#include <stdio.h>

struct Config {
	int port = 8080;
	int retries = 3;
};

Config make_prod(int port) {
	return { .port = port };
}

int describe(Config cfg) {
	return cfg.port + cfg.retries;
}

int main(void) {
	Config def = {};
	Config custom = { .port = 9000 };
	custom = { .retries = 5 };

	printf("%d %d %d %d\n",
		describe(def),
		describe(make_prod(443)),
		describe({ .port = 7000 }),
		describe(custom));
	return 0;
}
```

---

## 2. Clean Control Flow, Pattern `switch`, and Range-Based `for`

Creek keeps statements clear and easy to scan: `if` and loops are statements (use C's `cond ? a : b` for inline conditionals), while **pattern `switch`** and **labeled blocks** (`lbl: { ... break lbl val; }`) cleanly express multi-way value selection and early-exit calculations.

### Labeled value blocks, `creek::nothing`, and `[[noreturn]]`

Use a labeled block `label: { ... break label val; }` when a multi-statement computation needs an early exit with a value (every exit path must yield via `break label val;` or diverge).
In `void` functions and `void` `switch` arms, `creek::nothing` is a `void`-typed expression (`return creek::nothing;`, `case .Value => creek::nothing;`), and `return void_fn();` forwards `void` calls cleanly.
Calls to `[[noreturn]]` / `_Noreturn` functions (including `creek::unreachable()`, `creek::panic("msg")`, and `<stdlib.h>` `abort()`), `__builtin_trap()`, and `__builtin_unreachable()` diverge cleanly inside `switch` arms and `or` handlers.
Scoped initializers (`if (init; cond)`, `while (init; cond)`, `switch (init; expr)`) keep temporary variables tightly scoped to the statement that uses them:

```c
#include <stdio.h>

int clamp_doubled(int x) {
	int clamped = check: {
		if (x < 0) break check 0;
		int doubled = x * 2;
		if (doubled > 100) break check 100;
		break check doubled;
	};
	return clamped;
}

int main(void) {
	int out = 0;
	if (int v = clamp_doubled(12); v > 10) {
		out = v + 1;
	}

	int acc = 0;
	int step = 3;
	while (int cur = step; cur > 0) {
		acc += cur;
		step -= 1;
	}

	printf("%d %d %d\n", clamp_doubled(-5), out, acc);
	return 0;
}
```

### Pattern-matching `switch` (`=>` arms) and `constexpr switch`

Using `=>` instead of `:` on `switch` arms turns `switch` into a structured, non-fallthrough pattern-matching statement or expression—while classic `:` `switch` remains 100% ISO C23:

- **Isolated arm scopes, no fallthrough:** Each arm runs in its own lexical scope (unwinding arm-local `defer`s automatically).
  Unlabeled `break` is an error inside `=>` `switch` (use `break outer;` to exit an enclosing loop), and mixing `:` and `=>` in the same `switch` is forbidden.
- **Rich patterns:** Scalar constants, runtime `const char[]` slices (`case "--help" => 1; case "-v" | "--version" => 2;`), inclusive (`..=`) and half-open (`..<`) ranges, OR-patterns (`|`), wildcard `_`, value bindings (`case v =>` mutable by default, `case const v =>` immutable), `nullptr` + pointer bindings, recursive struct destructuring (`{ .x = 0, .y }`), `enum union` variant destructuring (`case .Value(v) =>`, `case .Value(.Value(v)) =>`, inline-struct `case .Rect { .w, .h } =>`), and arm guards (`if (cond)`).
- **Leading dots in `=>` `switch`:** Plain C `enum`, scoped `enum struct`, and `enum union` patterns **require** a leading `.` or qualified name (`case .Red =>`, `case Color::Red =>`) in Creek `=>` `switch` so a typo like `case Non =>` or `case Rde =>` is caught immediately instead of silently binding a variable.
  Classic C23 `:` `switch` (`case RED:`) remains unchanged.
- **`const char *` is always a pointer:** To keep C pointer semantics consistent everywhere, `switch (const char *)` compares pointers (matching `==` on `const char *`).
  Wrap a C string with `creek::from_cstr(ptr)` (yielding a `const char[]` slice) to switch or compare by string contents: `switch (creek::from_cstr(arg)) { case "--fast" => ...; }`.
- **Exhaustiveness:** Expression `=>` `switch` (and statement `=>` `switch` over `enum union`, `enum`, `enum struct`, or `bool`) must cover every case (recursively for nested `enum union`s) or include an unguarded catch-all.
- **`constexpr switch`:** Dispatches at compile time over `constexpr` scalars, `constexpr char[]` strings, or `type` values (including bare derived type patterns like `case int * =>`), lowering only the winning arm.

```c
#include <stdio.h>

enum struct Color : uint8_t { Red = 1, Green = 2, Blue = 3 };

struct Point {
	int x;
	int y;
};

int classify_point(Point p) {
	return switch (p) {
		case { .x = 0, .y = 0 } => 0;
		case { .x = 0, .y } if (y > 0) => y;
		case { .x = 1..=9, .y = _ } => 100;
		default => -1;
	};
}

int color_code(Color c) {
	return switch (c) {
		case .Red => 10;
		case .Green | .Blue => 20;
	};
}

int type_rank(constexpr type T) {
	return constexpr switch (T) {
		case char | short => 1;
		case int | long => 2;
		case int * => 3;
		default => 0;
	};
}

constexpr type Wider = constexpr switch (int) {
	case int => long;
	default => int;
};

int main(void) {
	Point origin = { 0, 0 };
	Point up = { 0, 7 };
	Point box = { 5, 99 };
	const char *flag = "--fast";
	int mode = switch (creek::from_cstr(flag)) {
		case "--slow" => 1;
		case "--fast" => 2;
		default => 0;
	};
	printf("%d %d %d %d %d %d %zu\n",
		classify_point(origin), classify_point(up), classify_point(box),
		color_code(.Green), mode, type_rank(int *), sizeof(Wider));
	return 0;
}
```

### Range-based `for` and labeled loop exits

`for (decl : iterable)` iterates cleanly over integer ranges (`0..<n`, `1..=5`, stepped/descending `creek::range(start, stop, step = 1)`), arrays, VLAs, and runtime slices (by value `auto x`, pointer `auto *p` / `const auto *p`, or struct destructuring `auto { .index, .value }`), composable pure-Creek adapters `creek::enumerate(...)`, `creek::enumerate_mutable(seq)`, `creek::reverse(seq)`, and `creek::reverse_mutable(seq)`, and any user-defined range defining `operator next(Self *self) -> creek::Option(Elem)` (or `operator for(const Self *self)` returning an iterator that defines `operator next`).
`next` is contextual only immediately after `operator`, so `next` remains an ordinary variable, field, and function name everywhere else.
Pointer iteration works on custom ranges too (`for (const auto *p : value_range)` yields `const Item *`; `for (auto *p : creek::reverse_mutable(arr))` mutates elements in reverse).
Use labeled `break outer;` and `continue outer;` to exit or continue enclosing loops cleanly without boolean flag variables.

```c
#include <stdio.h>

struct Counter {
	int cur;
	int end;
	creek::Option(int) operator next(Self *self) {
		if (self->cur >= self->end) return .None;
		int out = self->cur;
		self->cur += 1;
		return .Value(out);
	}
};

int main(void) {
	int sum_ex = 0;
	for (int i : 0..<5) sum_ex += i;
	int desc_sum = 0;
	for (int i : creek::range(10, 0, -3)) desc_sum += i;

	int[4] doubled = { 0, 2, 8, 18 };
	for (auto *p : doubled) {
		*p += 1;
	}

	int ctr_sum = 0;
	for (int v : (Counter){ .cur = 1, .end = 4 }) ctr_sum += v;

	int found = -1;
	outer: for (int r : 0..<4) {
		for (int c : 0..<4) {
			if (r * 10 + c == 23) {
				found = r * 10 + c;
				break outer;
			}
		}
	}

	printf("%d %d %d %d %d\n", sum_ex, desc_sum, doubled[3], ctr_sum, found);
	return 0;
}
```

---

## 3. `enum struct`, `enum union`, `Option`/`Result`, `or (auto e)`, and Slices (`T[]`)

### Scoped enums (`enum struct`)

`enum struct Name [: Underlying] { ... };` declares a strongly typed, scoped enum whose enumerators live exclusively inside `Name::` (never leaking into enclosing scope), never implicitly convert to integers or other enums, support target-typed leading-dot syntax (`.Red`), and work with `namespace Name { ... }` type-namespace functions:

```c
enum struct Status : uint8_t { Ok = 0, Err = 1 };

Status s = .Ok;
// int bad = s;                 // compile error: no implicit enum struct -> int conversion
int code = (int)s;              // explicit cast is always allowed
```

### Tagged sum types (`enum union`) with inline struct variants

`enum union` declares a value-type discriminated union with optional underlying tag type, `;`-terminated unit variants (`Origin;`), single-payload variants (`Circle(int radius);`), **inline-struct** multi-field variants (`Rect { int w; int h = 10; };` supporting field defaults, bitfields, nested structs, and `constexpr if` fields), `constexpr if` / `constexpr switch` variant splicing, and scoped `void` unit payloads (`Option(void)` / `Result(void, E)`).
Structural `==` / `!=` works automatically on plain `struct`s, slices, and `enum union`s, and `*r` pointer patterns mutate payloads in place with zero copying:

```c
#include <stdio.h>

enum union Shape : uint8_t {
	Origin;
	Circle(int radius);
	Rect {
		int w;
		int h = 10;
	};

	int score(const Self *self) {
		return switch (*self) {
			case .Origin => 0;
			case .Circle(r) if (r > 10) => 1000;
			case .Circle(r) => r * r * 3;
			case .Rect { .w, .h } => w * h;
		};
	}
};

int main(void) {
	Shape s1 = Shape::Circle(5);
	Shape s2 = .Rect { .w = 3 }; // .h defaults to 10

	switch (s1) {
		case .Circle(*r) => *r += 1;
		case .Rect { .w = _, .h = _ } => {}
		case .Origin => {}
	}

	printf("shape=%d,%d same=%d\n",
		s1.score(), s2.score(), s2 == .Rect { .w = 3, .h = 10 });
	return 0;
}
```

### `creek::Option`, `creek::Result`, `?.`/`?->`, `or (auto e)`, and Custom Error Protocols

Creek lazily loads pure-Creek `creek::Option(T)` (`.is_value()`, `.is_none()`, `.as_ptr()`, `.as_const_ptr()`, `.unwrap()`, `.ok_or(error)`) and `creek::Result(T, E)` (`.is_ok()`, `.is_error()`, `.as_ptr()`, `.as_const_ptr()`, `.unwrap()`, `.unwrap_error()`, `.to_option()`, `.map_error(fn)`) on first use, alongside `creek::Allocator` / `creek::heap_allocator()`, `creek::Vector(T, N)`, `creek::Distinct(T)`, `creek::checked_{add,sub,mul}`, and `creek::clz`/`ctz`/`popcount`/`rotl`/`rotr`.
Any user-defined `struct` or `enum union` can also participate in `or`, `?.`/`?->`, and `error defer` by implementing `operator or(const Self *self)` and/or `operator error(E err)`.
Chain through `Option`, `Result`, nullable `T *`, or custom `operator or` types with `?.` (read-only / field access) and `?->` (pointer / mutating UFCS), and unwrap with `or`:

- **Value fallback (anywhere an expression is allowed):** `expr or fallback` unwraps `Option(T)` -> `T`, `Result(T, E)` -> `T`, and nullable `T *` -> `T *` (`p or &default_val` is null-coalescing on pointers; `||` keeps strict ISO C23 boolean semantics).
- **Diverging exits (statement, declaration initializer, or assignment RHS only — never buried inside nested sub-expressions):** `or return`, `or return expr`, `or break [label]`, `or continue [label]`, `or goto label`, `or { ... }`, and `or creek::panic("msg")`.
- **Dedicated error binding (`or (auto e)` / `or (ErrType e)`):** Binds the unwrapped error payload `E` of a `creek::Result(T, E)` directly into the `or` handler—working uniformly across blocks (`or (auto e) { log(e); return -1; }`), jumps (`or (auto e) return wrap(e)`), and value fallbacks (`or (auto e) recover(e)`), with zero shadowing issues when nested!
- **Explicit bridging & assertions:** Use `.creek::pointer_to_option() or return`, `.creek::pointer_or(error) or return`, `.ok_or(error) or return`, and `.to_option() or return` when bridging raw C pointers or converting between `Option` and `Result`, plus `creek::assert(cond[, msg])`, `creek::debug_assert(cond[, msg])` (stripped under `NDEBUG`), and `creek::panic([msg])`.

```c
#include <stdio.h>

struct ParseErr {
	int code;
};

creek::Result(int, ParseErr) parse_positive(int raw) {
	if (raw <= 0) return .Error({ .code = -raw + 1 });
	return .Ok(raw);
}

int parse_or_recover(int raw) {
	int v = parse_positive(raw) or (auto e) {
		return -e.code;
	};
	return v * 2;
}

int main(void) {
	int fallback = 99;
	const int *maybe_p = nullptr;
	const int *picked = maybe_p or &fallback;
	printf("%d %d %d\n", parse_or_recover(21), parse_or_recover(-4), *picked);
	return 0;
}
```

### First-class runtime slices (`T[]`), VLAs, and `auto[]`

`T[]` is a non-owning `{ __pointer : T *, __length : size_t }` view with C-speed indexing, bounds-checked sub-slicing, and runtime equality:

- **Bracket position decides slice vs. C array:** `T[] name` (brackets on the type) is ALWAYS a Creek runtime slice; `T name[]` (brackets on the variable/parameter name) is ALWAYS ISO C23 (decaying to `T *` in function parameters such as `main(int argc, char *argv[])`, and declaring a sized array in `int a[] = { 1, 2, 3 };`).
  Generic `const auto[]` / `auto[]` parameters deduce `T` from slices, fixed arrays, VLAs, and strings.
- **Uniform `.pointer()` and `.length()`:** `x.pointer()` / `creek::pointer(x)` and `x.length()` / `creek::length(x)` work uniformly on slices, fixed arrays, local VLAs (`int a[n]`), string literals, and `constexpr char[]`.
- `s[i]` performs unchecked element access preserving element `const`ness; `s.at(i)` returns `creek::Option(T)`; `s.subslice(lo, hi)` returns `creek::Option(T[])`; `s1 == s2` / `s1 != s2` compare slice contents at runtime.
- Slice any array, VLA, or slice with `a[lo..<hi]`, `a[lo..=hi]`, `a[lo..]`, `a[..<hi]`, `a[..=hi]`, or `a[..]`; slice raw pointers with explicit bounds `ptr[0..<n]`.
- Implicit safe coercions and reassignment: `T[N]` / VLA -> `T[]` (both initialization and reassignment `s = arr;`, `s = vla;`), `T[]` -> `const T[]`, `"literal"` / `constexpr char[]` -> `const char[]`, `{ 1, 2, 3 }` / `{}` -> target-typed slice literal.
  Returning a slice backed by local stack storage emits a static dangling-slice warning.
  Narrowing `const T[]` -> `T[]` is rejected.

> **Note — `const T[]` mirrors C's `const T *`:** Just as `const int *p` makes `*p` read-only while letting you reassign `p = other`, `const int[] xs` makes the slice's *elements* read-only while letting you rebind `xs = { 10, 20 };`.
> Write `const int[] const xs` when you also want the slice variable `xs` itself to be non-reassignable.

```c
#include <stdio.h>

int sum_slice(const auto[] s) {
	int total = 0;
	for (auto x : s) total += x;
	return total;
}

int main(void) {
	int[5] arr = { 10, 20, 30, 40, 50 };
	int[] all = arr;
	all[1] = 25;

	const int[] mid = arr[1..<4];
	int safe_hit = mid.at(1) or -1;
	int safe_oob = mid.at(99) or -1;
	const char[] greeting = "hello";

	printf("sum=%d mid=%d hit=%d oob=%d len=%zu first=%c\n",
		sum_slice(all), sum_slice(mid), safe_hit, safe_oob, greeting.length(), greeting.pointer()[0]);
	return 0;
}
```

---

## 4. Lexical `defer` and `error defer`

`defer stmt` and `defer { ... }` register cleanup code that runs automatically in **LIFO** order when leaving the enclosing lexical scope—via normal block exit, `return`, `break`, `continue`, `goto`, or C++ exception unwinding.

`error defer stmt` / `error defer { ... }`, `error defer (auto e) { ... }`, and predicate `error defer (auto rc) if (cond) { ... }` (or `_Error _Defer` in strict C23) register cleanup that runs **only** when the enclosing function returns an error (`.Error(...)` / `.None`, a custom `operator error` failure, or a value matching `cond` for any C return type such as `int` or `FILE *`, including via `or return`) while that scope is still active.
Leaving a nested block or loop iteration normally **disarms** its `error defer`, so rollback code runs only on error paths—and shares the exact same LIFO stack with regular `defer`!

```c
#include <stdio.h>
#include <stdlib.h>

creek::Result(int *, int) create_pair(int fail_second) {
	int *a = (int *) malloc(sizeof(int));
	if (!a) return .Error(1);
	error defer free(a); // freed ONLY if we return .Error(...) below

	if (fail_second) {
		error defer (auto err_code) {
			printf("rolling back after err=%d\n", err_code);
		}
		return .Error(2);
	}
	*a = 42;
	return .Ok(a); // succeeds -> `error defer free(a)` is disarmed!
}

int main(void) {
	int *p = create_pair(0) or (auto e) { return e; };
	defer free(p);
	printf("val=%d\n", *p);
	return 0;
}
```

Safety rules: `return`/`break`/`continue`/`goto` cannot escape out of a `defer` or `error defer` body, `goto`/`switch` cannot jump past an active `defer` registration, and placing an unbraced `defer` directly as the body of `if`/`while`/`for` emits a warning.

### C's `errno`: turn it into a `Result` where the call fails

`errno` is a per-thread global that any later C call may overwrite, including the `close()` in your cleanup.
Read it once, where the call fails, and from then on handle an ordinary `creek::Result(T, creek::Errno)`:

```c
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

creek::Result(int, creek::Errno) open_config(const char *path) {
	// Failure value: `-1` from `open`, `nullptr` from `fopen`; it must be a compile-time constant.
	int fd = creek::from_errno(open(path, O_RDONLY), -1) or (auto e) return .Error(e);
	return .Ok(fd);
}

long parse_count(const char *text) {
	char *end = nullptr;
	// No failure value: `errno` is cleared, the call runs, and a non-zero `errno` is the error.
	long count = creek::from_cleared_errno([&]() { return strtol(text, &end, 10); }) or (auto e) {
		fprintf(stderr, "bad count: %s\n", strerror((int)e));
		return -1;
	};
	return count;
}
```

For functions that return the error number themselves, such as `pthread_mutex_lock`, use `creek::from_error_code(rc)`, which yields `creek::Result(void, creek::Errno)`.

When you write a C-shaped function yourself, returning `-1` and leaving `errno` set, its cleanup cannot destroy the `errno` the caller will read: with a predicate `error defer`, every `defer` body in the function saves and restores `errno`.

```c
int open_both(const char *first, const char *second) {
	int a = open(first, O_RDONLY);
	if (a < 0) return -1;
	error defer (auto rc) if (rc < 0) close(a); // `close` may set `errno`; the caller still sees `open`'s
	int b = open(second, O_RDONLY);
	if (b < 0) return -1;
	close(b);
	return a;
}
```

Elsewhere, reading `errno` inside a `defer` body warns (`-Werrno-in-defer`), since earlier cleanup may already have changed it.

---

## 5. Compile-Time Execution (`constexpr`), Generics, and Reflection

Creek extends C23's `constexpr` directly onto DOIR's deterministic compile-time engine (`--constexpr-host=jit|mizu`).

### Dual-stage `constexpr` functions, deduced `constexpr type T`, and generics

Creek adds **no** `<T>` template syntax:

- **Dual-stage `constexpr` functions:** A `constexpr` function can be called at both compile time and runtime (annotate `[[creek::comptime_only]]` when a value function must forbid runtime calls).
- **Deduced leading `constexpr type T` parameters:** Leading `constexpr type T` parameters are deduced automatically from the runtime arguments (`pick_max(3, 9)` deduces `T = int`, `pick_max(3, 4.5)` is diagnosed as a type conflict) and can still be passed explicitly (`pick_max(double, 3, 4.5)`).
  This lets named functions have explicit, readable generic return types (`T pick_max(constexpr type T, T a, T b)`) without `auto` return types.
- **Generic `auto` and pattern parameters:** Function parameters also accept `auto`, `const auto[]`, and generic type-constructor patterns (`creek::Option(auto)`, `const Box(auto) *`, `creek::Result(auto, int)`).
- **Type aliases & constructors:** `constexpr type Alias = TypeExpr;` is Creek's left-to-right compile-time type alias alongside C23 `typedef`, and `constexpr type Vec(constexpr type T) { return struct { ... }; }` constructs memoized generic types.

```c
#include <stdio.h>

constexpr int fib(int n) {
	if (n <= 1) return n;
	return fib(n - 1) + fib(n - 2);
}

constexpr int F8 = fib(8);
static_assert(F8 == 21);

T pick_max(constexpr type T, T a, T b) {
	return a > b ? a : b;
}

constexpr type Vec(constexpr type T) {
	return struct {
		T *data;
		size_t len;
	};
}

constexpr type IntVec = Vec(int);

int main(void) {
	int sum10 = constexpr {
		int acc = 0;
		for (int i : 1..=10) acc += i;
		return acc;
	};

	int m1 = pick_max(4, 9);               // T deduced as int
	double m2 = pick_max(double, 3, 4.5);  // explicit T = double
	int item = 42;
	IntVec v = { .data = &item, .len = 1 };

	printf("F8=%d sum10=%d max=%d,%.1f v=%d\n", F8, sum10, m1, m2, *v.data);
	return 0;
}
```

### Compile-time validity probes (`compiles`)

`compiles(expr)`, `compiles(type_name)`, and `compiles { ... }` evaluate at compile time to `1` if the enclosed code compiles cleanly and `0` otherwise, rolling back all diagnostics and side effects:

```c
#include <stdio.h>

int combine(constexpr type T, T a, T b) {
	constexpr if (compiles(a & b)) {
		return (int)(a & b);
	} else constexpr if (compiles(a + b)) {
		return (int)(a + b);
	} else {
		return -1;
	}
}

int main(void) {
	static_assert(compiles(1 + 2) == 1);
	static_assert(compiles(no_such_symbol) == 0);
	printf("%d %d\n", combine(6, 3), combine(12.0, 30.0));
	return 0;
}
```

### Ergonomic `constexpr for` and attribute reflection

`constexpr for` unrolls at compile time in functions, structs, `enum union`s, and file scope over integer ranges (`0..<N`, `1..=N`), record fields (`creek::fields(T)`), enum/`enum struct`/`enum union` variants (`creek::enumerators(E)`), and function parameters (`creek::parameters(fn)`).
Access fields through a handle `f` with `creek::field(obj, f)` or qualified UFCS `obj.creek::field(f)` / `ptr->creek::field(f)` (addressable and `const`-preserving), and inspect custom attributes directly with `creek::has_attribute(Target, Attr)` and `creek::get_attribute(Target, Attr)`:

```c
#include <stdio.h>

[[creek::attribute(creek::target::field)]]
struct Inspect {};

struct Player {
	[[Inspect]] int hp;
	double speed;
};

int main(void) {
	Player pl = { .hp = 100, .speed = 2.5 };
	Player *pp = &pl;
	int int_sum = 0;
	int inspected = 0;

	constexpr for (auto f : creek::fields(Player)) {
		constexpr if (creek::has_attribute(f.entity, Inspect)) {
			inspected += 1;
		}
		constexpr switch (f.type) {
			case int => {
				pp->creek::field(f) += 25;
				int_sum += pl.creek::field(f);
			}
			default => {}
		}
	}

	printf("int_sum=%d inspected=%d\n", int_sum, inspected);
	return 0;
}
```

---

## 6. Modules (`export`, `import`, & `export import`) — Prefer `.ck` Modules Over Headers

In Creek code, **`.ck` files are first-class modules**.
You do not need to split your own Creek libraries into `.h`/`.hk` header + source pairs—just `export` the public API from a `.ck` file and `import` it directly.
Headers (`.h`/`.hk`) are only needed when interoperating with external C/C++ libraries or shipping precompiled binaries without `.ck` source.

- **Private by default:** Top-level and namespace declarations in `.ck` files are module-private unless marked `export` (`_Export` in strict C23).
  `export namespace` and `export struct` propagate `export` recursively to their members; `static` opts back to private.
- **Single compilation & diamond deduplication:** `import "math.ck";` (or extensionless `import "math";`, or `import "math.ck" as m;`) compiles the module once per canonical path in the shared ECRS store, exposes only its `export`ed symbols, types, `constexpr type` constructors & aliases, generics, overloads, namespaces, and attributes, and never leaks preprocessor macros.
- **Transitive re-exports (`export import`):** Use `export import "sub.ck";` or `export import "sub.ck" as sub;` inside a facade module to transitively re-export a dependency's public surface while keeping plain `import`s strictly module-private.

**Module (`math_mod.ck`):**

```c
export constexpr int SCALE = 10;

int internal_helper(int x) { return x + 1; } // module-private

export int add_scaled(int a, int b) {
	return (a + b) * SCALE;
}

export T max_of(constexpr type T, T a, T b) {
	return a > b ? a : b;
}

export struct Vec2 {
	int x = 0;
	int y = 0;
	int sum(const Self *self) { return self->x + self->y; }
};
```

**Caller (`app.ck`):**

```c
#include <stdio.h>
import "math_mod" as m;

int main(void) {
	m::Vec2 v = { .x = 3, .y = 4 };
	printf("%d %d %d\n", m::add_scaled(2, 3), m::max_of(7, 12), v.sum());
	return 0;
}
```

### Importing DOIR modules and external C headers

`import` also imports native `.doir` modules (`import "helper.doir" as h;`) and macro-free promoted C headers (`import <stdio.h> as c;`, `import "third_party.h" as lib;`), and `--emit-doir-module` exports a `.ck` module or header as a standalone `.doir` module.

---

## 7. Namespaces, `->` Mutating UFCS, `using` Composition, & C++ ABI Interop

### Namespaces, explicit `using`, and `.` vs `->` UFCS

- `namespace a::b { ... }` nests and reopens cleanly; `namespace alias = a::b;` aliases a namespace; `using a::b::sym;` imports a single symbol into lexical scope (wildcard `using namespace` is intentionally omitted for readability at a glance); `constexpr type Alias = Type;` (or C23 `typedef`) aliases types.
- **Types are namespaces:** Free functions, constants, nested types, and `constexpr type` aliases live directly inside a `struct`/`union`/`enum struct`/`enum union` body (`Self` names the enclosing type).
- **Read-only `.` vs. mutating `->` UFCS:** Every call site signals at a glance whether a receiver can be mutated:
  - `x.f(args...)` on a value receiver calls read-only functions (`const T *` or by-value `T`).
  - `x->f(args...)` on a non-`const` lvalue receiver is **required** to call mutating functions (`T *`); `x->field` remains an error on non-pointers so `->` on values is unambiguously a mutating UFCS call.
  - On optional chains, `opt?.read()` calls read-only functions and `opt?->mutate()` calls mutating functions.
  - On a raw pointer `T *p`, `p.fn()` never implicitly dereferences `p` (use `p->fn()`).
  - Qualified UFCS `x.ns::f(args...)` / `x->ns::f(args...)` disambiguates directly.

```c
#include <stdio.h>

struct Counter {
	int value = 0;

	int read(const Self *self) { return self->value; }
	void add(Self *self, int delta) { self->value += delta; }
};

int main(void) {
	Counter c = { .value = 10 };
	c->add(5);                  // mutating UFCS uses `->`
	// c.add(5);                // compile error: mutating UFCS requires `->`
	// c->read();               // compile error: non-mutating UFCS uses `.`
	printf("%d\n", c.read());   // read-only UFCS uses `.`
	return 0;
}
```

### Struct composition via value `using` fields

Instead of class inheritance, prefix an embedded **value** `struct`/`union` field with `using` (pointer `using` fields are disallowed so `.` never hides a pointer dereference).
It keeps exact C layout with zero vtable or implicit pointer upcast, promotes fields and type-namespace functions, flattens designated initializers across value chains, and projects receivers automatically.
Resolve sibling collisions explicitly with qualified UFCS (`hero.Health::label()`):

```c
#include <stdio.h>

struct Health {
	int hp = 100;
	int label(const Self *self) { return self->hp * 10; }
};

struct Armor {
	int shield = 50;
	int label(const Self *self) { return self->shield * 10; }
};

struct Hero {
	using Health h;
	using Armor a;
};

int main(void) {
	Hero hero = { .hp = 12, .shield = 8 };
	printf("%d %d\n", hero.Health::label(), hero.Armor::label());
	return 0;
}
```

### Direct C++ ABI interoperability & explicit RAII

External-linkage functions and globals inside namespaces or type blocks automatically mangle with the target C++ ABI (Itanium on Linux SysV; MSVC on Windows x64).
All C++-interop attributes live under `[[creek::cxx::*]]` (with `namespace cxx = creek::cxx;` aliasing):

| Attribute / Helper | Effect |
| --- | --- |
| `[[creek::cxx::class]]` | Mangles a `struct` as C++ `class` (MSVC `class` vs `struct` distinction). |
| `[[creek::cxx::method(TYPE)]]` / `[[creek::cxx::static_method]]` | Opts an out-of-line function into member mangling or forces `static` member mangling. |
| `[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]`, `creek::move(&x)` | Encodes C++ lvalue (`T &`) / rvalue (`T &&`) references; `creek::move(&x)` transfers ownership (verified by DOIR `V-Move`) and selects rvalue overloads. |
| `[[creek::cxx::constructor]]`, `copy_constructor`, `move_constructor`, `destructor`, `non_trivial` | Mangles special members (`C1`/`C2`/`D1`/`D2` & `??0`/`??1`) and non-trivial `sret`/indirect ABI (plain by-value passing is rejected; use `creek::move(&x)` or `&x`). |
| `[[creek::cxx::template]]` | Placed on a `constexpr type` constructor to mangle as a C++ class template specialization. |
| `[[creek::cxx::vtable]]`, `[[creek::cxx::virtual]]`, `creek::cxx::vtable_pointer(&obj)` | Emits Itanium vtable (`_ZTV`) + RTTI (`_ZTI`/`_ZTS`) and virtual dispatch. |
| `[[creek::cxx::noexcept]]` | Marks non-unwinding (`std.symbols.mark_no_unwind`) to elide landing pads. |
| `[[creek::export_specialization(Args...)]]` / `[[creek::instantiate(Args...)]]` | Explicitly instantiates (and optionally exports) a C++-mangled function template specialization. |
| `[[creek::unmangled]]` / `[[creek::link_name("sym")]]` | Emits an unmangled `extern "C"` symbol or explicit linker name. |

Creek **never** hides destructor calls: clean up C++ RAII values explicitly with `defer guard->destroy();` or `error defer guard->destroy();` (automatically exception-safe across throwing C++ calls on ELF64 Linux x86-64).
Static warnings catch missing cleanup, early exits before cleanup, discarded RAII temporaries, and raw bitwise copies of non-trivial types.

---

## 8. Built-In Unit Tests (`unittest` & `creek test`)

`unittest "name" { ... }` (runtime) and `constexpr unittest "name" { ... }` (compile time) lower to DOIR ECRS `unit_test` functions, omitted with zero overhead in normal builds and executed via `creek test <files>` with `creek::expect(cond)`:

```c
#include <stdio.h>

constexpr int ct_square(int x) { return x * x; }
int rt_add(int a, int b) { return a + b; }

unittest "runtime addition" {
	creek::expect(rt_add(20, 22) == 42);
}

constexpr unittest "compile-time square" {
	creek::expect(ct_square(6) == 36);
}

int main(void) {
	printf("%d\n", rt_add(20, 22));
	return 0;
}
```

```sh
./bin/creek test math_tests.ck
# PASS runtime addition
# PASS compile-time square
# creek test: 2 passed, 0 failed
```

---

## 9. Direct DOIR Interop (`doir::`, `language`) & Custom Attributes (`CK-Attr`)

### `doir::` passthrough, inline assembly, `language`, and raw strings (`"""..."""`)

The built-in `doir::` root maps `::` to any public DOIR namespace or symbol (`doir::std::*`, `doir::std::meta::*`, `doir::std::attributes::*`, `doir::std::meta::builder::*`, `doir::compiler::*`, `doir::machine::*`, `doir::x64::*`), and `language "doir" { ... }` or `language "doir" """..."""` splices raw DOIR IR directly into file, namespace, or function scope (with automatic local variable bridging).
Combine `register const T acc = expr;` (pure SSA binding) with `doir::compiler::assembler::pin_register` and `doir::x64::*` emitters to write native inline assembly directly in Creek:

```c
namespace x64 = doir::x64;
namespace reg = doir::machine;
namespace asm_ = doir::compiler::assembler;

unsigned long asm_square(unsigned long x) {
	register const unsigned long acc = x;
	asm_::pin_register(unsigned long, acc, reg::rdi);
	x64::imul_gpr(reg::rdi, reg::rdi, reg::rdi);
	return acc;
}
```

Other languages (`language "glsl" { ... }` or `language "glsl" """..."""` when guest code has unbalanced braces) emit ECRS `LanguageBlock` entities for DOIR's foreign-language frontends.

Creek also adopts DOIR's multi-quote raw string literals (`"""..."""`, `""""...""""`, etc.) everywhere a string literal is accepted in `.ck` mode — with no escape decoding, no comment stripping, no `#` directive interpretation, and no macro expansion inside the literal:

```c
const char *regex = """\d+\.\d+""";
const char *nested = """"contains """ triple quotes"""";
const char *trailing = """ends with a quote""""; // -> `ends with a quote"`

language "c" """int f() { return '}'; }"""
```

### Extensible custom attributes (`[[creek::attribute(targets, policy)]]`)

Opt declarations into C23 `[[...]]` attribute syntax across three unified ECRS forms:

1. **Form A — Data / Marker `struct`:** Empty structs lower to `std.meta.attributes.mark`; field-bearing structs lower to `std.meta.attributes.set` (positional or `.field = expr` arguments).
2. **Form B — Active `constexpr void` hook:** Runs at compile time taking `doir::std::meta::entity` (supports `unique`, `last_wins`, and `repeatable` policies).
3. **Form C — `type_use` transformer (`constexpr type`):** Transforms declarator types (`int * [[my::nonnull]] p`) using `doir::std::types::distinct_copy(T)`.

Use `[[creek::ecrs(DoirAttrType, ...)]]` to attach raw DOIR attributes directly, `[[creek::abi(...)]]` / `[[creek::mangler(...)]]` / `[[creek::section(...)]]` / `[[creek::optimize(...)]]` / `[[creek::switch_policy(...)]]` / `[[creek::compile_for(...)]]` / `[[creek::panic_handler]]` / `[[creek::move_only]]` to customize lowering and runtime policies directly, query attributes cleanly with `creek::has_attribute(Target, Attr)` / `creek::get_attribute(Target, Attr)` (or `doir::std::attributes::*`), and share them across `.ck` modules via `export`.

---

## 10. Overloading, Safe Operators, `operator<=>`, and Lambdas

### Overload sets and default arguments

Functions overload by default in Creek mode across global scope, namespaces, and type blocks, support trailing `constexpr` default parameters (`int connect(const char *host, int port = 8080)`), generic type-constructor patterns (`creek::Option(auto)`, `const Box(auto) *`, `creek::Result(auto, int)`), `constexpr` aggregate/slice/`enum union` globals, compile-time `creek::type_name(T)`, and `creek::overload_set(...)` (0 or more arguments, flattening existing sets) for explicit compile-time overload sets.

### Safe operator overloading & `operator<=>` comparison synthesis

Operators are ordinary free functions (`operator+`, `operator[]`, `operator[]=`, `operator()`, `operator==`, `operator<=>`, `operator for`, `operator next`, explicit cast `operator T`, etc.).
To uphold the **No hidden execution** law, Creek intentionally forbids overloading `operator&&`, `operator||`, `operator,`, `operator.`, and `operator.=`, and conversion operators (`operator double`) are **explicit-cast only** (`(double)m`).
Defining `operator==` automatically synthesizes `!=`, and defining three-way `operator<=>` (returning an `int` `< 0`, `0`, or `> 0`) automatically synthesizes `<`, `<=`, `>`, and `>=`:

```c
struct Version {
	int major;
	int minor;

	bool operator==(const Self *a, Version b) {
		return a->major == b.major && a->minor == b.minor;
	}

	int operator<=>(const Self *a, Version b) {
		if (a->major != b.major) return a->major < b.major ? -1 : 1;
		if (a->minor != b.minor) return a->minor < b.minor ? -1 : 1;
		return 0;
	}
};
```

### Lambdas and `creek::FunctionReference`

Lambdas read identically to ordinary Creek functions with a `[captures]` list prepended (`[captures] [Ret [self]] [(params)] { ... }`, supporting explicit captures and local `[&]`; default `[=]` is omitted for readability), compiling to zero-overhead value-type closures with no hidden heap allocation.
By-value captures follow C's default-mutable rule unless qualified `const` (`[const scale]`), and Creek automatically detects whether a closure mutates its by-value captures so read-only closures match `creek::FunctionReference(Ret(Params...) const)` while mutating closures require `creek::FunctionReference(Ret(Params...))`:

```c
#include <stdio.h>

int apply_twice(creek::FunctionReference(int(int) const) fn, int x) {
	return fn(fn(x));
}

int main(void) {
	int bias = 3;
	auto sq   = [](int x) { return x * x; };
	auto addb = [bias](int x) { return x + bias; };
	auto fib  = [] int self(int n) { return n <= 1 ? n : self(n - 1) + self(n - 2); };
	auto acc  = [total = 0](int v) { total += v; return total; };

	int (*c_fn)(int) = sq;               // Captureless lambdas decay to plain C function pointers.
	int r1 = apply_twice(addb, 10);      // Non-owning read-only view (no heap allocation).
	printf("c_fn=%d r1=%d fib=%d acc=%d,%d\n", c_fn(5), r1, fib(7), acc(4), acc(6));
	return 0;
}
```

---

## 11. Putting It All Together

Here is a complete Creek program combining headerless fixed-width integers, prefix `T[N]`, defaults, `enum struct`, inline-struct `enum union`, `or (auto e)`, `error defer`, slices `T[]`, `->` mutating UFCS, `constexpr for` + `creek::has_attribute`/`get_attribute`, and `unittest`:

```c
#include <stdio.h>

namespace stats {
	[[creek::attribute(creek::target::type)]]
	struct report_ready {};

	[[creek::attribute(creek::target::field)]]
	struct unit {
		int scale;
	};

	[[stats::report_ready]]
	struct Summary {
		[[stats::unit(100)]] int total = 0;
		int count = 0;

		void add(Self *self, int v) {
			self->total += v;
			self->count += 1;
		}

		int scaled_total(const Self *self) {
			int factor = creek::get_attribute(Summary::total, stats::unit).scale;
			return self->total * factor;
		}
	};

	int sum_slice(const int[] items) {
		int acc = 0;
		for (auto x : items) acc += x;
		return acc;
	}
}

static_assert(creek::has_attribute(stats::Summary, stats::report_ready));

unittest "summary calculations" {
	int[5] data = { 1, 4, 9, 16, 25 };
	int total = stats::sum_slice(data);
	stats::Summary summary = { .total = total, .count = (int) creek::length(data) };

	creek::expect(total == 55);
	creek::expect(summary.scaled_total() == 5500);
}

int main(void) {
	int[5] data = { 1, 4, 9, 16, 25 };
	const int[] view = data;
	stats::Summary summary = {};
	for (auto x : view) summary->add(x);

	int field_sum = 0;
	constexpr for (auto f : creek::fields(stats::Summary)) {
		field_sum += summary.creek::field(f);
	}

	int third = view.at(2) or -1;
	printf("count=%d sum=%d scaled=%d third=%d field_sum=%d\n",
		summary.count, summary.total, summary.scaled_total(), third, field_sum);
	return 0;
}
```

For full formal semantics and grammar rules, see [creek.spec.md](creek.spec.md) and [creek.peg](creek.peg).
