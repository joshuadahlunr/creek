# Creek Language Specification

> **Guiding Principle:** Creek is a **10x simpler C++** that is **100% backwards compatible with ISO C23** (`ISO/IEC 9899:2024`), as **ABI-compatible with C++** as possible, and stays strictly inside C's **"no hidden" space** while delivering modern systems ergonomics in place inside a single shared `libECRS` store.

## Guiding Laws of Creek

Every feature, syntax form, and semantic rule in Creek must satisfy all seven laws:

1. **One language, no hidden modes.**
   `.c` and `.h` files compile as strict ISO C23; `.ck` and `.hk` files compile as Creek.
   Inside `.ck`, a declaration or expression means the exact same thing everywhere—there are no compiler flags or mid-file attributes that invert mutability or overloading semantics.
2. **No hidden execution.**
   Creek never synthesizes hidden destructors, copy/move constructors, heap allocations, implicit user-defined conversions, code execution behind plain `x.field`, or short-circuit-breaking `&&`/`||` overloads.
3. **Readability at a glance.**
   Any line can be read cold in a diff without IDE tooltips: named functions declare explicit return types, mutating UFCS calls require `->` (`v->push(x)`), `.` never dereferences a pointer (`using` fields are embedded values only), diverging `or` exits stay at statement/initializer/assignment level, target-typed struct `{ ... }` requires designated `.field = val`, `const char *` is always pointer semantics, and wildcard `using namespace` is omitted.
4. **One canonical way per job.**
   Beyond what ISO C23 mandates for backwards compatibility, Creek avoids duplicate syntaxes for the same concept (C23 `(Type){ ... }` plus target-typed `{ ... }`, explicit `return` in functions, `constexpr type` aliases, and inline struct payloads for multi-field `enum union` variants).
5. **C++ ABI compatibility is an explicit boundary.**
   Itanium SysV and MSVC Win64 mangling, references, split constructors/destructors, templates, and vtables live cleanly behind `[[creek::cxx::*]]` and explicit `defer`/`error defer` cleanup, never leaking C++ complexity into ordinary Creek semantics.
6. **Declaration mirrors use, uniformly.**
   `enum` / `enum struct` / `enum union`, `T[N]` / `T[]`, `Point;` / `Circle(int);` / `Rect { int w; int h; };`, and `or (auto e)` / `error defer (auto e)` follow one uniform shape across definitions, construction, and pattern matching.
7. **Everything is customizable (explicitly, locally, and visibly).**
   Every compiler mechanism, runtime policy, ABI boundary, and library protocol—error propagation (`operator error` / `operator or`), iteration (`operator for` / `operator next`), operators, panic handlers, allocators, calling conventions, manglers, sections, optimization schedules, switch lowering policies, embedded languages, and targets—can be replaced or extended in user code without introducing hidden modes, hidden runtime execution, or unreadable call sites.

---

## 1. Dialect Model and C23 Compatibility

- **[C-Superset] Strict ISO C23 Superset:**
  Every strictly conforming ISO/IEC 9899:2024 (C23) translation unit compiles with identical semantics under Creek's C23 mode without requiring source modifications.
- **[C-Dialect] File Extension and Mode Selection:**
  - `.c` and `.h` files default to **strict C23 mode** (`--std=c23`).
  - `.ck` and `.hk` files default to **Creek mode** (`--std=creek`).
  - Passing `--std=creek` enables Creek syntax and keywords in `.c`/`.h` files; passing `--std=c23` restricts `.ck`/`.hk` files to strict C23 syntax and keywords.
  - Predefined macros: Creek defines `__STDC_VERSION__` as `202311L`, `__CREEK__` as `1`, and `__CREEK_EXTENSIONS__` as `1` in both modes (since underscore aliases are always active), and defines `__CREEK_DIALECT__` as `1` when Creek dialect mode (`.ck`/`.hk` or `--std=creek`) is active.
  - Headerless standard integer aliases: in Creek mode, `size_t`, `ptrdiff_t`, `intptr_t`, `uintptr_t`, `int8_t`, `int16_t`, `int32_t`, `int64_t`, `uint8_t`, `uint16_t`, `uint32_t`, and `uint64_t` are predeclared with ABI-exact target types (compatible with re-inclusion of `<stddef.h>` / `<stdint.h>`).
  - Implicit tag-as-type: in Creek mode, `struct Foo`, `union Bar`, `enum Baz`, `enum struct Color`, and `enum union Shape` automatically bind `Foo`, `Bar`, `Baz`, `Color`, and `Shape` in the ordinary type namespace without requiring `typedef`.

### Keyword Partition

| Category | Keywords | Availability |
| --- | --- | --- |
| C23 standard | `alignas`, `alignof`, `auto`, `bool`, `break`, `case`, `char`, `const`, `constexpr`, `continue`, `default`, `do`, `double`, `else`, `enum`, `extern`, `false`, `float`, `for`, `goto`, `if`, `inline`, `int`, `long`, `nullptr`, `register`, `restrict`, `return`, `short`, `signed`, `sizeof`, `static`, `static_assert`, `struct`, `switch`, `thread_local`, `true`, `typedef`, `typeof`, `typeof_unqual`, `union`, `unsigned`, `void`, `volatile`, `while` | Always reserved |
| C23 underscore | `_Alignas`, `_Alignof`, `_Atomic`, `_BitInt`, `_Bool`, `_Complex`, `_Decimal32`, `_Decimal64`, `_Decimal128`, `_Generic`, `_Imaginary`, `_Noreturn`, `_Static_assert`, `_Thread_local` | Always reserved |
| Creek extensions | `compiles`, `defer`, `export`, `import`, `language`, `namespace`, `operator`, `or`, `type`, `unittest`, `using` | Reserved in Creek mode (`.ck`/`.hk`, `--std=creek`); ordinary identifiers in strict C23 mode |
| Creek safe aliases | `_Compiles`, `_Defer`, `_Error`, `_Export`, `_Import`, `_Language`, `_Namespace`, `_Operator`, `_Type`, `_Unittest`, `_Using` | Always reserved (ISO C reserves leading `_` + uppercase for implementations), allowing Creek extensions in strict `.c`/`.h` files |
| Contextual | `as`, `error`, `next` | `as` is recognized only immediately after `import "..."` / `import <...>`; `error` is recognized only immediately before `defer` (`error defer`); `next` is recognized only immediately after `operator` (`operator next`); all three remain ordinary identifiers everywhere else |

Creek reuses C23's own `constexpr` for all compile-time evaluation and C23's own `const` for immutability—there are no duplicate `comptime`, `constant`, `mut`, or `mutable` keywords.
C23 `<iso646.h>` remains an ordinary opt-in header in strict C23 mode; in Creek mode, `or` is reserved as Creek's dedicated `Option`/`Result`/pointer error-handling and fallback keyword (`||` stays strictly C23 boolean logical OR).

---

## 2. Built-in C23 Preprocessor

- **[PP-C23] Full C23 Translation Phases 1–4:**
  Creek implements a native `-betterC` D C23 preprocessor supporting physical line splicing (`\` + newline), comment stripping, tokenization, `#include <...>` / `#include "..."`, C23 `#embed`, object-like and function-like `#define` (including variadic `...`, `__VA_ARGS__`, and C23 `__VA_OPT__`), `#` stringification, `##` token pasting, `#undef`, `#if` / `#ifdef` / `#ifndef` / `#elif` / `#elifdef` / `#elifndef` / `#else` / `#endif`, `#line`, `#error`, C23 `#warning`, `#pragma`, and `#pragma once`.
  An external host preprocessor (`cc -E`) is never required for normal compilation and is used only as a differential test oracle or explicit opt-in diagnostic fallback.
- **[PP-Origin] Macro-Expansion Provenance in ECRS:**
  Every preprocessed byte range carries a source-origin handle in the shared ECRS store recording its spelling location, macro-expansion parent, and `#include` stack.
  Diagnostics emitted through `libdiagnose` render the primary error span alongside the macro call site and definition spans.
- **[PP-Headers] Opportunistic Header-to-DOIR-Module Promotion:**
  In Creek code, `.ck` modules imported with `import` (§5.7) are the primary unit of reuse; headers (`.h`/`.hk`) remain essential for interop with C/C++ libraries and precompiled binaries shipped without `.ck` sources.
  Top-level `#include` directives (at file or namespace scope, outside braces or declarations) targeting include-guarded headers (`#pragma once` or classic `#ifndef GUARD / #define GUARD ... #endif`) are automatically promoted into reusable DOIR modules inside the shared ECRS store, keyed by `(canonical_path, target, dialect, queried_external_macros)`.
  During candidate header preprocessing, Creek tracks the exact external macros the header queries (`#ifdef _GNU_SOURCE`, feature-test macros, etc.) so translation units sharing the same relevant configuration share one DOIR module entity without re-parsing.
  Unguarded, non-top-level, or non-self-contained fragment headers (such as `<assert.h>`, X-macro tables, or internal libc `<bits/*>` fragments that rely on caller state) transparently fall back to textual `#include`.
  Plain `#include` preserves flat transitive C visibility and deduplicates identical `extern` prototypes onto canonical DOIR entities (preventing `WF-Unique` collisions).
  Promoted header modules start in-memory inside the shared ECRS store and serialize directly as pure-ECRS `.bin.doir` archives (storing `PromotedHeader`, `HeaderMacros`, `HeaderExports`, and `HeaderDoirRoot` components with zero sidecar files) under DOIR's `--module-root`.
- **[PP-MacroPromote] Tiered Automatic Macro Promotion to Comptime:**
  Every promoted header module attaches a `HeaderMacros` export table (replayed into `#include` callers so `#ifdef`, `#if`, `#undef`, and strict C23 expansion remain exact) and automatically promotes eligible public macros into first-class `export`ed DOIR declarations:
  - **Tier 1 (Constant object-like macros):** Literals, constant arithmetic/bitwise expressions, casted constants, null/sentinel pointers, strings, and constant initializers promote to `export`ed DOIR `comptime` constants.
  - **Tier 2 (Type, symbol, and accessor aliases):** Type-name macros promote to `export`ed DOIR `type` aliases, symbol aliases promote to DOIR aliases, and runtime accessors (such as `errno` or `MB_CUR_MAX`) promote to zero-arg `always_inline` DOIR accessors for `import` / `.doir` callers while `#include` preserves C lvalue expansion.
  - **Tier 3 (Pure expression function-like macros):** Side-effect-free value macros (such as `S_ISDIR`, `BIT`, `ALIGN_UP`, `MIN`, `INT64_C`) promote to polymorphic `always_inline` DOIR functions taking `comptime type` parameters, evaluable at both compile time (`C-Call`) and runtime.
  - **Tier 4 (Type-taking macros):** Function-like macros whose parameters appear strictly in `type_name` positions promote to DOIR functions taking `comptime T: type`.
  - **Tier 5 (Textual/syntactic macros):** General `#`/`##` codegen, control-flow/grammar fragments, unquoted field-name macros (`offsetof`), and caller-scope captures remain in `HeaderMacros`.
  - **Collision rule (`WF-Unique`):** When a macro shares a name with an exported C declaration in the same header (such as `stderr` or `strchr`), the C declaration keeps the DOIR module name and the macro remains in `HeaderMacros`.
- **[PP-Limits] Bounded Expansion:**
  Include nesting depth, macro expansion depth, and expanded token counts are bounded by named limits enforced with explicit diagnostics rather than stack overflow or unbounded allocation.

---

## 3. Canonical `libparse` Grammar and Context-Sensitive Disambiguation

- **[SYN-PEG] Single Canonical `libparse` Grammar (`creek.peg`):**
  [creek.peg](creek.peg) is the single executable `libparse` PEG + Pratt grammar for C23 + Creek syntax (including GNU system-header syntax such as `__attribute__`, `__restrict`, `__extension__`, `__asm__` symbol renames, and `__builtin_va_list`), loaded directly at compile time via `parse.peg` and executed by `parse.vm.parseInto` directly into the shared `ecrs.context.Context` as a lossless ECRS CST (`parse.cst`).
  Keeping `libparse` purely context-free preserves `libparse`'s incremental reparsing, cut/commit recovery, and typo repair without modifying `libparse`.
- **[SYN-Semi] Standard C Semicolons, Multi-Line Chaining, and Trailing Commas:**
  Statements, declarations, imports, `using` declarations, `static_assert`s, expression `=>` switch arms, struct/union members, `enum union` variants, and `struct`/`union`/`enum`/`enum struct`/`enum union` type definitions end with mandatory `;` in both strict C23 and Creek modes—eliminating newline-continuation ambiguity and allowing unrestricted multi-line `.`, `->`, `?.`, and `?->` chaining across lines.
  - Every non-`void` function (and every `constexpr { ... }` value block) returns via explicit `return expr;`—there are no implicit tail returns without `;`.
  - Trailing commas are accepted in Creek mode on function parameter lists (`int add(int a, int b,)`), call argument lists (`add(1, 2,)`), type-constructor argument lists (`creek::Option(int,)`), struct/variant pattern argument lists, and braced initializers (rejected on parameter/call lists in strict C23 mode).
- **[SYN-Typedef] Post-Parse C Context-Sensitive Disambiguation:**
  Because C's grammar depends on whether an identifier names a type in the active lexical scope, `libparse` parses unambiguous structural nodes and a thin post-parse semantic pass over the ECRS CST consults the lexical symbol table to disambiguate C's four typedef-sensitive points:
  1. `T * x` inside a block: declaration of pointer `x` when `T` resolves to a type (or `constexpr type` constructor), otherwise multiplication expression `T * x`.
  2. `T (x)` inside a block: declaration of `x` with parenthesized declarator when `T` is a type, otherwise function call `T(x)`.
  3. `(T) - x`, `(T) + x`, `(T) * x`, `(T) & x`: cast of unary expression when `T` is a type name, otherwise binary operator applied to parenthesized expression `(T)`.
  4. `f(T, x)`: passing a type argument (including bare derived types such as `Tag *`, `const Tag`, `Tag[]`, `int[4]`, `Vec(int) *`) to a Creek `constexpr type` parameter when `T` resolves to a type in scope.
  Keyword-free Creek expression and declaration extensions (`CK-LabeledBlock`, `CK-ScopedCond`, `CK-SwitchExpr`, `CK-RangeFor`, `CK-EnumStruct`, `CK-EnumUnion`, `CK-Slice`, `CK-PrefixArray`, `CK-TypeNamespace`, `CK-UFCS`, `CK-DefaultField`, `CK-TargetInit`, `CK-Lambda`) are gated to Creek dialect mode so `.c`/`.h` files remain strictly ISO C23 unless explicit underscore aliases are used.
  In `creek.peg`, lambda expressions (`[...]`) disambiguate from C23 attributes (`[[...]]`) with a single lookahead (`!'[['`), and `.` / `->` accept Creek-only keywords (`f.type`, C struct fields named `.type` or `.namespace`) via `&CreekOnlyKeywords RawIdentifier h`.

---

## 4. ISO C23 Semantics and Lowering Through `creek.doir`

Rather than duplicating C23 lowering mechanics across the D frontend, Creek emits calls to a small DOIR library (`doir/creek.doir`, namespace `creek`) inside the shared ECRS store, and DOIR's tower lowers `creek.*` onto `std.*` and the active target backend (`L-Tower`, `L-Lower`):

- **Target-aware scalar and extended numeric types (`creek.types.*`):** Standard C23 integer widths (`bool`, `char`, `short`, `int`, `long`, `long long`, signed/unsigned) are defined as target-parameterized comptime aliases in `doir/creek.doir` over DOIR `std.u1`, `std.i8`–`std.i64`, and `std.u8`–`std.u64` (LP64 on Linux x86-64).
  IEEE-754 `_Float16` (`f16`), `float`/`_Float32`, and `double`/`_Float64`/`_Float32x` map to `std.f16`, `std.f32`, and `std.f64`; `long double`/`_Float64x`/`_Float128` (`f80`), `__int128`, and `_Complex` map onto DOIR's extended numeric types and helpers in `creek.doir`.
  ISO C23 `_BitInt(N)` (`1..4096` bits, including `wb`/`WB`/`uwb`/`UWB` literals, `BITINT_MAXWIDTH`, and exact N-bit masking/sign-extension) lowers directly onto DOIR's `std.arbitrarily_sized_integers.integer(N, is_signed)` and polymorphic `std.add`/`std.subtract`/`std.multiply`/`std.divide`/`std.remainder`/`std.negate`/`std.bitwise_*`/`std.is_*` dispatchers (target-adaptive 64-bit or 32-bit limbs matching SysV psABI layout).
  Built-in freestanding headers provide full ISO C23 `<stddef.h>` (`nullptr_t`, `unreachable()`), `<limits.h>` (`BITINT_MAXWIDTH`, `*_WIDTH`), `<stdbit.h>` (all 14 `stdc_*` families and endianness macros), and `<stdckdint.h>` (`ckd_add`, `ckd_sub`, `ckd_mul`).
- **C23 operators, promotions, and conversions (`creek.ops.*`):** Integer promotion, usual arithmetic conversions, scaled pointer arithmetic, short-circuit `&&`/`||` and ternary `?:` (via DOIR `block` arguments, `B-Inline`), pre/post `++`/`--`, compound assignments, `__builtin_offsetof`, `__builtin_trap`, `__builtin_unreachable`, and explicit/implicit casts lower directly to `std` primitives.
- **Aggregates, enums, bitfields, and alignment:**
  `struct` and `union` lower to DOIR aggregate types (`std.types.union`, `std.types.packed` for `[[gnu::packed]]`); `enum E : T` lowers to its underlying integer type `T` (or ABI-selected integer type when omitted).
  Bitfield accesses emit calls to `creek.bitfield_load` / `creek.bitfield_store`, which lower in `doir/creek.doir` to shift/mask operations over backing integer storage units following the target psABI.
  `alignas(N)` / `_Alignas(N)` attaches DOIR explicit alignment constraints to types, stack slots, and static slots.
- **Memory, concurrency, and TLS:**
  Local addressable variables emit `std.stack.allocate`; VLAs emit aligned `std.stack.push`/`pop`; `volatile` emits `std.pointers.load_volatile`/`store_volatile`; `_Atomic` emits `std.atomics.*`; `thread_local` maps to `std.static.allocate_thread_local`; file-scope and `static` objects map to DOIR `.rodata`/`.data`/`.bss` static slots with full static data relocations.
- **C23 language features:**
  `nullptr` (distinct `nullptr_t` type, rejecting implicit/explicit conversion to integers and dereference), `constexpr` objects (comptime-validated read-only values), storage-class-qualified compound literals (`(static int){ 10 }`, `(static const int[]){ 3, 6, 9 }`, `(constexpr ...)` allocating in static storage per C23 N3038), `auto` type deduction (including `auto *p = &x;` and `const auto *p = &x;`), `typeof` (preserving top-level qualifiers) / `typeof_unqual` (stripping top-level qualifiers and array element `const`), UCNs (`\uXXXX`/`\UXXXXXXXX` and `u8'`/`u'`/`U'`/`L'` character literals), `[[attributes]]` (`nodiscard`, `deprecated`, `fallthrough`, `maybe_unused`, `noreturn`, `unsequenced`, `reproducible`, plus vendor/Creek attributes), empty `{}` zero-initializers, `_Generic` compile-time type dispatch, unnamed function parameters, `int f(...)` parameterless variadics, labels before declarations and at block end, and message-optional `static_assert(cond)` (`std.assert`) are all first-class C23 semantics.

---

## 5. Creek Language Extensions

### 5.1 Explicit Returns, Labeled Blocks, Scoped Conditions, and Pattern-Matching `switch`

- **[CK-Return] Explicit `return`, `creek::nothing`, and `[[noreturn]]` Divergence:**
  Every non-`void` Creek function (and every value-returning `constexpr { ... }` block) terminates with explicit `return expr;`—never an implicit tail expression without `;` (except `main`, which retains C23's implicit `return 0;`).
  - Inside `void`-returning functions, `return void_expr;` and `return creek::nothing;` are valid so generic functions over `void` compose seamlessly.
  - `creek::nothing` is a built-in `void`-typed expression (lowering to DOIR `std.nothing`).
  - Calls to `[[noreturn]]` / `_Noreturn` functions (including `creek::unreachable()`, `creek::panic([message])` which dispatches to a user-registered `[[creek::panic_handler]]` or defaults to writing to `stderr` via portable DOIR `std.os.files` and trapping at runtime or failing `std.diagnostics.assert` at `constexpr`, and `<stdlib.h>` `abort()`), `__builtin_trap()`, and `__builtin_unreachable()` are recognized as diverging expressions across `switch` arms and `or` handlers (emitting `std.halt()` and unifying cleanly with any target type).
  - Built-in `creek::assert(cond[, message])` (always-on) and `creek::debug_assert(cond[, message])` (elided at runtime when `NDEBUG` is defined) share the same `std.diagnostics.assert` / `stderr` + `std.halt` lowering.
- **[CK-LabeledBlock] Labeled Breakable Block Expressions (`B-Result`):**
  A labeled block `blk: { ... break blk expr; }` is an expression usable in initializers, assignments, `return` values, `switch` arms, and `or` fallback handlers.
  - Every value path exits via `break blk expr;` (matching `goto label` with no punctuation after `label`, resolved semantically against active enclosing labels).
  - Any `defer` registered inside `blk:` runs in LIFO order **after** `expr` is evaluated into the block's result temporary and **before** the value is handed to the enclosing expression (`B-Defer` + `B-Result`).
  - Unlabeled `{ ... }` compound blocks are statements (never value-yielding tail expressions), and `if`/`for`/`while`/`do` are statements (use C23 ternary `cond ? a : b` or `switch` for value selection, and labeled `blk: { ... }` for multi-step initialization).
- **[CK-ScopedCond] Scoped Control-Flow Initializers:**
  In Creek mode, `if`, `while`, and `switch` (classic `:` and pattern-matching `=>`) accept an optional init-statement before the condition:
  - `if (int x = lookup(); x > 0) { ... } else { ... }` — `x` is scoped across the condition, `then` branch, and `else` / `else if` chain.
  - `while (int n = pull(); n > 0) { ... }` — `n` is re-initialized and scoped per iteration across the condition and body.
  - `switch (auto v = parse(); v) { case ... => ...; }` — `v` is scoped across the scrutinee and every arm.
  - Rejected in strict C23 mode (`.c`/`.h` / `--std=c23`).
- **[CK-SwitchExpr] Pattern-Matching `switch` (`=>` Arms):**
  In Creek mode, `switch (expr) { ... }` whose arms use `=>` (`case pat => body;`, `default => body;`) is a structured, non-fallthrough pattern-matching construct usable in statement position and expression position (strict C23 `.c`/`.h` files retain classic `:` `switch` unchanged and reject `=>` arms).
  - **Arm syntax and isolation:** Each arm body is a `{ ... }` statement block, a labeled breakable block `lbl: { ... break lbl val; }`, a nested `switch` expression, a jump statement (`return ...;`, `break label;`, `continue ...;`), a type expression terminated by `;` (in type-returning `constexpr switch`), or an assignment expression terminated by `;`.
    Every arm runs inside its own isolated lexical scope and DOIR `std.run_block` so pattern bindings and arm-local `defer`s clean up per arm; arms never fall through.
  - **Statement boundary:** In statement position, a standalone `switch (...) { ... }` terminates at `}` so code like `switch (x) { case 0 => f(); } *p = 42;` never misparses `*p` as multiplication.
  - **Patterns:** Supports scalar constants (integers, characters, enumerators, floats, and unary `-`/`+`/`~`), string literals on runtime `const char[]` / `char[]` slices (`case "--help" => 1; case "-v" | "--version" => 2;`; raw `const char *` is rejected—wrap explicitly with `creek::from_cstr(p)` so pointer vs content comparison is unmistakable at a glance), inclusive (`lo..=hi`) and half-open (`lo..<hi`) ranges (bare `..` is rejected with a diagnostic pointing to `..=`/`..<`; empty or reversed ranges are compile-time errors), OR-patterns (`p1 | p2`, which forbid pattern bindings), wildcard `_`, value bindings (`case v => ...;`, mutable by default like C locals, with explicit `const v`), pointer `nullptr` and bindings (`case nullptr => ...; case p => *p;`), recursive struct destructuring (`{ .field = pat, .shorthand }`, including promoted `using` fields), **`enum`, `enum struct`, and `enum union` leading-dot patterns** requiring a leading `.` or qualified type name in `=>` `switch` (`case .None => ...;`, `case .Value(v) => ...;`, `case .Value(.Value(v)) => ...;`, `case .RED => ...;`, `case Color::GREEN => ...;`, and inline-struct patterns `case .Rect { .w, .h } => ...;` / `case .Rect { .h = hh, .w = *pw } => ...;`), and arm guards (`case pat if (cond) => ...;` with bindings in scope).
    Classic C23 `:` `switch` (`case RED:`) keeps bare enumerators unchanged.
  - **Result type:** In expression position, non-diverging arms unify under C23 usual arithmetic / composite pointer conversions, while diverging arms (`return`, labeled `break`, `continue`, `goto`, `[[noreturn]]` / `__builtin_trap()` / `__builtin_unreachable()`) unify cleanly with sibling arms.
- **[CK-SwitchMix] No Mixing `:` and `=>` Arms:**
  Mixing classic C `:` labels (`case X:` / `default:`) and pattern-matching `=>` arms (`case X =>` / `default =>`) in the same `switch` body in either order is a compile-time error.
- **[CK-SwitchBreak] No Unlabeled `break` Inside `=>` `switch`:**
  An unlabeled `break` inside a `=>` `switch` arm is a compile-time error; use a labeled `break outer;` to exit an enclosing loop or `break lbl val;` to exit an enclosing labeled block.
  `continue;` skips past `=>` `switch` to the enclosing loop.
- **[CK-SwitchExhaustive] Exhaustiveness Checking:**
  Every expression-position `=>` `switch` must be exhaustive, and statement-position `=>` `switch` over an `enum union`, `enum struct`, `enum`, or `bool` scrutinee must also cover every variant/enumerator (or both `false` and `true`)—including recursively across nested `enum union` payloads such as `creek::Option(creek::Option(int))`—or provide an unguarded catch-all (`default` or unguarded wildcard/binding).
  Guarded arms do not count toward exhaustiveness.
- **[CK-SwitchComptime] Compile-Time `constexpr switch` (`C-Splice`):**
  `constexpr switch (expr) { ... }` evaluates `expr` at compile time, selects the first matching arm, and semantically checks and lowers only the winning arm (untaken arms are syntax-checked and discarded).
  - Supports `constexpr` scalar constants (including ranges and `|`), `constexpr char[]` string slices, and `constexpr type` scrutinees (including reflection properties such as `f.type` / `p.type` / `e.payload_type`, matching bare type patterns such as `case int | long => ...;`, `case int * => ...;`, `case Tag[] => ...;`, `case int[4] => ...;`, `case Tag => ...;`).
  - In type position (such as `constexpr type Out = constexpr switch (T) { ... };` or `return constexpr switch (...) { ... };`), arms may evaluate directly to `type` values.

### 5.2 Labeled Loops and Range-Based `for`

- **[CK-LabeledLoop] Labeled Statement Loops:**
  Any `for`, `while`, or `do ... while` loop may carry a label (`outer: for (...) { ... }`) and be targeted from nested loops or `switch` arms via `break outer;` and `continue outer;` (matching `goto label` with no punctuation after `label`).
- **[CK-RangeFor] Range-Based `for` Loops:**
  In Creek mode, `for (decl : iterable) body` iterates cleanly over three kinds of sequences, supporting `break`, `continue`, `defer`, `error defer`, labels, and struct destructuring (`for ([const] auto { .index, .value } : creek::enumerate(arr))`):
  1. **Integer ranges:** `for (int i : lo..<hi)` (half-open `[lo, hi)`) and `for (int i : lo..=hi)` (inclusive `[lo, hi]`), plus pure-Creek stepped/descending `creek::range(start, stop, step = 1)`.
     Writing bare `lo..hi` produces an explicit diagnostic directing the author to `..<` or `..=`.
  2. **Fixed arrays, VLAs, and runtime slices:** `for (auto x : arr_or_slice)` binds each element by value; `for (auto *p : arr_or_slice)` and `for (const auto *p : arr_or_slice)` bind each element's address (rejecting non-`const` pointers over `const` arrays/slices).
  3. **Custom iterators / iterables:** Any `struct` implementing `operator next(Self *self) -> OptionLike` (contextual `next` after `operator`, leaving `next` usable as an ordinary identifier everywhere else; returning an `enum union` with unit `None` and payload `Value(T)`, such as `creek::Option(T)`), or implementing `operator for(const Self *self)` returning such an iterator, iterates until `operator next` returns `.None`—and may also be invoked explicitly via UFCS (`it->operator next()`, `r.operator for()`).
     Pointer bindings work on custom ranges too: `for (auto *p : value_range)` yields a zero-copy `const Item *` pointer to each yielded item, while `for (auto *p : ptr_range)` binds mutable pointers yielded by ranges returning `creek::Option(T *)` (such as `creek::reverse_mutable`).
     Pure-Creek `creek::enumerate(...)` is overloaded for both slices/arrays/VLAs and arbitrary iterables/ranges (`creek::enumerate(creek::reverse(arr))`, `creek::enumerate(creek::range(10, 0, -2))`).
  - Rejected in strict C23 mode (`.c`/`.h` / `--std=c23`).

### 5.3 Lexical `defer` and `error defer`

- **[CK-Defer] Block-Scoped Cleanup (`B-Defer`):**
  `defer stmt` and `defer { ... }` (or `_Defer` in strict C23 mode) register a cleanup action bound to the enclosing lexical block scope and lower directly to DOIR `std.defer` (`lower_defers`).
  - Active defers in exited scopes execute in strict reverse registration order (LIFO) before every scope exit: normal block end, `return`, `break`, `continue`, or `goto` leaving the scope.
  - For `return expr;`, `expr` is evaluated first into the return temporary, then all active defers run, then the function returns that value.
  - A `defer` inside an unreached branch never runs; a `defer` inside a loop body runs at the end of each iteration.
    Writing an unbraced bare `defer` directly as the body of `if`/`else`/`while`/`for`/`do` emits a static warning advising `{ ... }` braces to clarify scope.
  - **Exception-safe unwinding:** Because `defer` lowers directly to DOIR `std.defer`, any `defer` active across a potentially-throwing call (including calls into C++ code that throws an exception) automatically executes in strict LIFO order during Itanium stack unwinding on ELF64 Linux x86-64 (via `__gcc_personality_v0` + `_Unwind_Resume`, requiring no `libstdc++`) before resuming exception propagation.
    Marking non-throwing functions with `[[creek::cxx::noexcept]]` forwards to `std.symbols.mark_no_unwind` so non-throwing functions emit zero landing pads or LSDA entries.
- **[CK-ErrorDefer] Error-Path Cleanup (`error defer`, `error defer (auto e)`, and Predicate `error defer`):**
  `error defer stmt`, `error defer { ... }`, `error defer (auto e) { ... }`, and predicate `error defer (auto rc) if (cond) { ... }` (or `_Error _Defer` in strict C23 mode; `error` is contextual only immediately before `defer` or `operator`) register a rollback action inside functions returning `creek::Result(T, E)`, `creek::Option(T)`, any user type implementing `operator error`, or (for the predicate form) any non-`void` return type such as `int` or `FILE *`.
  - Fires **only** when the enclosing function returns `.Error(...)`, `.None`, a value for which `operator error` reports an error, or a value satisfying `cond` in `error defer (auto rc) if (cond)` (including via `or return` propagation) while its lexical scope is still active, interleaving in strict LIFO order with regular `defer` statements.
  - Automatically **disarmed** on normal exit from its lexical block, on `break`/`continue`/`goto` leaving its block, or on returning a non-error result.
  - `error defer (auto e)` / `error defer (const auto e)` / `error defer (Err e)` binds the returning error payload `E` (for `Result` / `operator error`) or the raw return value `rc` (for predicate `error defer (auto rc) if (cond)`) inside the cleanup body; binding without `if (cond)` is rejected on `creek::Option(T)`.
- **[CK-ErrnoPreserve] `errno` Survives Cleanup in Predicate-`error defer` Functions:**
  A function that reports failure the C way, as a return value plus `errno`, uses predicate `error defer (auto rc) if (cond)`, so its caller reads `errno` after cleanup has run.
  In every hosted function with a predicate `error defer`, each `defer` and `error defer` body saves `errno` before it runs and restores it afterwards, so the caller sees the `errno` the failing call set, whatever `close()`, `printf()` or user cleanup did in between.
  The save and restore are part of what a `defer` body means in such a function, not an optimization; bodies in functions without a predicate `error defer` are unchanged, and freestanding code, which has no C library and so no `errno`, has none.
  Strict C23 disables error bindings, so this arises only in Creek mode (`.ck`, or `--std=creek` on a `.c` file).
- **[CK-ErrnoDefer] Warning on Reading `errno` in Unprotected Cleanup:**
  Reading `errno` inside a `defer` or `error defer` body of a function that does not preserve it (`CK-ErrnoPreserve`) warns `[-Werrno-in-defer]`, because the body sees whatever the cleanup that ran before it left there.
  Capture the error where the call fails instead (`CK-Errno`); `-Wno-errno-in-defer` disables the warning.
- **[CK-DeferJump] No Jumping Past Initialization of `defer` / `error defer`:**
  Jumping into a block past a `defer` or `error defer` registration via `goto` or `switch` is a compile-time error.
- **[CK-DeferEscape] No Non-Local Exit Out of `defer` / `error defer`:**
  `return`, `break`, `continue`, or `goto` targeting a label outside the `defer` / `error defer` body is a compile-time error.

### 5.4 Full DOIR `constexpr`, First-Class `type`, Deduced `constexpr type` Generics, and Compile-Time Reflection

- **[CK-Comptime] Unified Compile-Time Evaluation via `constexpr` (`C-Interpret`, `H-Det`):**
  Creek extends C23's `constexpr` seamlessly rather than introducing a second keyword:
  - `constexpr` qualifies variables (including `constexpr` aggregate, slice, and `enum union` globals such as `constexpr Point GP = make_point(3, 4);`, `constexpr creek::Option(int) GO = .Value(5);`, and `constexpr const int[] GS = { 1, 2, 3 };`, readable in subsequent `constexpr` expressions), function parameters (`T max(constexpr type T, T a, T b)`, `constexpr int N`, `constexpr char[] name`), and dual-stage functions (`constexpr int fib(int n)`, including 0-parameter `constexpr int magic(void)`) callable at both compile time and runtime.
    Annotate a `constexpr` function with `[[creek::comptime_only]]` when runtime calls must be rejected (`std.types.always_comptime`).
  - **Trailing `constexpr` default function parameters (`F-Default`):** Functions, prototypes, overloads, type-namespace functions, generic functions, and `constexpr type` constructors accept trailing compile-time-constant default parameter values before any `...` (`int add(int a, int b = 10)`).
    Creek validates trailing-only placement and compile-time constancy, rejects conflicting redeclared defaults, emits DOIR `F-Default` parameter metadata (`setDefault`) for `.doir` export and folding, preserves full arity on function-pointer types (`FP-Type`), and ranks calls across arity ranges `[minArgs .. maxArgs]` with ambiguity diagnostics.
  - A `constexpr` value parameter may take its type from a `constexpr type` parameter fixed by another argument (`creek::Result(T, creek::Errno) from_errno(constexpr type T, T value, constexpr T failure)`), so the call `from_errno(open(path, O_RDONLY), -1)` binds `T = int` and requires `-1` to be a compile-time constant.
    A `constexpr` pointer parameter accepts only `nullptr`, the one pointer constant a compile-time value can name.
  - `constexpr char[]` (and `constexpr const char[]`) values and parameters represent compile-time string slices with known bytes, compile-time length (`creek::length(name)` / `name.length()`), element indexing (`name[i]`), equality comparisons usable in `constexpr if`, and implicit coercion to runtime `const char[]` slices.
  - `constexpr { ... return val; }` and `constexpr expr` force compile-time evaluation of a block or expression via DOIR's in-process comptime evaluator (native x64 JIT / Mizu, `H-Det`).
  - Each compile-time evaluation runs under DOIR's time limit (`IL-Steps`): `--comptime-timeout <seconds>` (such as `2.5`, above zero) sets it, and otherwise DOIR guesses it from the program's size, counted as the preprocessed source of every translation unit plus the embedded Creek stdlib when it is loaded.
    An evaluation that runs past the limit is stopped and reported as `IL-Steps`; the limit never changes what a finished evaluation computes.
  - Any `constexpr` value of suitable scalar type is valid wherever C23 requires an integer or arithmetic constant expression (array bounds, `alignas`, bitfield widths, enum values, `case` labels, and `static_assert`).
  - Pure ordinary functions called inside a `constexpr` context may also be evaluated at compile time following DOIR's `C-Call` / `C-Interpret` rules.
- **[CK-Splice] Compile-Time Branching and Unrolling (`C-Splice`):**
  - `constexpr if (cond) { ... } else { ... }` (prefix-only `constexpr`; single unbraced member declarations such as `constexpr if (cond) int field;` are allowed inside `struct`/`union`/`enum union`) is valid at top level, inside namespaces, inside `struct`/`union`/`enum union` member lists, and inside statements.
  - `cond` must evaluate at compile time; only the selected branch is semantically checked and lowered to DOIR (the untaken branch is parsed for syntactic validity and discarded).
  - `constexpr for (...) { ... }` (classic or range-based `0..<N` / `1..=N` / reflection ranges) and `constexpr while (...) { ... }` unroll at compile time across file scope, `struct`/`union`/`enum union` bodies, and function bodies.
- **[CK-Reflect] Ergonomic `constexpr for` Reflection & Attribute Queries:**
  In Creek mode, `constexpr for` iterates directly over compile-time program structure in functions, structs, and file scope:
  - **Integer ranges:** `constexpr for (int i : 0..<N)` and `constexpr for (int i : 1..=N)`.
  - **Record fields (`creek::fields(T)`):** `constexpr for (auto f : creek::fields(T))` yields a compile-time field handle `f` for each logical (non-backing) field of `struct`/`union` `T`:
    - `f.name` (`constexpr char[]`), `f.type` (first-class `type`, usable in `sizeof(f.type)`, `constexpr switch (f.type)`, and `constexpr type FT = f.type;`), `f.offset` (`size_t` byte offset), `f.index` (`size_t`), `f.is_using` (`bool`), and `f.entity` (`doir::std::meta::entity`).
    - **Field access (`creek::field`):** `creek::field(obj, f)`, qualified UFCS `obj.creek::field(f)`, and pointer UFCS `ptr->creek::field(f)` project the field on `obj`/`ptr` as an addressable, qualifier-preserving lvalue (`&obj.creek::field(f)`, `ptr->creek::field(f) += 1`, preserving `const`/`volatile`).
  - **Enumerators and `enum union` variants (`creek::enumerators(E)`):** `constexpr for (auto e : creek::enumerators(E))` exposes `e.name`, `e.value`, `e.index`, `e.has_payload` (`bool`), `e.payload_type` (`type`, or `void` for unit variants/plain enums), and `e.entity` (`doir::std::meta::entity`).
  - **Function parameters (`creek::parameters(fn)`):** `constexpr for (auto p : creek::parameters(fn))` exposes `p.index`, `p.type`, `p.is_constexpr` (`bool`), `p.name`, and `p.entity` (`doir::std::meta::entity`).
  - **Canonical type names (`creek::type_name(T)`):** Evaluates at compile time to a `constexpr char[]` string literal naming `T` (e.g. `"int"`, `"const int *"`, `"const char[]"`, `"int[4]"`, `"Point"`, `"creek::Option(int)"`), usable at runtime, in `static_assert`, and in `constexpr switch (creek::type_name(T))`.
  - **Attribute queries (`creek::has_attribute`, `creek::get_attribute`):** `creek::has_attribute(target, Attr)` returns `bool` and `creek::get_attribute(target, Attr)` returns the attached `Attr` struct value for any type (`Widget`), record field (`Widget::width`), function (`fn`), or reflection entity handle (`f.entity`).
- **[CK-Compiles] Compile-Time Validity Probes (`C-Compiles`):**
  - `compiles(expr)`, `compiles(type_name)`, and `compiles { ... }` (or `_Compiles` in strict C23 mode, where `compiles` stays an ordinary identifier) evaluate at compile time to an `int` constant equal to `1` if the enclosed expression, type name, or block compiles cleanly in the current scope and `0` otherwise.
  - All Creek emitter state, local scopes, type-table entries, ECRS blocks, and diagnostics produced during probing are rolled back completely so a failing probe never leaks errors or declarations.
  - Inside parameterized functions (`constexpr type T`), `compiles(...)` lowers to DOIR `std.compiles` so `constexpr if (compiles(...))` branches per concrete specialization (`C-Specialize`, `C-Splice`).
- **[CK-Type] First-Class `type` Values, Type Aliases, and Deduced `constexpr type` Generics:**
  - `type` (or `_Type`) is a comptime-only type whose values are Creek/DOIR types.
    `constexpr type Alias = TypeExpr;` is Creek's single left-to-right compile-time type alias form alongside ISO C23 `typedef`, accepting bare type names and derived types (`constexpr type IntPtr = const int *;`, `constexpr type IntSlice = const int[];`, `constexpr type Quad = int[4];`), `constexpr switch` / `constexpr if` type expressions, reflection properties (`constexpr type FT = f.type;`), `[[attr]]` type-alias attributes, `export`, and type-namespace qualification (`Alias::member`).
  - **Deduced leading `constexpr type` parameters:** No separate `<T>` / `template` syntax is added.
    Ordinary functions with leading `constexpr type` parameters (`T max(constexpr type T, T a, T b) { return a > b ? a : b; }`) can be called **either** with deduced runtime arguments (`max(3, 9)` deducing `T = int`, rejecting mismatched `max(3, 4.5)`) **or** with explicit leading type arguments (`max(double, 3, 4.5)` explicitly binding `T = double` and converting `3` -> `double`)—including through UFCS (`7 .max(12)`).
  - Anonymous `struct { ... }`, `union { ... }`, `enum { ... }`, `enum struct { ... }`, and `enum union { ... }` definitions may be returned from `constexpr type` constructor functions (`constexpr type Vec(constexpr type T) { return struct { T *data; size_t len; }; }`, memoized canonically by constructor entity + argument tuple).
    The constructor's `constexpr` parameters (`T`, `N`, etc.) are bound directly inside the instantiated type's namespace alongside `Self`.
    A constructor's body sees the scope it was defined in, never its caller's: a caller's own `constexpr type Fn` cannot shadow the `Fn` of a method inside the type it builds, such as `creek::Result`'s `map_error`.
- **[CK-AutoParam] Abbreviated `auto` Parameters (Explicit Return Types Required on Named Functions):**
  In Creek mode, function parameters may use `auto` (including derived declarators such as `const auto *`, `const auto[]`, and generic type-constructor patterns such as `creek::Option(auto)`, `const Box(auto) *`, `creek::Result(auto, int)`, and `Box(creek::Option(auto))`) to deduce independent type parameters (`D-Deduce`).
  - Named functions **always declare an explicit return type** (use deduced leading `constexpr type T` when the return type depends on an input type, e.g. `T clamp(constexpr type T, T v, T lo, T hi)`, or `creek::detail::InvokeResult(typeof(fn), T)`).
  - Lambdas may omit their return type and deduce it from explicit `return` statements.
  - In overload resolution, concrete types beat structured patterns (`Option(auto)`), which beat unconstrained `auto`.

### 5.5 Scoped Enums (`enum struct`), Tagged Sum Types (`enum union`), `Option`/`Result`, `?.`/`?->` + `or`, Prefix Arrays (`T[N]`), and Slices (`T[]`)

- **[CK-EnumStruct] Scoped, Strongly Typed Enums (`enum struct`):**
  In Creek mode, `enum struct Name [: Underlying] { Member1 = 1, Member2 = 2 };` declares a scoped enumeration that does not leak enumerators into the enclosing scope and never implicitly converts to or from integers:
  - Members are referenced via qualified `Color::Red` or target-typed leading-dot `.Red` (in initializers, assignments, `return`, call arguments, `==`/`!=`, and `switch` arms).
  - Implicit conversion to `int`, arithmetic/bitwise operations (`Color::Red + 1`), `++`/`--`, and comparisons against integers or other `enum struct` types are compile-time errors; use explicit `(int)c` / `(Color)v` casts.
  - Like `enum`, `enum struct` supports explicit underlying types (`enum struct Color : uint8_t`), `namespace Color { ... }` type-namespace functions, and exhaustive `=>` `switch` checking.
- **[CK-EnumUnion] Tagged Sum Types (`enum union`), Inline-Struct Variants, Structural `==`, and Pure-Creek `Option`/`Result`:**
  In Creek mode, `enum union Name [: Underlying] { Variant1; Variant2(T payload); Rect { int w; int h = 10; }; };` declares a value-type discriminated union backed by a DOIR `{ tag : TagType, payload : union { ... } }` struct.
  When `: Underlying` is omitted, the tag defaults to the smallest-fit unsigned integer (`uint8_t`, `uint16_t`, or `uint32_t`); when `: T` is specified explicitly, the C-transparent layout `{ T tag; union payload; }` is guaranteed (`creek::Option` and `creek::Result` layouts remain unspecified in 1.0).
  - Variants end with `;` and take one of three uniform forms:
    1. Unit variants (`Origin;`, with optional explicit tag value `= 10`).
    2. Single-payload variants (`Circle(int r);`, `Rect(Box b);`, or scoped `void`-payload variants `Option(void)` / `Result(void, E)` where `.Value(void_expr)` works alongside `.Value` and `case .Value(v) =>` binds zero-storage `creek::nothing`).
    3. Inline-struct multi-field variants (`Rect { int w; int h = 10; };`), supporting default field values and constructed with `.Rect { .w = 3 }` / `Shape::Rect { .w = 3, .h = 4 }`.
  - `constexpr if`, `constexpr switch`, and `constexpr for` may splice variants directly inside an `enum union` body.
  - Like `struct`, an `enum union` acts as a type-namespace (`Self`, free functions, `constexpr type` aliases, `static_assert`s), supports forward declarations (`enum union Expr;`) for recursive pointer payloads, can be returned from `constexpr type` constructors, and persists across `.ck` module imports and pure-ECRS `.bin.doir` header caches.
  - **Structural equality (`==` / `!=`) on `struct`s, slices, and `enum union`s:** Two values of the same plain `struct`, slice, or `enum union` type compare structurally field-by-field / element-by-element / by tag and active payload (recursively across nested structs, bitfields, fixed arrays, slices, inline-struct variants, and `void` variants), supporting target-typed shorthand on either side (`o == .None`, `s == .Rect { .w = 3, .h = 10 }`).
    A user-defined `operator==` always takes precedence over structural equality, while plain C `union` types without `operator==` remain rejected.
  - **Pattern ergonomics & zero-copy matching:** `switch (expr)` avoids copying addressable lvalues, supports C-style `*r` / `const *r` pointer pattern bindings (`case .Circle(*r) => *r += 1;`, `case .Rect { .w = *w, .h = *h } => ...;`, `{ .hp = *hp }`) preserving `const` from the scrutinee, and pairs with single-arm statement `if (case pat [if (guard)] = expr)`, `while (case pat [if (guard)] = expr)`, and irrefutable struct destructuring (`[const] auto { .x, .y = alias, .z = *ptr } = expr;`).
  - **Lazily loaded pure-Creek library (`doir/creek_stdlib.ck`) and 1.0 `creek::` surface:** `creek::unreachable()` (`[[noreturn]]`), dual-stage `constexpr` `creek::Option(T)` (`None; Value(T);`, `ValueType`, `.is_value()`, `.is_none()`, `.as_ptr()`, `.as_const_ptr()`, `.unwrap()`, `.ok_or(error)`), dual-stage `constexpr` `creek::Result(T, E)` (`Ok(T); Error(E);`, `ValueType`/`ErrorType`, `.is_ok()`, `.is_error()`, `.as_ptr()`, `.as_const_ptr()`, `.unwrap()`, `.unwrap_error()`, `.to_option()`, `.map_error(fn)`), `creek::from_cstr(const char *) -> const char[]`, `creek::pointer_to_option(p)`, `creek::pointer_or(p, error)`, the `errno` bridge (`creek::Errno`, `creek::from_errno`, `creek::from_cleared_errno`, `creek::from_error_code`; `CK-Errno`), `creek::Allocator` + `creek::heap_allocator()`, `creek::checked_add`/`checked_sub`/`checked_mul`, `creek::clz`/`ctz`/`popcount`/`rotl`/`rotr`, `creek::Vector(T, N)` (SIMD vector type), `creek::Distinct(T)` (nominal distinct type), stepped integer ranges `creek::range(start, stop, step = 1)`, and composable pure-Creek range adapters `creek::enumerate`, `creek::enumerate_mutable`, `creek::reverse`, and `creek::reverse_mutable` (with internal helper types under `creek::detail::*`) are implemented in ordinary Creek / DOIR and loaded automatically on first `creek::` reference.
    Every built-in `creek::` symbol obeys `using` declarations and namespace aliases.
- **[CK-ErrorProp] Dedicated `?.`/`?->` Optional Chaining, `or` / `or (auto e)` Error Handling, and Custom Error Protocol:**
  In Creek mode (disabled in strict C23, where `or` remains an ordinary identifier):
  - **Custom Error-Propagation Protocol (`operator error` / `operator or`):** Any user-defined `struct` or `enum union` can opt into `or`, `or (auto e)`, `or return`, `?.`/`?->`, and `error defer` by defining `operator or(const Self *self)` (yielding `creek::Result(V, E)` or `creek::Option(V)`) and/or `operator error(E err)` (constructing the target error return type on `or return` propagation).
  - **Optional chaining (`?.` and `?->`):** Local step-by-step monadic member/call chaining (`?.` applies `.` for fields and read-only UFCS; `?->` applies `->` for pointer dereference and mutating UFCS on lvalue wrappers such as `opt?->push(42)`, evaluating the LHS once and skipping member access and all call arguments on short-circuit; plain `.`/`->` operates on the wrapper itself):
    - On `creek::Option(T)`: short-circuits on `.None` (and on `nullptr` when `?->` dereferences `Option(U *)`), flattening `Option(Option(U))` -> `Option(U)` while preserving `Option(Result(U, E))` (no silent mixing).
    - On `creek::Result(T, E)`: short-circuits on `.Error(e)`, flattening `Result(Result(U, E2), E)` when `E` and `E2` match or widen via C23 standard conversions, while preserving `Result(Option(U), E)`.
    - On raw pointer `T *`: short-circuits on `nullptr` (`?.` passes non-null `T *` to UFCS; `?->` dereferences `T *`), yielding `Option(R)` (normalizing `nullptr` pointer results to `.None` so multi-hop `node?->parent?->id` and `cfg?->server?->host or "localhost"` are null-safe).
    - Supports `void`-returning calls (`Option(void)` / `Result(void, E)`), zero-copy in-place mutation on non-`const` lvalues (`opt?->push(42)`, rejected on `const` / temporaries / `opt?.push(42)`), multi-line chains, and `constexpr` (`H-Det`); never yields an assignable lvalue.
  - **Dedicated `or` operator (with `||` kept strictly C23 boolean OR):** `or` accepts **only** `creek::Option(T)`, `creek::Result(T, E)`, a pointer `T *`, or a user type implementing `operator or` on its LHS (scalar `0 or 42` is a compile-time error directing the author to `||`).
  - **Diverging `or` handlers (statement / initializer / top-level assignment only):** `return`, `return expr`, `return { ... }`, `break [label]`, `continue [label]`, `goto label`, diverging `{ ... }` blocks, and `[[noreturn]]` calls are allowed on the RHS of `or` **only** at statement level, variable initializer level (`int x = f() or return;`), or top-level assignment level (`x = f() or return;`)—never hidden inside function call arguments, binary expressions, subscripts, or ternaries.
    Bare `or return` auto-propagates `.None` (`Option` functions), widens & propagates `.Error(e)` (`Result` functions), or returns `void` (pointers in `void` functions).
    All `defer` and `error defer` statements unwind properly on `or` divergence.
  - **Explicit `or (auto e)` error binding:** On a `creek::Result(T, E)` LHS, `or (auto e)`, `or (const auto e)`, or `or (Err e)` binds the unwrapped non-`void` error payload `e` lexically across the RHS block, jump, or fallback expression (replacing any implicit error magic; rejected on `creek::Option(T)` and on bare `or return`).
  - **Non-diverging `or` fallback values:** On `Option(T)`, `opt or fallback_T` yields `T` and `opt or other_opt` chains `Option(T)`.
    On `Result(T, E1)`, `res or fallback_T` yields `T` and `res or other_res` chains `Result(T, E2)`.
    On raw pointer `T *`, `ptr or fallback_ptr` null-coalesces directly to a compatible pointer type `T *` (never `int`).
- **[CK-Errno] Bridging C's `errno` into `creek::Result`:**
  `errno` is a per-thread side channel any later C library call may overwrite, so Creek turns it into a value where the failing call returns, and nowhere else.
  Past that point a C error is an ordinary `creek::Result(T, creek::Errno)` handled with `or`, `or (auto e)`, `or return`, and `error defer`; `or` never reads `errno` itself, and C declarations keep their C types under both `#include` and `import`.
  - **`creek::Errno`** is `creek::Distinct(int)`, holding the target C library's error numbers (`ENOENT`, `EAGAIN`, ...) without mixing with plain `int`; convert explicitly with `(creek::Errno)code` and `(int)e`.
  - **`creek::from_errno(value, failure)`** for functions that report failure with a fixed value (`-1` from `open`/`read`, `nullptr` from `fopen`/`malloc`): returns `.Error((creek::Errno)errno)` when `value == failure`, otherwise `.Ok(value)`.
    `failure` is a `constexpr T` parameter (`CK-Comptime`), so nothing runs between the C call and the read of `errno`: `int fd = creek::from_errno(open(path, O_RDONLY), -1) or (auto e) return .Error(e);`.
  - **`creek::from_cleared_errno(call)`** for functions with no failure value, where the C library documents setting `errno` to zero first (`strtol`, `readdir`, `getpriority`): sets `errno` to `0`, calls `call()`, and returns `.Error` if `errno` is then non-zero: `long n = creek::from_cleared_errno([&]() { return strtol(s, &end, 10); }) or (auto e) ...;`.
    The clearing is part of the call the reader sees, never hidden inside `from_errno`.
  - **`creek::from_error_code(code)`** for functions that return the error number itself (`pthread_*`, `posix_spawn`): returns `creek::Result(void, creek::Errno)`, `.Error` when `code != 0`.
  - Retrying `EINTR` is the caller's decision and is never automatic.
  - The bridge reads the C library's per-thread `errno` through `__errno_location()`, the accessor glibc and musl provide; other C libraries need their own accessor in `doir/creek_stdlib.ck`.
- **[CK-PrefixArray] Prefix Fixed-Size Array Types (`T[N]`):**
  In Creek mode, `[N]` may be placed directly on the type specifier (`int[4] arr = { 1, 2, 3, 4 };`, `const int[4] *p = &arr;`, `int[2][3] mat`) reading left-to-right alongside slices `T[]`, while preserving full C23 postfix `int arr[4]` compatibility.
- **[CK-Slice] First-Class Runtime Slices (`T[]`), VLAs, and `auto[]` Deduction:**
  In Creek mode, `T[]` in type-specifier position denotes a non-owning runtime slice `{ __pointer : T *, __length : size_t }` (`const T[]` gives `const T *` elements; nested slices `const T[][]` compose naturally and persist in pure-ECRS `.bin.doir` caches):
  - **Positional bracket rule:** Bracket placement decides everything cleanly—`T[] name` (brackets on the type) is ALWAYS a Creek runtime slice, whereas `T name[]` (brackets on the declarator name) is ALWAYS ISO C23 (decaying to `T *` in function parameters including `main(int argc, char *argv[])`, fixed array in locals `int a[] = { 1, 2, 3 };`, and compound literals `(int[]){ 1, 2, 3 }`).
    Generic slice parameters (`const auto[]`, `auto[]`) deduce `T` from slices, fixed arrays, VLAs, string literals, and `constexpr char[]`.
  - **Uniform `.pointer()` and `.length()`:** `x.pointer()` / `creek::pointer(x)` yields `T *` / `const T *`, and `x.length()` / `creek::length(x)` yields `size_t` uniformly across slices, fixed arrays, local VLAs (`int a[n]`), string literals, and `constexpr char[]`.
    Local VLAs also support `[lo..<hi]`, `.subslice(lo, hi)`, range-`for`, and implicit coercion to `T[]` / `const auto[]`.
  - **Indexing, sub-slicing, & equality:** `s[i]` performs unchecked C-speed element access preserving element `const`ness; `s.at(i)` bounds-checks (`0 <= i < s.length()`) returning `creek::Option(T)`; `s.subslice(lo, hi)` bounds-checks returning `creek::Option(T[])`; `s1 == s2` / `s1 != s2` compare length and elements at runtime across slices, fixed arrays, VLAs, string literals, nested slices, and structs.
  - **Slicing, implicit coercions, & dangling-slice warning:** `x[lo..<hi]`, `x[lo..=hi]`, `x[lo..]`, `x[..<hi]`, `x[..=hi]`, and `x[..]` produce a sub-slice on fixed arrays, VLAs, and slices; raw pointers support bounded slicing `ptr[lo..<hi]` and `ptr[lo..=hi]` (unbounded `ptr[lo..]` is a compile-time error).
    `T[N]`/VLA -> `T[]` (both initialization and reassignment `s = arr;`, `s = vla;`), `T[]` -> `const T[]`, string literal / `constexpr char[]` -> `const char[]`, and `{}` -> empty slice coerce safely; narrowing `const T[]` -> `T[]` or `"lit"` -> non-`const` `char[]` is a compile-time error.
    Returning a slice backed by local stack or VLA storage emits a static warning.

### 5.6 Namespaces, Types as Namespaces, `using`, `->` Mutating UFCS, Defaults, and Target-Typed Initializers

- **[CK-Namespace] Namespaces (`R-Merge`):**
  - `namespace a::b { ... }` (or `_Namespace`) introduces or re-opens nested namespaces, mapping directly onto DOIR `namespace` entities.
  - Re-opening the same namespace across one or more modules/files merges its declarations just like DOIR `R-Merge`.
  - `namespace alias = a::b;` defines a namespace alias.
  - Qualified lookup `a::b::symbol` traverses namespaces and type blocks from the current scope outward; leading `::symbol` resolves from the global translation-unit root.
- **[CK-TypeNamespace] Types as Namespaces (Free Functions Only):**
  Everything in Creek is a free function: there is no separate method concept, hidden `this` parameter, or distinct member-function symbol kind.
  Because DOIR already treats every aggregate `type = { ... }` `Block` as a namespace (`fieldsOf` counts only valueless non-function entries as layout fields, `S-Struct` compares fields only, and DOIR `member` lookup resolves `T.name` directly inside the aggregate `Block`), named `struct`, `union`, and `enum union` definitions in Creek mode act directly as namespaces backed by their DOIR aggregate `Block` without creating a separate companion DOIR namespace.
  - A `struct`/`union`/`enum union` body in Creek mode may contain free function definitions, function prototypes, `using` declarations, `constexpr type` aliases, `constexpr` constants, `static` and `extern` type-scoped storage declarations, `unittest` blocks, `constexpr if` / `constexpr for` member splices, and nested `struct`/`union`/`enum`/`enum struct`/`enum union` definitions (scoped inside the enclosing type's block in Creek mode, while strict C23 mode preserves C23's enclosing-scope tag leakage).
  - Inside a `struct`, `union`, or `enum union` body, both the type's own name (when named) and `Self` name the enclosing record type so anonymous `constexpr type` structs/enum unions can refer to themselves (`void push(Self *self, T x)`).
  - Qualified access `Type::name`, alias-qualified access (`constexpr type V = Vec2; V::zero()`), and parameterized type access (`Vec(int)::zero()`, `creek::Option(int)::Value(42)`) resolve directly into the target type's DOIR aggregate `Block`.
  - Out-of-line function definitions (`double Vec2::dot(...)`) and `namespace Vec2 { ... }` blocks append directly into the same type block.
  - Named `enum` and `enum struct` definitions expose `Enum::Enumerator` (and any functions placed in `namespace Enum { ... }`) in Creek's frontend namespace scope.
- **[CK-DefaultField] Default Struct Field Values:**
  In Creek mode, fields inside a `struct` (or inline-struct `enum union` variant) may specify default initializer expressions (`struct Config { int port = 8080; int retries = 3; };`).
  - Evaluated only for omitted fields when constructing an aggregate via a braced initializer (`Config c = {};`, `Config c = { .port = 9000 };`, C23 `(Config){ .port = 9000 }`, or target-typed `{ .port = 9000 }`); overridden fields do not evaluate their defaults.
  - Bare uninitialized declarations (`Config c;`) preserve C's zero-cost uninitialized storage.
  - Rejected on `union` fields (ambiguous active member) and in strict C23 mode.
- **[CK-TargetInit] Target-Typed Braced Initializers (Designated Structs & Positional Slices):**
  In Creek mode, bare braced initializers deduce their target type from function arguments, UFCS arguments, variant constructors, `return`, local slice declarations, and `=` assignments:
  - **Structs & unions** require designated field names (`{ .port = 9000 }`) or empty `{}` (never positional `{ 1, 2 }`, so target-typed struct literals remain readable at a glance; use C23 `(Type){ 1, 2 }` when positional construction is desired).
  - **Slices & arrays** accept positional elements (`sum({ 1, 2, 3 })`, `sum({})`, `const int[] xs = { 4, 5, 6 };`, `xs = { 10, 20 };`), materializing temporary stack array storage and yielding a slice pointing to it.
- **[CK-Using] Individual `using` Declarations (No Wildcard `using namespace`):**
  - `using a::b::symbol;` binds `symbol` as a lexical alias in the current scope.
  - Wildcard `using namespace a::b;` is omitted so every identifier in a file has an explicit origin (`namespace short = a::b;` or `using a::b::symbol;`).
  - For type aliases, use `constexpr type Alias = TypeExpr;` (`CK-Type`) or C23 `typedef`.
- **[CK-UsingField] Embedded-Value Struct Composition via `using` Fields:**
  In Creek mode, a `struct` or `union` member declaration may be prefixed with `using` (`using Transform xform;`; `_Using` in strict C23):
  - **Embedded value types only:** The field must have a complete value `struct`/`union` type (including `constexpr type` parameter mixins such as `constexpr type WithId(constexpr type T) { return struct { int id; using T inner; }; }`).
    Pointer `using` fields (`using Base *p;`), non-record types, arrays, and bitfields are compile-time errors so `.` never hides a pointer dereference.
  - **Zero hidden machinery:** Storage layout, `sizeof`, `offsetof`, and C/C++ ABI match an ordinary embedded field with no vtable, hidden pointer, or implicit `Derived *` -> `Base *` upcast; pass `&s.xform` explicitly when an external API expects `Transform *`.
  - **Field and receiver projection:** Member reads/writes (`s.x`, `sp->x`), UFCS calls (`s.sum()`, `s->translate(...)`, `sp->translate(...)`), and qualified calls (`Sprite::translate(&s, ...)`, `hero.Health::label()`) automatically project the receiver through the `using` chain while propagating `const`/`volatile` qualifiers at every hop.
  - **Type-namespace promotion & designated initializers:** Constants, nested types/aliases, and free functions from every `using` field's type-namespace promote into the enclosing type, and flattened designated initializers (`Sprite s = { .x = 5.0f, .y = 6.0f, .id = 1 };`) work in local and static initializers.
  - **Shadowing, ambiguity, & cache persistence:** Own fields and own type-block functions shadow promoted members (still accessible via `s.xform.name` / `hero.Health::label()`).
    Collisions between sibling `using` fields without an own-member shadow are diagnosed as compile-time errors.
    The `isUsing` flag persists across pure-ECRS `.bin.doir` header caches.
- **[CK-Linkage] Target-Dispatched C++ ABI Mangling:**
  - Non-overloaded declarations at global (file) scope retain unmangled C ABI symbol names (`foo` links as `foo`, and `main` may not be overloaded).
  - Overloaded functions at global (file) scope, external-linkage declarations inside a namespace `a::b` or `struct`/`union` type block, and exported/extern specializations of functions with leading `constexpr` parameters use target-dispatched C++ ABI mangling provided by pure-DOIR ABI manglers (`DOIR/manglers/mangle.itanium.doir` on Linux/SysV and `DOIR/manglers/mangle.msvc.doir` on Windows x64, optional via `T-Optional`), overridable with `[[creek::link_name("...")]]` or `[[creek::unmangled]]` (at most one overload of a name may be `[[creek::unmangled]]`).
  - **Automatic class-method ABI mangling for type-block free functions:** When an external-linkage free function lives inside a `struct`/`union` `T`'s block and its first runtime parameter has type `[const|volatile] T *`, Creek defaults its emitted symbol to C++ non-static member-function mangling (copying pointee CV qualifiers and omitting that first parameter from the mangled parameter list to match C++'s `this` register ABI).
    Otherwise, Creek defaults to C++ `static` member-function mangling; `[[creek::cxx::static_method]]` forces static mangling even when the first parameter is `T *`.
  - `[[creek::cxx::method(TYPE)]]` opts an external free function into C++ member-function mangling; `[[creek::cxx::class]]` marks a `struct` as C++ `class` (`V`) for MSVC mangling; `[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]` encode C++ lvalue/rvalue references in ABI mangling.
  - `static` declarations inside a namespace or type block retain C internal linkage (`STB_LOCAL`); `extern` type-scoped variables mangle as C++ static class data members.
- **[CK-UFCS] Uniform Function Call Syntax with Explicit `->` Mutation:**
  - In Creek mode, member calls `x.f(args...)` and `p->f(args...)` resolve in strict 4-tier priority order:
    1. Own `struct`/`union` data field `f` (preserving strict C23, including function-pointer fields), then own free function `f` inside `typeof(receiver)`'s own type-namespace (`Type::f` and `[[creek::cxx::method(Type)]]`).
    2. Promoted data field `f` or promoted free function `f` from an embedded value `using` field (`CK-UsingField`, diagnosing sibling collisions).
    3. Free function `f` visible in current lexical scope (or `using` declaration) and `typeof(receiver)`'s enclosing namespace.
    4. Built-in `creek::` stdlib helper (such as `.length()`, `.pointer()`, `.at()`, `.subslice()`).
  - **Qualified UFCS:** `obj.ns::fn(args...)` and `ptr->ns::fn(args...)` dispatch directly to a specific namespace or type-namespace function (`v.geom::scale(2)`, `hero.Health::label()`, `obj.creek::field(f)`).
  - **Strict `.` vs `->` rule (Readability at a Glance):**
    - On a **value receiver `v` of type `T`**:
      - `v.f(...)` is **read-only**: matches `fn(T, ...)` or `fn(const T *, ...)` (automatically taking `&v`, or spilling an rvalue temporary for `const T *`).
        Calling a mutating `fn(T *, ...)` via `v.f(...)` is a **compile-time error**.
      - `v->f(...)` is **mutating**: matches `fn(T *, ...)` (automatically taking `&v`, rejecting `const` objects and rvalue temporaries).
        Calling a read-only `fn(const T *, ...)` / `fn(T, ...)` via `v->f(...)` is a **compile-time error**, and `v->field` remains a C error (never accesses fields on a value).
      - When a type overloads both `fn(Self *)` and `fn(const Self *)`, `v->fn()` selects the mutating overload and `v.fn()` selects the `const` overload!
      - Smart pointers defining `operator->` chain `operator->` first as in C++.
    - On a **pointer receiver `p` of type `T *`**:
      - `p->f(...)` dereferences `p` (matching `fn(T *, ...)`, `fn(const T *, ...)`, or `fn(T, ...)` just like C/C++).
      - `p.f(...)` never dereferences `p` (matches only functions taking `T *` / `const T *` directly by pointer value, and never silently takes `&p` to mutate `p` via `T **`).

### 5.7 Modules (`export`, `import`, `export import`), DOIR Interop (`doir::`), `language` Blocks, and `unittest`

- **[CK-Export] Explicit `export` and Private-by-Default `.ck` Modules:**
  - In Creek mode (`.ck` / `.hk`), top-level and namespace-scoped declarations are **module-private by default** (matching DOIR modules; `main` remains entry-visible).
  - Prefixing a declaration with `export` (`_Export` in strict C23) makes it visible to `import`ers and gives runtime functions/globals external linkage: `export int add(int a, int b)`, `export struct Vec2 { ... };`, `export constexpr type Real = double;`, `export constexpr int N = 8;`, `export constexpr type Pair(...)`, `export T max(constexpr type T, T a, T b)`.
  - `export namespace a::b { ... }` and `export struct S { ... };` propagate export visibility recursively to their members; `static` inside an exported scope explicitly opts an item back to private.
  - Strict C23 files (`.c` / `.h`) retain ISO C23's default external linkage unchanged.
- **[CK-Import] First-Class `.ck` Modules, `export import`, DOIR Modules, and Legacy C Headers (`I-Import`):**
  - **`.ck` modules (recommended for Creek code):** `import "math.ck";` (binds namespace `math`), `import "math";` (extensionless resolves to `math.ck`), or `import "math.ck" as m;` compiles the `.ck` file once per canonical path in the shared ECRS store with diamond deduplication and circular-import detection, exposing **only** its `export`ed symbols—with zero header files and zero macro leakage.
  - **Transitive re-exports (`export import`):** Plain `import` bindings are module-private (not visible to downstream importers).
    Prefixing an import with `export` (`export import "leaf.ck";`, `export import "hdr.h" as hdr;`, `export import "mod.doir" as m;`) re-exports the imported namespace to downstream importers of the current module.
  - **DOIR modules & C/C++ header interop:** `import "path/to/module.doir" as ns;`, `import <stdio.h> as c;`, and `import "foo.h" as foo;` import DOIR modules or promoted C headers under namespace `ns` without leaking textual macros.
  - `--emit-doir-module` exports a `.ck` module or promoted header module as a standalone `.doir` module importable by pure `.doir` programs via `std.import`.
- **[CK-DoirMeta] Direct `doir::` Namespace Passthrough & Inline Assembly:**
  The built-in `doir::` root namespace maps `::` segments 1:1 to any publicly accessible DOIR namespace/symbol path (`doir::std::*`, `doir::std::meta::*`, `doir::std::meta::builder::*`, `doir::std::attributes::*`, `doir::compiler::*`, `doir::machine::*`, `doir::x64::*`), composable with `namespace x64 = doir::x64;` and `using doir::std::types::size_bits;`.
  - Pairing `register const T acc = expr;` with `doir::compiler::assembler::pin_register(T, acc, doir::machine::rdi);` and target machine emitters such as `doir::x64::imul_gpr(...)` enables native inline assembly directly in Creek.
- **[CK-Language] Embedded `language "name" { ... }` and `language "name" """..."""` Blocks (`I-Language`):**
  `language "name" { ... }` and `language "name" """..."""` (or `_Language` in strict C23, matching DOIR's exact brace- and raw-string-delimited syntax) embed foreign-language code inside a translation unit, namespace, or function body.
  The raw-string form uses DOIR's quote-run delimiter rule (`n >= 3` opening quotes closed by the first run of `>= n` quotes) so guest code containing unbalanced `{` or `}` characters requires no escaping.
- **[CK-RawString] DOIR Raw String Literals (`"""..."""`):**
  In Creek mode (`.ck` / `.hk`), DOIR's multi-quote raw string literals (`"""..."""`, `""""...""""`, and longer runs of `n >= 3` double quotes, optionally preceded by a C23 encoding prefix such as `u8"""..."""`) are accepted everywhere a string literal is valid.
  Inside a raw string, no escape sequences are interpreted, `\`-newline splicing is suppressed, and `//`, `/* ... */`, `#` directives, and macro identifiers are preserved verbatim; `""""""` falls through to three empty quoted strings.
- **[CK-Unittest] Integrated DOIR Unit Tests (`unittest` / `creek test`):**
  `unittest { ... }`, `unittest "name" { ... }`, and `constexpr unittest "name" { ... }` (or `_Unittest` in strict C23) lower to anonymous DOIR functions marked with DOIR ECRS `unit_test` attributes, omitted with zero overhead in production builds and discovered/executed via `creek test <files>` alongside dual-stage `creek::expect` assertions.

### 5.8 Extensible Custom Attributes (`CK-Attr`)

- **[CK-Attr] Opt-in User-Defined Attributes over DOIR ECRS (`AT-Core`, `AT-Set`, `M-Distinct`):**
  Creek extends C23 `[[...]]` attribute syntax so user declarations opted in with `[[creek::attribute(targets, policy)]]` attach typed metadata or run compile-time metaprograms directly inside the shared DOIR ECRS store:
  - **Built-in constants:** `creek::target::{function, type, field, enumerator, variable, parameter, type_alias, statement, block, namespace, test, type_use, any}` (bitmask) and `creek::attribute_policy::{unique, last_wins, repeatable}`.
  - **Form A — Data & Marker Structs:** `[[creek::attribute(targets, policy)]] struct Name { ... };` declares a marker or data attribute lowered onto `std.meta.attributes.mark` / `std.meta.attributes.set` (queried via `creek::has_attribute` / `creek::get_attribute`).
  - **Form B — Active Comptime Hooks:** `[[creek::attribute(targets, policy)]] constexpr void hook(doir::std::meta::entity e, ...)` invokes the compile-time hook on each matching target entity before `M-Freeze`.
  - **Form C — Type-Use Transformers:** `[[creek::attribute(creek::target::type_use)]] constexpr type xform(constexpr type T, ...)` transforms declarator types in `type_use` positions (`int * [[my::nonnull]] p`).
  - **Pure-DOIR Bridge:** `[[creek::ecrs(DoirAttrType, ...)]]` attaches any DOIR ECRS attribute type directly onto the decorated Creek entity.
  - **Built-in Law 7 lowering & runtime attributes:** `[[creek::panic_handler]]` registers a user panic handler (usable even under `-ffreestanding`), `[[creek::abi(...)]]` selects a calling convention (`"default"`, `"sysv"`, `"preserve_xmm"`, or a DOIR ABI namespace), `[[creek::mangler(...)]]` selects a custom symbol mangler, `[[creek::section("...")]]` sets ELF/object output sections, `[[creek::optimize(...)]]` selects a preset (`"none"`, `"basic"`, `"standard"`, `"aggressive"`, `"size"`, `"constant_time"`, `"unroll"`) or custom DOIR optimization schedule, `[[creek::switch_policy(...)]]` selects a switch lowering strategy, `[[creek::compile_for(...)]]` targets a specific DOIR backend per function, `[[creek::move_only]]` enforces move-only value semantics via DOIR `V-Move`, `[[creek::internal]]` forces internal linkage, and `[[creek::export_specialization(...)]]` / `[[creek::instantiate(...)]]` explicitly instantiate generic specializations.
  - **Resolution & C23/GNU Compatibility:** `creek::*` resolves built-in Creek attributes (unknown `creek::*` is an error); `gnu::*` and legacy `__attribute__((...))` normalize to the same handler; standard C23 attributes stamp `creek.attr.*` ECRS components; attribute metadata persists across `.ck` module imports and pure-ECRS `.bin.doir` header caches.

### 5.9 Standard C23 Immutability Enforcement and Opt-In Warnings (`CK-Const`)

- **[CK-Const] Single Mutability Model (C23 Default-Mutable + Strict `const`) & Opt-In Safety Warnings:**
  Following Law 1 (one language, no hidden modes), Creek uses C23's single mutability model everywhere—variables and parameters are mutable unless qualified with `const` (there is no `mutable` keyword, no `--always-const` flag, and no mid-file mutability-switching attribute).
  - Creek enforces `const` strictly across both C23 and Creek modes on lvalue symbols, fields, slice elements, pointer dereferences, range-`for` pointers, switch pointer patterns, and UFCS receivers—rejecting assignment, `++`/`--`, `->` mutating UFCS on `const` objects, and implicit `const T *` -> `T *` / `const T[]` -> `T[]` narrowing.
  - Opt-in diagnostic flags preserve 100% C23 compatibility while helping teams tighten safety: `-Wconversion` warns on narrowing or signedness-changing implicit arithmetic conversions, `-Wsign-compare` warns on mixed signed/unsigned comparisons, `-Wsuggest-const` warns when a non-`const` pointer parameter or member `Self *self` receiver is never mutated in its function body, and `-Werror` promotes warnings to errors.

### 5.10 Overload Sets and Operator Overloading (`CK-Overload`, `CK-Operator`)

- **[CK-Overload] First-Class DOIR Overload Sets (`TF-Overload`):**
  Creek exposes DOIR's native overload sets (`std.functions.overload_set`) directly in Creek mode with zero new keywords:
  - **Implicit function overloading (always active in `.ck`, never in strict `.c`):** Declaring a second function with the same name and a distinct parameter signature in the same scope automatically promotes that name in the enclosing DOIR block to a DOIR `TF-Overload` set while each overload emits its own C++ ABI mangled symbol (`CK-Linkage`); duplicate definitions with identical signatures remain a compile-time error.
  - **Explicit overload sets (`creek::overload_set(...)`):** Accepts 0 or more compatible functions, lambdas, callable structs, or existing overload sets (flattening nested sets) to build an ad-hoc compile-time overload set in one expression.
    Overload sets are compile-time names, not runtime values (`&set` is rejected).
  - Overload resolution prefers exact matches over structured patterns (`Option(auto)`), which beat unconstrained `auto` / variadics, ranks `const` pointer/slice qualifications and C23 implicit numeric conversions, and delegates calls inside unspecialized generic functions to DOIR's `CandidateFit.perSpecialization` dispatch.
- **[CK-Operator] Clean C++ Operator Overloading (Free Functions Only):**
  In Creek mode, `operator` (`_Operator` in strict C23) declares overloaded operator free functions either inside a `struct`/`union` aggregate `Block` (default-mangled as C++ member operators per `CK-Linkage` when taking `[cv] Self *` first) or at namespace/file scope (for symmetric left-hand operands such as `Vec2 operator*(double s, Vec2 v)`, third-party C structs, or `enum`s).
  - **Supported operators:** Unary `+`, `-`, `~`, `!`, `*`, `++`, `--` (postfix takes dummy `int`); binary `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`, `>>`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `<=>`; assignment `=` and compound assignments `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`; call `operator()`; single and multi-index subscript `operator[]`; computed subscript write `operator[]=`; pointer indirection `operator->` (chaining until a raw pointer is reached); explicit-only conversion `operator TargetType`; range-`for` `operator for` / `operator next`; and error-propagation `operator error` / `operator or`.
  - **Operator synthesis:** Defining `operator==` automatically synthesizes `!=`; defining `operator<=>` automatically synthesizes `<`, `<=`, `>`, and `>=` (comparing `(a <=> b) <op> 0`).
  - **Deliberately omitted (Law 2 — No Hidden Execution):** `operator.` / `operator.=` (plain `x.field` is always a field offset load), `operator&&` / `operator||` (never break short-circuiting), `operator,` (never break sequencing), and implicit user-defined conversion operators (all `operator TargetType` conversions require an explicit C cast `(TargetType)x`).
  - **Lvalue returns vs. computed writes:** Returning `T` from `operator[]` or `operator*` yields an rvalue `T`; returning a pointer annotated with `[[creek::lvalue]]` (or `[[creek::cxx::reference]]`) produces an addressable Creek lvalue (`v[i] = 5`, `&v[i]`); `operator[]=` handles writes to non-addressable properties such as bitmasks or sparse maps.
  - Standard C++ operators mangle using official Itanium §5.1.6 and MSVC codes in `DOIR/manglers/mangle.{itanium,msvc}.doir`.

### 5.11 Lambdas and `creek::FunctionReference` (`CK-Lambda`, `CK-LambdaEscape`, `CK-FnRef`)

- **[CK-Lambda] Leading-Return Lambda Expressions:**
  In Creek mode, lambda expressions provide zero-overhead value-type closures with C-style leading return types and zero hidden heap allocation:
  ```c
  auto sq   = [](int x) { return x * x; };
  auto half = [] double(int x) { return x * 0.5; };
  auto fib  = [] int self(int n) { return n <= 1 ? n : self(n - 1) + self(n - 2); };
  auto acc  = [n = 0, const scale](int x) { n += x * scale; return n; };
  auto add  = [](auto a, auto b) { return a + b; };
  ```
  - **Grammar:** `[captures] [LeadingReturnType [self]] [(params)] [[[attrs]]] { body }`, with optional leading attributes and `constexpr` prefix (`constexpr [](int x) { return x * 2; }`).
    Self-named recursive lambdas (`[] Ret self(...)`) require an explicit concrete leading return type; non-recursive lambdas may omit their return type and deduce it from explicit `return` statements.
  - **Captures and auto-detected mutability:** Supports explicit value (`[x]`), pointer-backed reference (`[&y]`), init (`[z = expr]`), `const` captures (`[const x]`), and `[&]` default reference capture for local callbacks (default by-value `[=]` is intentionally omitted so value captures remain explicit at the capture list).
    By-value captures follow C's default-mutable rule unless qualified `const`; Creek automatically inspects whether the lambda body mutates any by-value capture (including field writes, subscript writes, or `v->mutate()` UFCS calls) so non-mutating closures emit a `const Env *` `operator()(...) const` matching C++ ABI, while mutating closures require a non-`const` `Env *`.
  - **C function-pointer decay & C++ ABI interop:** Captureless `[]` lambdas implicitly convert to plain C function pointers `Ret (*)(Params...)` via `std.functions.address`; capturing lambdas reject implicit conversion to raw C function pointers.
    Itanium §5.1.7 and MSVC closure mangling with weak COMDAT linkage remain supported for header-defined lambdas shared with C++.
- **[CK-LambdaEscape] Frame Isolation and Dangling-Capture Diagnostics:**
  - Every lambda establishes an independent function frame: `return` exits the lambda, `defer` unwinds on lambda return, and `break`/`continue`/`goto` cannot cross the lambda boundary.
  - Returning a `[&local]` closure or a `creek::FunctionReference` bound to a local closure or lambda temporary directly from its defining function is diagnosed as a compile-time error.
- **[CK-FnRef] Non-Owning Type-Erased Callable Views (`creek::FunctionReference`):**
  - `creek::FunctionReference(Ret(Params...) const)` (read-only view, `{ const void *environment; Ret (*thunk)(const void *, Params...); }`) and `creek::FunctionReference(Ret(Params...))` (mutable-capable view, `{ void *environment; Ret (*thunk)(void *, Params...); }`) are built-in `constexpr type` constructors lowering to a trivially copyable 2-pointer C-ABI struct with zero heap allocation.
  - Implicitly binds any compatible capturing lambda, captureless lambda, plain function or function pointer, or `struct` defining a compatible free `operator()` (rejecting binding a mutating lambda to a `const` `FunctionReference`).
  - Calling `cb(args...)` lowers directly to `cb.thunk(cb.environment, args...)`, and `.thunk` and `.environment` remain directly readable to unpack into C `(callback, userdata)` APIs (`qsort_r`, `pthread_create`) and bridge cleanly to C++ `std::function_ref`.

### 5.12 C++ ABI Interop (`[[creek::cxx::*]]`) and Explicit RAII Static Warnings (`CK-CxxAttr`, `CK-CxxSpecial`, `CK-CxxTemplate`, `CK-CxxVirtual`, `CK-RAII`)

- **[CK-CxxAttr] Built-in `creek::cxx` Attribute Namespace:**
  All C++-interop attributes live under the nested built-in namespace `[[creek::cxx::*]]` and support `namespace cxx = creek::cxx;` aliases as well as `__has_c_attribute(creek::cxx::*)`:
  - `[[creek::cxx::class]]`, `[[creek::cxx::method(TYPE)]]`, `[[creek::cxx::static_method]]`.
  - `[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]`: pointer type-use qualifiers for C++ lvalue/rvalue reference parameters, return types, and ref-qualified `self` receivers (`&`, `const &`, `&&`, `const &&`, mangled as `R`/`O` on Itanium and `G`/`H` on MSVC).
    `creek::move(&x)` requires a pointer `&x` to a non-`const` lvalue, emits DOIR `std.move` (`V-Move` use-after-move verification), and transfers ownership or selects `[[creek::cxx::rvalue_reference]]` overloads and move constructors without changing runtime representation.
  - Empty `struct {}` retains standard 0-byte C layout; 1-byte C++ empty-object padding is applied only to structs marked with `[[creek::cxx::*]]` attributes (Law 5).
  - `[[creek::cxx::noexcept]]`: marks a function as non-unwinding (`std.symbols.mark_no_unwind`, `Flags.NoUnwind`) so DOIR `lower_defers` elides cleanup landing pads when no throwing calls occur in scope.
- **[CK-CxxSpecial] Split Special Members and Non-Trivial Value ABI:**
  - `[[creek::cxx::constructor]]`, `[[creek::cxx::copy_constructor]]`, `[[creek::cxx::move_constructor]]`, and `[[creek::cxx::destructor]]` mark ordinary free functions inside a `struct` (with `Self *self` first parameter) so Creek mangles them as C++ constructors (`C1`/`C2` complete/base aliases on Itanium; `??0` on MSVC) and destructors (`D1`/`D2` on Itanium; `??1` on MSVC).
  - `[[creek::cxx::copy_constructor]]`, `[[creek::cxx::move_constructor]]`, `[[creek::cxx::destructor]]`, and explicit `[[creek::cxx::non_trivial]]` set `Flags.CxxNonTrivial` on the enclosing record type; `[[creek::cxx::constructor]]` sets `Flags.CxxUserCtor`.
  - Plain by-value passing of a `[[creek::cxx::non_trivial]]` or `[[creek::move_only]]` struct is a compile-time error (Law 2); pass explicit `creek::move(&x)` to transfer ownership (checked by DOIR `V-Move`) or pass by pointer `&x`.
  - DOIR's ABI layers consult `Flags.CxxNonTrivial` / `Flags.CxxUserCtor` (`machine.cxx_abi`) so non-trivial C++ structs pass and return indirectly via hidden pointer / `sret` matching SysV Itanium and Win64 MSVC C++ ABI.
- **[CK-CxxTemplate] C++ Class Template Mangling (`[[creek::cxx::template]]`):**
  - Placing `[[creek::cxx::template]]` on a `constexpr type` constructor (`constexpr type FixedVec(constexpr type T, constexpr int N) { return struct { ... }; }`) records the template stem and `constexpr` type/integer arguments in ECRS so instantiations and their member functions mangle as true C++ class template specializations (`_ZNK7interop8FixedVecIiLi4EE5countEv` on Itanium; `?count@?$FixedVec@H$03@interop@@QEBAHXZ` on MSVC).
- **[CK-CxxVirtual] Explicit Vtable Interop (`[[creek::cxx::virtual]]`, `[[creek::cxx::vtable]]`, `creek::cxx::vtable_pointer`):**
  - Marking a `struct` with `[[creek::cxx::vtable]]` (or marking any member function with `[[creek::cxx::virtual]]`) prepends the ABI-compatible vtable pointer at offset 0 (accessible explicitly via `creek::cxx::vtable_pointer(&obj)`), builds the complete Itanium vtable (`_ZTV...`) and minimal RTTI (`_ZTI...` + `_ZTS...`), stamps `vptr` at the start of every `[[creek::cxx::constructor]]`, and dispatches calls to `[[creek::cxx::virtual]]` functions indirectly through the object's vtable slot.
- **[CK-RAII] Explicit RAII Only — Static Warnings, Zero Hidden Destructor Calls:**
  - Creek **never** auto-synthesizes `defer` or hidden destructor calls for C++ RAII types: cleanup remains 100% explicit via `defer obj->destroy();` or `error defer obj->destroy();` (automatically exception-safe via DOIR `B-Defer` unwinding!).
  - To prevent accidental resource leaks or shallow copies when using C++ RAII types (`struct` with a `[[creek::cxx::destructor]]`), Creek emits four compile-time warnings:
    1. A local variable of a `[[creek::cxx::destructor]]` type whose enclosing block neither registers `defer` calling the destructor nor explicitly calls the destructor / returns / moves the local out (advising `defer h->destroy();`).
    2. An early scope exit (`return`, `break`, `continue`, `goto`) occurring before a `defer` or destructor call has been registered for an already-declared RAII local.
    3. A discarded or uncaptured unnamed temporary of a `[[creek::cxx::destructor]]` type (e.g. `make_handle()`).
    4. Bitwise value copy initialization or bitwise assignment (`Handle b = a;` / `b = a;`) of a type with a `[[creek::cxx::destructor]]`, `[[creek::cxx::copy_constructor]]`, or `[[creek::cxx::move_constructor]]` (guiding callers to invoke the copy/move constructor explicitly).

---

## 6. Single Shared `libECRS` Store and `creek.doir` Lowering Tower

- **[CK-Library] The `doir/creek.doir` Lowering Library and Embedded `doir/creek_stdlib.ck` (`L-Tower`, `L-Lower`):**
  Creek keeps its `-betterC` D compiler surface small by defining a compact DOIR library in [doir/creek.doir](doir/creek.doir) that maps C23 and Creek constructs onto DOIR `std`, plus an embedded pure-Creek library in [doir/creek_stdlib.ck](doir/creek_stdlib.ck) providing `creek::Option(T)`, `creek::Result(T, E)`, `creek::from_cstr`, `creek::Allocator`, `creek::heap_allocator`, `creek::checked_*`, `creek::clz`/`ctz`/`popcount`/`rotl`/`rotr`, `creek::range`, `creek::enumerate`, `creek::reverse`, and `creek::unreachable`:
  - The Creek parser/emitter translates parsed C23 and Creek constructs directly into calls to `creek.*` / `std.*` inside the shared ECRS store through `doir.core.builders`.
  - `doir/creek.doir` defines C23 data-model and lowering rules as thin `always_inline` / `always_comptime` DOIR functions sitting cleanly above `std`, so DOIR's own tower lowers `creek` -> `std` -> target architecture/ABI/OS/format automatically.
- **[CK-Store] Monolithic Shared Entity Store:**
  Creek does not maintain a separate heap-allocated pointer AST or serialize intermediate `.doir` text to invoke DOIR as a subprocess.
  Instead, a single `ecrs.context.Context` holds:
  1. **Preprocessor origin, `.ck` module cache, and promoted header module components** (`creek.components.source`, `HeaderMacros`, cached `.ck` & header DOIR modules).
  2. **`libparse` lossless CST entities** (`parse.cst.SyntaxNode`, `parse.cst.DocumentTokens`) and **disambiguated Creek scope/symbol/type components** (`creek.components.symbols`, `creek.components.types`).
  3. **Emitted `creek.*` calls and lowered DOIR `std.*` IR components** (`doir.core.components.*`, `doir.components.*`), constructed in place through `doir.core.builders` against the loaded `doir/creek.doir` library and evaluated directly via `doir.build.openCommitted`.
- **[CK-MidComptime] Mid-Frontend Comptime Queries:**
  Because Creek and DOIR share one store, Creek emits a `constexpr` declaration or expression into the store against `doir/creek.doir` and invokes DOIR's evaluator directly to obtain concrete integer/aggregate/type results needed for C23 array bounds, `sizeof`, `constexpr if`, `constexpr for`, and generic instantiation.
- **[CK-Output] Unified Code Generation and Inspection:**
  Once DOIR lowers the `creek` layer onto `std`, DOIR's own backend pipeline (`doir.build`) emits native executables, `.o` relocatable objects, `.so` shared libraries, Mizu bytecode, portable C11, or JIT execution.
  `--emit-doir` prints either the high-level `creek.*` IR or the lowered `std.*` IR directly from the shared store using `doir.printer`.
