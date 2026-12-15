# Creek Language Specification

> **Guiding Principle:** Creek is a strict **ISO C23** (`ISO/IEC 9899:2024`) superset that surfaces DOIR's strongest structural, compile-time, and namespace capabilities cleanly in C syntax while lowering in place inside a single shared `libECRS` store.

---

## 1. Dialect Model and C23 Compatibility

- **[C-Superset] Strict ISO C23 Superset:**
  Every strictly conforming ISO/IEC 9899:2024 (C23) translation unit compiles with identical semantics under Creek's C23 mode without requiring source modifications.
- **[C-Dialect] File Extension and Mode Selection:**
  - `.c` and `.h` files default to **strict C23 mode** (`--std=c23`).
  - `.ck` and `.hk` files default to **Creek mode** (`--std=creek`).
  - Passing `--std=creek` enables Creek keywords in `.c`/`.h` files; passing `--std=c23` restricts `.ck`/`.hk` files to strict C23 keywords.
  - Predefined macros: Creek defines `__STDC_VERSION__` as `202311L`, `__CREEK__` as `1`, and `__CREEK_EXTENSIONS__` as `1` in both modes (since underscore aliases are always active), and defines `__CREEK_DIALECT__` as `1` when Creek dialect mode (`.ck`/`.hk` or `--std=creek`) is active.

### Keyword Partition

| Category | Keywords | Availability |
| --- | --- | --- |
| C23 standard | `alignas`, `alignof`, `auto`, `bool`, `break`, `case`, `char`, `const`, `constexpr`, `continue`, `default`, `do`, `double`, `else`, `enum`, `extern`, `false`, `float`, `for`, `goto`, `if`, `inline`, `int`, `long`, `nullptr`, `register`, `restrict`, `return`, `short`, `signed`, `sizeof`, `static`, `static_assert`, `struct`, `switch`, `thread_local`, `true`, `typedef`, `typeof`, `typeof_unqual`, `union`, `unsigned`, `void`, `volatile`, `while` | Always reserved |
| C23 underscore | `_Alignas`, `_Alignof`, `_Atomic`, `_BitInt`, `_Bool`, `_Complex`, `_Decimal32`, `_Decimal64`, `_Decimal128`, `_Generic`, `_Imaginary`, `_Noreturn`, `_Static_assert`, `_Thread_local` | Always reserved |
| Creek extensions | `comptime`, `defer`, `import`, `language`, `namespace`, `type`, `unittest`, `using` | Reserved in Creek mode (`.ck`/`.hk`, `--std=creek`); ordinary identifiers in strict C23 mode |
| Creek safe aliases | `_Comptime`, `_Defer`, `_Import`, `_Language`, `_Namespace`, `_Type`, `_Unittest`, `_Using` | Always reserved (ISO C reserves leading `_` + uppercase for implementations), allowing Creek extensions in strict `.c`/`.h` files |
| Contextual | `as` | Recognized only immediately after `import "..."`; remains an ordinary identifier everywhere else |

---

## 2. Built-in C23 Preprocessor

- **[PP-C23] Full C23 Translation Phases 1–4:**
  Creek implements a native `-betterC` D C23 preprocessor supporting physical line splicing (`\` + newline), comment stripping, tokenization, `#include <...>` / `#include "..."`, C23 `#embed`, object-like and function-like `#define` (including variadic `...`, `__VA_ARGS__`, and C23 `__VA_OPT__`), `#` stringification, `##` token pasting, `#undef`, `#if` / `#ifdef` / `#ifndef` / `#elif` / `#elifdef` / `#elifndef` / `#else` / `#endif`, `#line`, `#error`, C23 `#warning`, `#pragma`, and `#pragma once`.
  An external host preprocessor (`cc -E`) is never required for normal compilation and is used only as a differential test oracle or explicit opt-in diagnostic fallback.
- **[PP-Origin] Macro-Expansion Provenance in ECRS:**
  Every preprocessed byte range carries a source-origin handle in the shared ECRS store recording its spelling location, macro-expansion parent, and `#include` stack.
  Diagnostics emitted through `libdiagnose` render the primary error span alongside the macro call site and definition spans.
- **[PP-Headers] Opportunistic Header-to-DOIR-Module Promotion:**
  Top-level `#include` directives (at file or namespace scope, outside braces or declarations) targeting include-guarded headers (`#pragma once` or classic `#ifndef GUARD / #define GUARD ... #endif`) are automatically promoted into reusable DOIR modules inside the shared ECRS store, keyed by `(canonical_path, target, dialect, queried_external_macros)`.
  During candidate header preprocessing, Creek tracks the exact external macros the header queries (`#ifdef _GNU_SOURCE`, feature-test macros, etc.) so translation units sharing the same relevant configuration share one DOIR module entity without re-parsing.
  Unguarded, non-top-level, or non-self-contained fragment headers (such as `<assert.h>`, X-macro tables, or internal libc `<bits/*>` fragments that rely on caller state) transparently fall back to textual `#include`.
  Plain `#include` preserves flat transitive C visibility and deduplicates identical `extern` prototypes onto canonical DOIR entities (preventing `WF-Unique` collisions).
  Promoted header modules start in-memory inside the shared ECRS store and serialize to two-tier `.bin.doir` caches (with an attached macro-export sidecar) under DOIR's `--module-root`.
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
- **[SYN-Typedef] Post-Parse C Context-Sensitive Disambiguation:**
  Because C's grammar depends on whether an identifier names a type in the active lexical scope, `libparse` parses unambiguous structural nodes and a thin post-parse semantic pass over the ECRS CST consults the lexical symbol table to disambiguate C's four typedef-sensitive points:
  1. `T * x;` inside a block: declaration of pointer `x` when `T` resolves to a type (or comptime type constructor), otherwise multiplication expression `T * x`.
  2. `T (x);` inside a block: declaration of `x` with parenthesized declarator when `T` is a type, otherwise function call `T(x)`.
  3. `(T) - x`, `(T) + x`, `(T) * x`, `(T) & x`: cast of unary expression when `T` is a type name, otherwise binary operator applied to parenthesized expression `(T)`.
  4. `f(T, x)`: passing a type argument to a Creek `comptime type` parameter when `T` resolves to a type in scope.
  In all other positions, Creek's extension syntax (`namespace a::b`, `::`, `defer`, `comptime`, `language "name" { ... }`, `unittest`, `if (...) ... else ...`, `for (...) { ... }`) is syntactically unambiguous.
  In Creek dialect mode (`.ck`/`.hk` / `--std=creek`), the trailing `;` after braced `struct`, `union`, and `enum` type definitions without a declarator is optional (`struct Foo { int x; }`); forward declarations (`struct Foo;`) and strict C23 mode still require `;`.
  Keyword-free expression extensions (`CK-Block`, `CK-TailReturn`, `CK-If`, `CK-LoopCollect`, `CK-LoopBreak`, `CK-UFCS`) are gated to Creek dialect mode so `.c` files remain strictly ISO C23 unless explicit underscore aliases are used.

---

## 4. ISO C23 Semantics and Lowering Through `creek.doir`

Rather than duplicating C23 lowering mechanics across the D frontend, Creek emits calls to a small DOIR library (`doir/creek.doir`, namespace `creek`) inside the shared ECRS store, and DOIR's tower lowers `creek.*` onto `std.*` and the active target backend (`L-Tower`, `L-Lower`):

- **Target-aware scalar and extended numeric types (`creek.types.*`):** Standard C23 integer widths (`bool`, `char`, `short`, `int`, `long`, `long long`, signed/unsigned) are defined as target-parameterized comptime aliases in `doir/creek.doir` over DOIR `std.u1`, `std.i8`–`std.i64`, and `std.u8`–`std.u64` (LP64 on Linux x86-64).
  IEEE-754 `float` and `double` map to `std.f32` and `std.f64`; `long double`, `_BitInt(N)`, `_Complex`, and `_Decimal*` map onto DOIR's extended/optional numeric types or target-legalized helpers in `creek.doir`.
- **C23 operators, promotions, and conversions (`creek.ops.*`):** Integer promotion, usual arithmetic conversions, scaled pointer arithmetic, short-circuit `&&`/`||` and ternary `?:` (via DOIR `block` arguments, `B-Inline`), pre/post `++`/`--`, compound assignments, and explicit/implicit casts are implemented as small `always_inline` DOIR functions in `doir/creek.doir` that lower directly to `std` primitives.
- **Aggregates, enums, bitfields, and alignment:**
  `struct` and `union` lower to DOIR aggregate types (`std.types.union`, `std.types.packed` for `[[gnu::packed]]`); `enum E : T` lowers to its underlying integer type `T` (or ABI-selected integer type when omitted).
  Bitfield accesses emit calls to `creek.bitfield_load` / `creek.bitfield_store`, which lower in `doir/creek.doir` to shift/mask operations over backing integer storage units following the target psABI.
  `alignas(N)` / `_Alignas(N)` attaches DOIR explicit alignment constraints to types, stack slots, and static slots.
- **Memory, concurrency, and TLS:**
  Local addressable variables emit `creek.local` (`std.stack.allocate`); VLAs emit `creek.vla_push` / `creek.vla_pop` (aligned `std.stack.push`/`pop`); `volatile` emits `creek.load_volatile` / `creek.store_volatile` (`std.pointers.load_volatile`/`store_volatile`); `_Atomic` emits `creek.atomic_*` (`std.atomics.*`); `thread_local` maps to `std.static.allocate_thread_local`; file-scope and `static` objects map to DOIR `.rodata`/`.data`/`.bss` static slots with full static data relocations.
- **C23 language features:**
  `nullptr` (`creek.types.nullptr_t`), `constexpr` objects (comptime-validated read-only values), `auto` single-declarator type deduction, `typeof` / `typeof_unqual`, `[[attributes]]` (`nodiscard`, `deprecated`, `fallthrough`, `maybe_unused`, `noreturn`, `unsequenced`, `reproducible`, plus vendor/Creek attributes), empty `{}` zero-initializers (`creek.zero_init`), `_Generic` compile-time type dispatch (`creek.generic_select`), unnamed function parameters, `int f(...)` parameterless variadics, labels before declarations and at block end, and message-optional `static_assert(cond)` (`creek.static_assert` -> `std.assert`) are all first-class C23 semantics.

---

## 5. Creek Language Extensions

### 5.1 Expression Blocks and Expression `if`

- **[CK-Block] Blocks Are Expressions (`B-Result`):**
  Every compound block `{ item_1 ... item_n tail_expr }` is an expression usable in any expression position (initializers, assignments, `return` values, function arguments, unary/binary/ternary operands such as `{ int a = 1; a } + { int b = 2; b }`, postfix member/index/call receivers such as `{ struct Pair p = { 1, 2 }; p }.first`, and nested blocks).
  - When the final element of a block is an expression without a trailing `;`, the block automatically yields the value and type of `tail_expr`, lowering directly to DOIR `std.block_result`.
  - When a block is empty or ends with `;`, a declaration, or a `void` statement, it yields `void` (`std.nothing`).
  - **Labeled and freestanding block early yield:** A block expression may carry a label (`blk: { ... }`) and exit early with `break blk: expr;` (or `break blk:;` for void), and a freestanding value-producing block expression (`int v = { if (bad) break -1; compute() };`) may also early-yield with `break expr;`. Plain statement blocks `{ if (c) break; }` inside loops/`switch` keep standard C `break` targeting the enclosing loop/`switch`.
  - Any `defer` registered inside a block runs in LIFO order **after** `tail_expr` is evaluated into the block's result temporary and **before** the value is handed to the enclosing expression (`B-Defer` + `B-Result`).
  - **Strict C23 compatibility boundaries:**
    - In an initializer (`T x = { ... };`), a C23 braced initializer (`{}`, `{ 1, 2 }`, `{ .a = 1 }`) takes precedence when the braces close the initializer directly (followed by `,`, `;`, or `}`); if followed by an operator (such as `int x = { 1 } + 2;`) or containing statements/declarations (`int x = { int t = 1; t + 2 };`), it parses as a block expression.
    - At the start of a statement (not as a block's final tail expression), a standalone `{ ... }` block terminates that statement at `}` so strict C23 code such as `{ setup(); } *p = 42;` never misparses `*p` as multiplication.
- **[CK-TailReturn] Implicit Tail Return from Functions:**
  In Creek mode, a function body is itself an expression block (`CK-Block`): its final expression without a trailing `;` is automatically returned as the function's result (lowering to DOIR `std.return`, with any active function-scope `defer` statements unwinding after evaluating the tail expression and before returning).
  - Works identically for runtime functions (`int add(int a, int b) { a + b }`), expression-`if`/nested-block tails (`int abs_val(int x) { if (x < 0) { -x } else { x } }`), and `comptime` / `type`-returning functions (`comptime type Vec(comptime type T) { struct { T *data; size_t len; } }`).
  - Explicit `return expr;` continues to work anywhere inside a function or nested expression block (`B-Return`).
  - Appending `;` suppresses the tail value (yielding `void`); falling off the end of a non-`void` function without a tail expression or `return` is a compile-time error in Creek mode (except `main`, which retains C23's implicit `return 0;`).
  - In strict C23 mode (`.c` / `--std=c23`), standard C23 return rules apply unchanged.
- **[CK-If] Value-Producing `if` (`B-If`):**
  `if (cond) then_branch else else_branch` is valid in any expression position and lowers directly to DOIR `std.if`.
  - When used for a non-void value, the `else` branch is required (unless one branch diverges via `return`, `break`, `continue`, `goto`, or `[[noreturn]]`).
  - Both branches must have compatible types under C23 usual arithmetic / composite pointer conversions (or unify to the destination type when one branch diverges).
  - An `if` without `else` in expression position has type `void`.

### 5.2 Expression Loops

Creek supports both DOIR value-collecting loops and single-value exit loops, distinguished unambiguously by how the loop produces its value:

- **[CK-LoopCollect] Value-Collecting Loops (`B-Loop`):**
  When a `for`, `while`, or `do ... while` expression's body produces iteration values (via a non-void trailing expression and/or value-bearing `continue [label:] expr;` targeting that loop) and contains no value-bearing `break [label:] expr;` targeting that loop, the loop lowers through `creek.control.*` onto DOIR's value-collecting loop ABI (`B-Loop`):
  - **Iteration slot values:** Each iteration fills its result slot either by executing `continue [label:] expr;` (which evaluates `expr`, unwinds loop-body `defer`s, and advances to the next iteration) or via the body's trailing yield expression. Bare `continue;` (without a value) and `break` targeting a value-collecting loop are compile-time errors.
  - **Fixed array destination (`T dst[N] = for (...) { expr };`):** fills the inline `T[N]` storage directly with zero heap allocation (diagnosing compile-time-known trip count mismatches).
  - **Dynamic pointer destination (`T *dst = for (...) { expr };`):** grows a heap buffer as iterations run (with `auto` deducing `T *`), with element count readable via built-in `creek::loop_size(dst)` (`std.loop_size`) and releasable via `creek::free_loop_result(dst)` (`std.free_loop_result`).
- **[CK-LoopEscape] No Escaping Dynamic Value-Collecting Loops:**
  Using `break`, `continue`, or `goto` to jump out of or across an enclosing dynamic-size value-collecting loop (such as `break outer:` or `continue outer:` from inside a heap-collecting inner loop) is a compile-time error to prevent leaking the partially constructed heap buffer.
- **[CK-LoopBreak] Single-Value Loop Exit (`break expr;` and `else expr`):**
  A `for`, `while`, or `do ... while` expression whose body exits with `break expr;` yields the unified type of every `break expr;` targeting that loop and its optional `else fallback_expr`:
  - If the loop terminates naturally (condition becomes false), `else fallback_expr` is evaluated and becomes the loop's value.
  - Unless the loop is unconditionally non-terminating (`for (;;)` or `while (true)` with no natural exit), a non-void `break expr;` loop requires an `else` clause.
  - Plain `break;` without an expression yields `void`.
  - **Labeled loops (`outer: for/while/do`):** Any loop may carry a label `outer:` and be targeted from nested loops or blocks via `break outer: expr;`, `break outer:;`, `continue outer: expr;`, and `continue outer:;`.
- **[CK-LoopMix] Mutual Exclusion:**
  A single loop cannot simultaneously collect iteration values (via trailing body yield or `continue expr;`, `CK-LoopCollect`) and execute a value-bearing `break expr;` (`CK-LoopBreak`); violating this is a compile-time diagnostic.

### 5.3 Lexical `defer`

- **[CK-Defer] Block-Scoped Cleanup (`B-Defer`):**
  `defer stmt;` and `defer { ... }` (or `_Defer` in strict C23 mode) register a cleanup action bound to the enclosing lexical block scope and lower directly to DOIR `std.defer` (`lower_defers`).
  - Active defers in exited scopes execute in strict reverse registration order (LIFO) before every scope exit: normal block end, `return`, `break`, `continue`, or `goto` leaving the scope.
  - For `return expr;`, `expr` is evaluated first into the return temporary, then all active defers run, then the function returns that value.
  - A `defer` inside an unreached branch never runs; a `defer` inside a loop body runs at the end of each iteration.
- **[CK-DeferJump] No Jumping Past Initialization of `defer`:**
  Jumping into a block past a `defer` registration via `goto` or `switch` is a compile-time error.
- **[CK-DeferEscape] No Non-Local Exit Out of `defer`:**
  `return`, `break`, `continue`, or `goto` targeting a label outside the `defer` body is a compile-time error.

### 5.4 Full DOIR `comptime` and First-Class `type`

- **[CK-Comptime] Compile-Time Evaluation (`C-Interpret`, `H-Det`):**
  - `comptime` (or `_Comptime`) may qualify variables (`comptime int N = fib(8);`), function parameters (`T max(comptime type T, T a, T b)`), and functions (`comptime int fib(int n)`).
  - `comptime { ... }` and `comptime expr` force compile-time evaluation of an expression or block via DOIR's in-process comptime evaluator (native x64 JIT / Mizu).
  - Any `comptime` value of suitable scalar type is valid wherever C23 requires an integer or arithmetic constant expression (array bounds, `_BitInt(N)`, `alignas`, bitfield widths, enum values, `case` labels, and `static_assert`).
  - Pure ordinary functions called inside a `comptime` context may also be evaluated at compile time following DOIR's `C-Call` / `C-Interpret` rules.
- **[CK-Splice] Compile-Time Branching and Unrolling (`C-Splice`):**
  - `comptime if (cond) { ... } else { ... }` is valid at top level, inside namespaces, inside `struct`/`union` member lists, inside statements, and in expression position.
  - `cond` must evaluate at compile time; only the selected branch is semantically checked and lowered to DOIR (the untaken branch is parsed for syntactic validity and discarded).
  - `comptime for (...) { ... }` and `comptime while (...) { ... }` iterate at compile time, instantiating/unrolling their body per iteration.
- **[CK-Type] First-Class `type` Values and Parameterized Functions:**
  - `type` (or `_Type`) is a comptime-only type whose values are Creek/DOIR types (`comptime type IntPtr = type(int *);`).
  - No separate generic syntax (`<T>` / `template`) is added: ordinary functions with `comptime` parameters (`T max(comptime type T, T a, T b)`, `void fill(comptime int N, int *p)`) lower directly to DOIR functions specialized by DOIR's `C-Specialize` and `S-Struct`.
  - `comptime` arguments are passed explicitly by default (`max(int, a, b)`), while `auto type T` (or `comptime auto type T`) lowers 1:1 to DOIR's `(T: deduced type, ...)` (`D-Deduce`) so call sites omit `T` (`max(a, b)`).
  - Anonymous `struct { ... }`, `union { ... }`, and `enum { ... }` definitions may appear as `type` values (for example, returned by a type-constructor function `comptime type Vec(comptime type T) { struct { T *data; size_t len; } }`).

### 5.5 Namespaces and `using`

- **[CK-Namespace] Namespaces (`R-Merge`):**
  - `namespace a::b { ... }` (or `_Namespace`) introduces or re-opens nested namespaces, mapping directly onto DOIR `namespace` entities.
  - Re-opening the same namespace across one or more headers/files merges its declarations just like DOIR `R-Merge`.
  - `namespace alias = a::b;` defines a namespace alias.
  - Qualified lookup `a::b::symbol` traverses namespaces from the current scope outward; leading `::symbol` resolves from the global translation-unit root.
- **[CK-Using] `using` Declarations and Directives:**
  - `using a::b::symbol;` binds `symbol` as a lexical alias in the current scope.
  - `using namespace a::b;` makes every exported/visible declaration in `a::b` reachable by unqualified lookup in the current scope, diagnosing ambiguous collisions.
  - `using Alias = TypeName;` defines a type alias equivalent to `typedef` with cleaner left-to-right syntax.
- **[CK-Linkage] Target-Dispatched C++ ABI Mangling and `[[creek::method]]`:**
  - Declarations at global (file) scope retain unmangled C ABI symbol names (`foo` links as `foo`).
  - External-linkage declarations inside a namespace `a::b` and exported/extern specializations of functions with leading `comptime` parameters use target-dispatched C++ ABI mangling provided by pure-DOIR ABI manglers (`DOIR/manglers/mangle.itanium.doir` on Linux/SysV and `DOIR/manglers/mangle.msvc.doir` on Windows x64, optional via `T-Optional`), overridable with `[[creek::link_name("...")]]` or `[[creek::unmangled]]`.
  - `[[creek::method(TYPE)]]` on a function validates that its first runtime parameter has type `TYPE *` (or `const`/`volatile` `TYPE *`) and mangles it as a C++ member function of `TYPE` (copying `const`/`volatile` from the receiver pointer, omitting `self` from the mangled parameter list).
  - `[[creek::cxx_class]]` on a `struct` marks it as a C++ `class` (`V` rather than `U`) for MSVC mangling, with no effect on Itanium ABI.
  - `static` declarations inside a namespace remain internal (`STB_LOCAL`) to the translation unit.
- **[CK-UFCS] Uniform Function Call Syntax:**
  - In Creek mode, member calls `x.f(args...)` and `p->f(args...)` check real `struct`/`union` fields first; when no field matches and a function `f` is visible in scope (including `x`'s owning namespace for records), Creek rewrites the call to `f(x, args...)`, automatically taking `&x` when `f`'s first runtime parameter expects `T *` / `const T *` and `x` is an addressable lvalue of type `T`.

### 5.6 DOIR Interop (`doir::`), `language` Blocks, `import`, and `unittest`

- **[CK-DoirMeta] Direct `doir::` Namespace Passthrough:**
  The built-in `doir::` root namespace maps `::` segments 1:1 to DOIR dot paths (`doir::std::meta::*`, `doir::std::meta::builder::*`, `doir::std::attributes::*`, `doir::compiler::builder::*`, `doir::compiler::levels::*`), composable with `namespace meta = doir::std::meta;` and `using namespace doir::std;`, so Creek code can write DOIR passes, queries, and ECRS metaprograms directly without collisions against C identifiers named `std` or `compiler`.
- **[CK-Import] Importing DOIR Modules and Promoted C Headers (`I-Import`):**
  `import "path/to/module.doir" as ns;` (or `_Import`) loads a DOIR module through DOIR's in-process import pipeline and binds its exported DOIR namespace as Creek namespace `ns` (accessed as `ns::item`).
  `import <stdio.h> as c;` and `import "foo.h" as foo;` import the promoted DOIR module of a C/Creek header directly under the chosen namespace (exposing its C declarations and promoted Tier 1–4 comptime constants/functions without leaking textual C macros).
  Omitting `as ns` derives the namespace identifier from the module stem.
  `--emit-doir-module` exports a promoted header module as a standalone `.doir` module importable by pure `.doir` programs via `std.import`.
- **[CK-Language] Embedded `language "name" { ... }` Blocks (`I-Language`):**
  `language "name" { ... }` (or `_Language` in strict C23, matching DOIR's exact syntax) embeds foreign-language code inside a translation unit, namespace, or function body.
  `language "doir" { ... }` parses raw DOIR directly via `doir.core.parse` into the enclosing scope with Creek scope bridging; any other language emits a `doir.core.components.ast.LanguageBlock` straight to DOIR's `I-Language` frontend registry.
- **[CK-Unittest] Integrated DOIR Unit Tests (`unittest` / `creek test`):**
  `unittest { ... }`, `unittest "name" { ... }`, and `comptime unittest "name" { ... }` (or `_Unittest` in strict C23) lower to anonymous DOIR functions marked with DOIR Wave-F-compatible ECRS `unit_test` attributes, omitted with zero overhead in production builds and discovered/executed via `creek test <files>` alongside dual-stage `creek::expect` / `creek::expect_equal` assertions.

### 5.7 Extensible Custom Attributes (`CK-Attr`)

- **[CK-Attr] Opt-in User-Defined Attributes over DOIR ECRS (`AT-Core`, `AT-Set`, `M-Distinct`):**
  Creek extends C23 `[[...]]` attribute syntax so user declarations opted in with `[[creek::attribute(targets, policy)]]` attach typed metadata or run compile-time metaprograms directly inside the shared DOIR ECRS store without inventing a separate syntax or mutating unrelated types:
  - **Built-in constants:** `creek::target::{function, type, field, enumerator, variable, param, type_alias, statement, block, ns, test, type_use, any}` (bitmask) and `creek::attr_policy::{unique, last_wins, repeatable}`.
  - **Form A — Data & Marker Structs:** `[[creek::attribute(targets, policy)]] struct Name { ... }` declares a marker (zero-field) or data attribute lowered directly onto `std.meta.attributes.mark` / `std.meta.attributes.set` (supporting positional and `.field = expr` designated arguments, with `unique` or `last_wins` policy; `type_use` and `repeatable` are diagnosed as errors on structs).
  - **Form B — Active Comptime Hooks:** `[[creek::attribute(targets, policy)]] comptime void hook(doir::std::meta::entity e, ...)` invokes the compile-time hook on each matching target entity before `M-Freeze`, supporting `unique`, `last_wins`, and `repeatable` policies.
  - **Form C — Type-Use Transformers:** `[[creek::attribute(creek::target::type_use)]] comptime type xform(comptime type T, ...)` transforms declarator types in `type_use` positions (`int * [[my::nonnull]] p;`), typically returning a `doir::std::types::distinct_copy(T)` stamped with ECRS metadata (`M-Distinct`).
  - **Pure-DOIR Bridge:** `[[creek::ecrs(DoirAttrType, ...)]]` attaches any DOIR ECRS attribute type directly onto the decorated Creek entity.
  - **Resolution & C23/GNU Compatibility:**
    - `creek::*` resolves built-in Creek attributes (unknown `creek::*` is an error); `gnu::*` and legacy `__attribute__((...))` normalize to the same handler (`packed` -> `std.types.packed`, `aligned` -> `alignas` / `set_alignment_bits`, `weak`, `visibility`, `section`, `alias`, `used`, `always_inline`, `noinline`, `constructor`, `destructor`, with unimplemented GNU attributes ignored for glibc header compatibility).
    - Standard C23 attributes (`nodiscard`, `deprecated`, `fallthrough`, `maybe_unused`, `noreturn`, `unsequenced`, `reproducible`) stamp `creek.attr.*` ECRS components (and `[[fallthrough]]` validates placement on null statements `;`).
    - Multi-segment qualified user attributes (`ns::sub::attr`, `::ns::attr`) resolve against known namespaces/aliases (unknown attribute in a known namespace or unmarked declaration is an error; unknown foreign vendor prefixes such as `clang::*` are silently ignored per C23 §6.7.12.1).
    - Unprefixed user attributes are recognized in Creek mode when declared or imported via `using` into scope (without shadowing standard C23 attributes); `__has_c_attribute(...)` and `__has_attribute(...)` reflect C23 (`202311L`), built-in `creek::*` (`1`), and supported `gnu::*` (`1`) attributes.
    - Attribute metadata (`AttrSpecInfo`) persists across `.creekhdr` header caches (`creek.header_cache`).

---

## 6. Single Shared `libECRS` Store and `creek.doir` Lowering Tower

- **[CK-Library] The `doir/creek.doir` Lowering Library (`L-Tower`, `L-Lower`):**
  Creek keeps its `-betterC` D compiler surface small by defining a compact DOIR library in [doir/creek.doir](doir/creek.doir) that maps C23 and Creek constructs onto DOIR `std`:
  - The Creek parser/emitter translates parsed C23 and Creek constructs directly into calls to `creek.*` (operators, promotions, short-circuit `&&`/`||`/`?:`, pre/post inc/dec, bitfields, VLAs, expression blocks/ifs/loops, `break expr;` + `else expr`, `switch`, `defer`, `static_assert`, and `comptime` helpers) inside the shared ECRS store through `doir.core.builders`.
  - `doir/creek.doir` defines those constructs as thin `always_inline` / `always_comptime` DOIR functions (and `compiler.levels.bind_pass` passes where structural rewriting is needed) sitting cleanly above `std`, so DOIR's own tower lowers `creek` -> `std` -> target architecture/ABI/OS/format automatically.
  - Keeping C23 data-model and lowering rules in `doir/creek.doir` makes `--emit-doir` readable at both the pre-lowering `creek.*` level and the lowered `std.*` level, isolates target-dependent C23 rules inside DOIR comptime code, and makes Creek naturally composable with DOIR's future `I-Language` (`bind_frontend`) model.
- **[CK-Store] Monolithic Shared Entity Store:**
  Creek does not maintain a separate heap-allocated pointer AST or serialize intermediate `.doir` text to invoke DOIR as a subprocess.
  Instead, a single `ecrs.context.Context` holds:
  1. **Preprocessor origin and promoted header module components** (`creek.components.source`, `HeaderMacros`, cached header DOIR modules).
  2. **`libparse` lossless CST entities** (`parse.cst.SyntaxNode`, `parse.cst.DocumentTokens`) and **disambiguated Creek scope/symbol/type components** (`creek.components.symbols`, `creek.components.types`).
  3. **Emitted `creek.*` calls and lowered DOIR `std.*` IR components** (`doir.core.components.*`, `doir.components.*`), constructed in place through `doir.core.builders` against the loaded `doir/creek.doir` library and evaluated directly via `doir.build.openCommitted`.
- **[CK-MidComptime] Mid-Frontend Comptime Queries:**
  Because Creek and DOIR share one store, Creek emits a `comptime` declaration or expression into the store against `doir/creek.doir` and invokes DOIR's evaluator directly to obtain concrete integer/aggregate/type results needed for C23 array bounds, `sizeof`, `comptime if`, and generic instantiation.
- **[CK-Output] Unified Code Generation and Inspection:**
  Once DOIR lowers the `creek` layer onto `std`, DOIR's own backend pipeline (`doir.build`) emits native executables, `.o` relocatable objects, `.so` shared libraries, Mizu bytecode, portable C11, or JIT execution.
  `--emit-doir` prints either the high-level `creek.*` IR or the lowered `std.*` IR directly from the shared store using `doir.printer`.
