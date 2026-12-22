# Creek

Creek is a **10x simpler C++**: a strict **ISO C23** (`ISO/IEC 9899:2024`) superset compiler frontend that stays inside C's **"no hidden"** discipline, preserves direct **C++ ABI compatibility**, and layers modern systems ergonomics onto DOIR, `libparse`, `libECRS`, `libdiagnose`, and `libfp`.

## Highlights

- **Strict ISO C23 superset with one clean Creek dialect:** Plain `.c` and `.h` files compile unchanged under strict ISO C23 rules.
  Creek files (`.ck`, headers `.hk`) enable Creek extensions by default, and strict C23 files can still opt in (`--std=creek`) or use underscore-reserved aliases (`_Compiles`, `_Defer`, `_Error _Defer`, `_Export`, `_Import`, `_Language`, `_Namespace`, `_Operator`, `_Type`, `_Unittest`, `_Using`).
  There are no dialect-splitting mutability or overloading flags—every `.ck` file reads the same everywhere.
- **No hidden execution & readability at a glance:**
  - **Explicit control flow & pattern-matching `switch`:** Standard C semicolons with unrestricted multi-line `.`/`->`/`?.`/`?->` chaining, explicit `return` in functions, labeled breakable blocks (`blk: { ... break blk val; }`), scoped `if`/`while`/`switch (init; cond)`, `[[noreturn]]` divergence (`creek::unreachable()`, customizable `[[creek::panic_handler]]` + `creek::panic([msg])`, `creek::assert`, `creek::debug_assert`), `creek::nothing`, and exhaustive pattern-matching `switch` (`=>` arms, ranges, struct/`enum union`/`enum struct`/`enum` leading-dot destructuring, `const char[]` string slices via `creek::from_cstr(p)`, and `constexpr switch`).
  - **Range-based `for` & first-class slices (`T[]`) / prefix arrays (`T[N]`):** Headerless `size_t`/`ptrdiff_t`/`int8_t`–`uint64_t`, prefix fixed-size arrays (`int[4] arr`, `const int[4] *p`), runtime slices `T[]` (`T[] a` vs C23 `T a[]`, `.pointer()`, `.length()`, `.at()`, `.subslice()`, array/VLA reassignment, target-typed slice literals `{ 1, 2, 3 }`, dangling-slice warnings), and range-based `for` over `0..<n`, `1..=n`, `creek::range(start, stop, step = 1)`, arrays/VLAs/slices, composable `creek::enumerate` / `creek::reverse` / `creek::reverse_mutable`, destructuring, and custom `operator for` / `operator next` ranges.
  - **`enum struct`, `enum union`, `Option`/`Result`, `?.`/`?->` + `or`, & Law 7 protocols:** Strongly typed scoped `enum struct`, tagged `enum union` sum types with inline-struct multi-field variants (`Rect { int w; int h = 10; };`, `.Rect { .w = 3 }`, `case .Rect { .w, .h } =>`), scoped `void` unit payloads, structural `==`/`!=` on structs, slices, and `enum union`s, pure-Creek dual-stage `constexpr` `creek::Option(T)` / `creek::Result(T, E)` / `creek::Allocator` / `creek::checked_*` / `creek::clz`–`rotr` in [doir/creek_stdlib.ck](doir/creek_stdlib.ck), `creek::Vector(T, N)` & `creek::Distinct(T)`, optional chaining (`?.`/`?->`), dedicated `or` / `or (auto e)` error handling, and user-extensible `operator error` / `operator or`.
  - **Lexical `defer` & `error defer`:** Scope-bound LIFO `defer` and error-path-only `error defer` / `error defer (auto e)` / predicate `error defer (auto rc) if (cond)` (auto-disarmed on normal exit or non-error return), lowered directly to DOIR `B-Defer` (`std.defer`) with unbraced `defer` warnings and automatic ELF64 exception-safe unwinding.
  - **C `errno` bridged at the call:** `creek::from_errno(open(path, O_RDONLY), -1)`, `creek::from_cleared_errno(...)` and `creek::from_error_code(rc)` turn C's `errno` into `creek::Result(T, creek::Errno)` where the call fails; `defer` bodies in predicate-`error defer` functions preserve `errno` for the caller, and reading `errno` in other cleanup warns (`-Werrno-in-defer`).
  - **Unified `constexpr`, deduced `constexpr type` generics, default params, & reflection:** Dual-stage `constexpr` functions + `[[creek::comptime_only]]`, `constexpr` aggregate/slice/`enum union` globals, trailing `constexpr` default function parameters (`F-Default`), deduced leading `constexpr type T` parameters (`T max(constexpr type T, T a, T b)` called as `max(3, 4)` or `max(double, 3, 4.5)`), `auto` & type-constructor pattern parameters (`Option(auto)`, `Box(auto)`), `constexpr if`/`for`/`while` (`C-Splice`), `compiles(...)` validity probes, `constexpr for` reflection (`creek::fields`, `creek::enumerators`, `creek::parameters` with `.entity`, `creek::type_name`, `creek::has_attribute`, `creek::get_attribute`), and deterministic in-process DOIR evaluation (`jit` / `mizu`).
  - **Namespaces, types as namespaces, `->` mutating UFCS, operators, lambdas, & C++ ABI interop:** Implicit tag-as-type (`struct Foo` -> `Foo`), `namespace a::b { ... }`, types as namespaces (`Self`), embedded-value `using` composition, 4-tier UFCS requiring `->` for mutating value calls (`v->push(x)` vs `v.size()`), opt-in `-Wsuggest-const` / `-Wconversion` / `-Wsign-compare`, overload sets (`creek::overload_set(...)`), C++ operator overloading (`operator<=>` synthesizing `<`/`<=`/`>`/`>=`, explicit-only `operator T`, `operator[]=`), leading-return lambdas & `creek::FunctionReference(Ret(Params...) [const])`, and explicit Itanium/MSVC C++ ABI interop (`[[creek::cxx::*]]`, `creek::move(&x)` with DOIR `V-Move`).
  - **First-class `.ck` modules, `export import`, DOIR interop, raw strings, & unit tests:** Private-by-default `.ck` modules (`export`, `import`, transitive `export import`), built-in `doir::` passthrough (including inline assembly), `language "name" { ... }` and raw-delimited `language "name" """..."""`, DOIR multi-quote raw string literals (`"""..."""`), `import "mod.doir" as ns`, macro-free `import <hdr.h> as ns`, `--emit-doir-module`, `-ffreestanding`, and `unittest` / `constexpr unittest` executed via `creek test`.
  - **Extensible custom attributes (`CK-Attr`) & Law 7 lowering hooks:** Opt-in `[[creek::attribute(targets, policy)]]` data/marker structs, active `constexpr void` hooks, `constexpr type` type-use transformers, `[[creek::ecrs(...)]]`, Law 7 attributes (`[[creek::abi]]`, `[[creek::mangler]]`, `[[creek::section]]`, `[[creek::optimize]]`, `[[creek::switch_policy]]`, `[[creek::compile_for]]`, `[[creek::panic_handler]]`, `[[creek::move_only]]`), C23 standard attributes, GNU `__attribute__` normalization, and compile-time queries via `creek::has_attribute` / `creek::get_attribute`.
- **Full ISO C23 closure, built-in preprocessor, & pure-ECRS `.bin.doir` header cache:** Complete C23 `_BitInt(N)` (`1..4096`), `_Float16`/`_Float32`/`_Float64`, distinct `nullptr_t`, `<stdbit.h>`, `<stdckdint.h>`, UCNs, `#warning`, `#elifdef`/`#elifndef`, `#embed`, macro-expansion `libdiagnose` traces, and opportunistic header-to-DOIR-module promotion cached as pure-ECRS `.bin.doir` archives with Tier 1–4 automatic macro promotion.
- **Small `.doir` lowering library (`doir/creek.doir`):** Creek keeps its `-betterC` D emitter thin by emitting direct calls to a compact DOIR library (`creek.*`) inside DOIR's shared `libECRS` store via `doir.core.builders`; DOIR's tower then lowers `creek` -> `std` -> target automatically.

## File Map

| Path | Role |
| --- | --- |
| [TUTORIAL.md](TUTORIAL.md) | Hands-on tutorial covering the Seven Guiding Laws and every Creek extension with runnable examples. |
| [creek.peg](creek.peg) | Canonical `libparse` PEG + Pratt grammar for C23 + Creek extensions. |
| [creek.spec.md](creek.spec.md) | Normative specification: Seven Guiding Laws, C23 baseline, Creek extensions, `CK-Attr`, C++ ABI interop, and `creek.doir` ECRS lowering rules. |
| [doir/creek.doir](doir/creek.doir) | Small DOIR lowering library mapping Creek/C23 constructs (`creek.*`) onto DOIR `std.*`. |
| [doir/creek_stdlib.ck](doir/creek_stdlib.ck) | Lazily loaded pure-Creek library (`Option`, `Result`, `from_cstr`, `Allocator`, `checked_*`, `clz`–`rotr`, `enumerate`, `reverse`, `range`, `unreachable`). |
| [roadmap.md](roadmap.md) | Phased implementation plan from walking skeleton through C23, Creek 1.0 redesign, and Milestone 4 tooling. |
| [source/main.d](source/main.d) | CLI entrypoint (`bin/creek`). |
| [source/creek/driver.d](source/creek/driver.d) | Source dialect selection and top-level driver pipeline. |
| [tests/runner.d](tests/runner.d) | `-betterC` unittest runner (including `libparse` grammar corpus). |
| [tests/creek_run.py](tests/creek_run.py) | End-to-end native ELF, C/C++ ABI parity, header cache, `creek test`, `H-Det`, and negative diagnostic suite. |
| [tools/doctest.py](tools/doctest.py) | Compiles and runs DDoc examples under `-betterC`. |
| [tools/lint.py](tools/lint.py) | Enforces `STYLE.md` and `AGENTS.md` rules. |

## Building and Testing

Requires [dub](https://dub.pm), LDC (`ldc2`), and Python 3.11+.

```sh
dub build --config=creek --compiler=ldc2 --build=release
dub test --compiler=ldc2
python3 tools/doctest.py
python3 tools/lint.py
python3 tests/creek_run.py
```

Read [AGENTS.md](AGENTS.md) and [STYLE.md](STYLE.md) before contributing.
