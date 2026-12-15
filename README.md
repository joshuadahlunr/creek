# Creek

Creek is a strict **ISO C23** (`ISO/IEC 9899:2024`) superset compiler frontend with DOIR extensions, built in `-betterC` D on top of DOIR, `libparse`, `libECRS`, `libdiagnose`, and `libfp`.

## Highlights

- **Strict ISO C23 superset:** Plain `.c` and `.h` files compile unchanged under C23 rules.
  Creek files (`.ck`, headers `.hk`) enable Creek extensions by default, and strict C23 files can still opt in (`--std=creek`) or use underscore-reserved aliases (`_Comptime`, `_Defer`, `_Import`, `_Language`, `_Namespace`, `_Type`, `_Unittest`, `_Using`).
- **DOIR extensions surfaced cleanly in C syntax:**
  - **Blocks as expressions, implicit tail return, & expression `if`:** Any `{ ... expr }` block is a first-class expression yielding its final expression without `;` (usable in operands, calls, postfix `.field`, initializers, and function bodies, where the last expression is automatically returned), alongside labeled/freestanding block early yield (`blk: { break blk: val; }`) and value-producing `if (cond) ... else ...`, lowered to DOIR `B-Result` and `B-If`.
  - **Expression loops:** Both DOIR `B-Loop` value collection (per-iteration values via tail yield or `continue expr;` collected into `T[N]` or a heap buffer `T*` with `creek::loop_size` / `creek::free_loop_result`) and single-value exit via `break expr;` + `else expr`, with labeled loops (`outer: for/while/do`).
  - **Lexical `defer`:** Scope-bound LIFO `defer stmt;` and `defer { ... }` lowered directly to DOIR `B-Defer` (`std.defer`).
  - **Full DOIR `comptime`:** `comptime` variables, blocks, parameters (`comptime type T`, `auto type T`, `comptime int N`), functions, `comptime if` branch splicing (`C-Splice`), `comptime for`/`while`, and first-class `type` constructors evaluated deterministically in-process by DOIR's comptime engine (`jit` / `mizu`).
  - **Namespaces, C++ ABI mangling, & UFCS:** `namespace a::b { ... }`, `a::b::symbol`, `using`, `[[creek::method(TYPE)]]`, `[[creek::cxx_class]]`, target-dispatched Itanium/MSVC C++ ABI mangling, and general UFCS (`x.f(...)`).
  - **DOIR interop & unit tests:** Built-in `doir::` meta/builder/attributes passthrough, `language "name" { ... }`, `import "mod.doir" as ns;` / macro-free `import <hdr.h> as ns;`, `--emit-doir-module`, and `unittest` / `comptime unittest` executed via `creek test`.
  - **Extensible custom attributes (`CK-Attr`):** Opt-in `[[creek::attribute(targets, policy)]]` data/marker structs, active `comptime void` hooks, `comptime type` type-use transformers, `[[creek::ecrs(...)]]`, C23 standard attributes, and GNU `__attribute__` normalization directly over DOIR's ECRS store.
- **Built-in C23 preprocessor & `.creekhdr` header module cache:** Native `#include`, `#define`, `#if`/`#elifdef`/`#elifndef`, `#embed`, `__has_c_attribute`/`__has_attribute`, macro-expansion `libdiagnose` traces, and opportunistic header-to-DOIR-module promotion with Tier 1–4 automatic macro promotion.
- **Small `.doir` lowering library (`doir/creek.doir`):** Creek keeps its `-betterC` D emitter thin by emitting direct calls to a compact DOIR library (`creek.*`) inside DOIR's shared `libECRS` store via `doir.core.builders`; DOIR's tower then lowers `creek` -> `std` -> target automatically.

## File Map

| Path | Role |
| --- | --- |
| [creek.peg](creek.peg) | Canonical `libparse` PEG + Pratt grammar for C23 + Creek extensions. |
| [creek.spec.md](creek.spec.md) | Language specification: C23 baseline, Creek extensions, comptime, namespaces, `CK-Attr`, and `creek.doir` ECRS lowering rules. |
| [doir/creek.doir](doir/creek.doir) | Small DOIR lowering library mapping Creek/C23 constructs (`creek.*`) onto DOIR `std.*`. |
| [roadmap.md](roadmap.md) | Phased implementation plan from walking skeleton through C23, Creek extensions, and Milestone 4 tooling. |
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
