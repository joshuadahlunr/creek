# Creek

Creek is a strict **ISO C23** (`ISO/IEC 9899:2024`) superset compiler frontend with DOIR extensions, built in `-betterC` D on top of DOIR, `libECRS`, `libdiagnose`, and `libfp`.

## Highlights

- **Strict ISO C23 superset:** Plain `.c` and `.h` files compile unchanged under C23 rules.
  Creek files (`.ck`, headers `.hk`) enable Creek extensions by default, and strict C23 files can still opt in or use underscore-reserved aliases (`_Defer`, `_Comptime`, `_Doir`, `_Namespace`, `_Using`).
- **DOIR extensions surfaced cleanly in C syntax:**
  - **Blocks as expressions, implicit tail return, & expression `if`:** Any `{ ... expr }` block is a first-class expression yielding its final expression without `;` (usable in operands, calls, postfix `.field`, initializers, and function bodies, where the last expression is automatically returned), alongside value-producing `if (cond) ... else ...`, lowered to DOIR `B-Result` and `B-If`.
  - **Expression loops:** Both DOIR `B-Loop` value collection (per-iteration values collected into `T[N]` or a heap buffer `T*`) and single-value exit via `break expr;` + `else expr`.
  - **Lexical `defer`:** Scope-bound LIFO `defer stmt;` and `defer { ... }` lowered directly to DOIR `B-Defer` (`std.defer`).
  - **Full DOIR `comptime`:** `comptime` variables, blocks, parameters, functions, `comptime if` branch splicing (`C-Splice`), `comptime for`/`while`, and first-class `type` values/generics evaluated in-process by DOIR's comptime engine.
  - **Namespaces:** `namespace a::b { ... }`, `a::b::symbol`, `using a::b::symbol;`, `using namespace a::b;`, and namespace aliases mapped directly to DOIR `namespace` entities.
  - **DOIR interop:** `import "path.doir" as ns;` and inline `doir { ... }` blocks sharing the same ECRS store.
- **Built-in C23 preprocessor:** Native `#include`, `#define`, `#if`/`#elifdef`/`#elifndef`, `#embed`, and macro expansion with full `libdiagnose` call-site traces.
- **Small `.doir` lowering library (`doir/creek.doir`):** Creek keeps its `-betterC` D emitter thin by emitting direct calls to a compact DOIR library (`creek.*`) inside DOIR's shared `libECRS` store via `doir.core.builders`; DOIR's tower then lowers `creek` -> `std` -> target automatically.

## File Map

| Path | Role |
| --- | --- |
| [creek.peg](creek.peg) | Canonical PEG grammar for C23 + Creek extensions. |
| [creek.spec.md](creek.spec.md) | Language specification: C23 baseline, Creek extensions, comptime, namespaces, and `creek.doir` ECRS lowering rules. |
| [doir/creek.doir](doir/creek.doir) | Small DOIR lowering library mapping Creek/C23 constructs (`creek.*`) onto DOIR `std.*`. |
| [roadmap.md](roadmap.md) | Phased implementation plan from preprocessor and parser through full C23 + Creek self-hosting milestones. |
| [source/main.d](source/main.d) | CLI entrypoint (`bin/creek`). |
| [source/creek/driver.d](source/creek/driver.d) | Source dialect selection and top-level driver types. |
| [tests/runner.d](tests/runner.d) | `-betterC` unittest runner. |
| [tests/grammar_test.py](tests/grammar_test.py) | Executable corpus validating `creek.peg` on C23 and Creek syntax. |
| [tools/creek_grammar.py](tools/creek_grammar.py) | `pe`-based loader and parser for `creek.peg`. |
| [tools/doctest.py](tools/doctest.py) | Compiles and runs DDoc examples under `-betterC`. |
| [tools/lint.py](tools/lint.py) | Enforces `STYLE.md` and `AGENTS.md` rules. |

## Building and Testing

Requires [dub](https://dub.pm), LDC (`ldc2`), Python 3.11+, and `uv`.

```sh
dub build --config=creek --compiler=ldc2
dub test --compiler=ldc2
python3 tools/doctest.py
python3 tools/lint.py
uv run tests/grammar_test.py
```

Read [AGENTS.md](AGENTS.md) and [STYLE.md](STYLE.md) before contributing.
