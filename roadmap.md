# Creek Implementation Roadmap

This roadmap sequences Creek from the initial repository scaffold and PEG grammar to a full ISO C23 + Creek compiler frontend built in-process on DOIR's shared `libECRS` store.

---

## Phase 0: Repository Scaffold, Grammar, and Specification (Complete)

- **Deliverables:**
  - Top-level `creek` submodule, `dub.json` (linking `doir` via `capi-static` plus `libecrs`, `libdiagnose`, `libfp`), `AGENTS.md`, `README.md`, `STYLE.md`, `dscanner.ini`, `tools/lint.py`, and `tools/doctest.py`.
  - Canonical executable PEG grammar [creek.peg](creek.peg) covering Phase-4 C23 preprocessing and Phase-7 C23 + Creek syntax, loaded by [tools/creek_grammar.py](tools/creek_grammar.py) and tested by [tests/grammar_test.py](tests/grammar_test.py).
  - Normative design specification [creek.spec.md](creek.spec.md) and this roadmap.
  - Placeholder driver (`source/creek/driver.d`, `source/main.d`, `tests/runner.d`) wired into workspace tooling.
- **Verification:**
  - `uv run tests/grammar_test.py` passes all C23, Creek extension, AST-shape, preprocessor, and negative syntax cases.
  - `python3 tools/lint.py` passes cleanly.

---

## Phase 1: Lexer and Built-in C23 Preprocessor

- **Goal:** Full ISO C23 Translation Phases 1–4 in `-betterC` D with exact `libdiagnose` macro-expansion provenance.
- **Deliverables:**
  - `creek.components.source`: ECRS source-file, include-stack, and macro-expansion origin components.
  - `creek.syntax.lexer`: C23 tokenizer supporting `0b` binary literals, `'` digit separators, `_BitInt` `wb`/`WB` suffixes, hex/decimal floats, `u8` char/string literals, UCNs, `::` and `[[`/`]]`, line splicing, and dialect-aware keyword classification (`.c` strict C23 vs `.ck` Creek).
  - `creek.preprocess`: Built-in C23 preprocessor (`#include`, `#embed`, `#define`, `#undef`, `#if`/`#elifdef`/`#elifndef`, `#line`, `#error`, `#warning`, `#pragma`, `#pragma once`, `__VA_ARGS__`, `__VA_OPT__`, `#`, `##`, predefined macros) with bounded nesting and macro-expansion limits.
- **Verification:**
  - Seeded fuzz + allocation-limit tests (`fp.testing.limitAllocations`) for lexer and preprocessor.
  - Differential test suite comparing `creek -E` against `cc -E -std=c23` on standard system headers (`<stdint.h>`, `<stddef.h>`, `<stdbool.h>`, `<stdio.h>`).

---

## Phase 2: Single-Store ECRS Parser and Differential Verification

- **Goal:** Hand-written recursive-descent + Pratt expression parser populating Creek AST entities directly inside the shared `ecrs.context.Context`.
- **Deliverables:**
  - `creek.components.ast`: Plain-data ECRS AST components for declarations, declarators, C23 attributes, statements, expressions, blocks, `defer`, `comptime`, `namespace`, `using`, `import`, and `doir { ... }` blocks.
  - `creek.syntax.parser`: Context-sensitive parser consulting the lexical typedef/namespace scope table at the four `SYN-Typedef` disambiguation points, with error recovery and `libdiagnose` multi-span diagnostics.
  - `tests/parse_diff.py`: Differential parser harness comparing `bin/creek --syntax` against `creek.peg` on unambiguous corpora.
- **Verification:**
  - Differential agreement with `creek.peg`, bounded recursion depth checks on adversarial nesting, and allocation-failure safety tests.

---

## Phase 3: C23 Type System, Scopes, and Namespaces

- **Goal:** Full ISO C23 semantic analysis and Creek namespace resolution inside the shared ECRS store.
- **Deliverables:**
  - `creek.components.types` and `creek.components.symbols`: Canonical C23 type entities (scalars, `_BitInt(N)`, pointers, arrays, VLAs, functions, structs, unions, bitfields, `enum : T`, `_Atomic`, qualifiers, `typeof`/`typeof_unqual`, `nullptr_t`).
  - `creek.sema.scopes`: Lexical scopes, re-openable `namespace a::b`, namespace aliases, `using` declarations/directives, qualified `::` lookup, and ambiguity diagnostics.
  - `creek.sema.types`: Usual arithmetic conversions, composite types, `auto` deduction, `_Generic` resolution, `constexpr` / ICE validation, `alignas`/`alignof`, and `static_assert`.
- **Verification:**
  - Conformance corpus keyed by rule tag covering C23 typing, conversions, qualifiers, `namespace`/`using` lookup, and rejection diagnostics.

---

## Phase 4: In-Place Lowering of Core C23 to DOIR

- **Goal:** Compile real multi-file C23 programs end-to-end into native ELF64 executables, `.o` relocatable objects, Mizu bytecode, and `--emit-doir` output.
- **Deliverables:**
  - `creek.lower.types`: Lowers C23 types, struct/union layouts, bitfield accessors, and explicit alignments into DOIR type entities via `doir.core.builders`.
  - `creek.lower.expr` and `creek.lower.stmt`: Lowers C23 expressions, control flow (`if`, `switch`, `for`, `while`, `do`, `goto`, labels), stack locals, VLAs, static globals with data relocations, `volatile`, `_Atomic`, `thread_local`, and variadic calls (`va_list`) in place inside the shared ECRS store.
  - `creek.driver`: Wires the lowered shared store into `doir.build` (AOT `.o`/`.so`/executable + JIT) and `doir.printer` (`--emit-doir`).
- **Verification:**
  - End-to-end execution parity tests comparing `creek` native binaries against `gcc -std=c23` / `clang -std=c23`, plus mixed `.o` linking with system C code (`libc`).

---

## Phase 5: Creek Control-Flow Extensions (`if`/Block/Loop Expressions and `defer`)

- **Goal:** Full semantic checking and DOIR lowering for Creek's structured expression and cleanup extensions.
- **Deliverables:**
  - Blocks as first-class expressions (`CK-Block` -> DOIR `B-Result`), implicit tail-expression return from function bodies (`CK-TailReturn`), and value-producing `if`/`else` (`CK-If` -> DOIR `B-If`).
  - Dual-mode expression loops: DOIR `B-Loop` value collection (`CK-LoopCollect` for both comptime `T[N]` and dynamic heap `T*`) and `break expr;` + `else expr` (`CK-LoopBreak`), with `CK-LoopMix` diagnostics.
  - Lexical LIFO `defer` (`CK-Defer` -> DOIR `B-Defer` `std.defer`), enforcing `CK-DeferJump` and `CK-DeferEscape` across `return`, `break`, `continue`, and `goto`.
- **Verification:**
  - Execution tests covering nested `defer` unwinding across every terminator, `B-Loop` array vs heap collection, `break expr;` + `else` fallback, and rejection cases for `CK-LoopMix` / `CK-DeferJump` / `CK-DeferEscape`.

---

## Phase 6: In-Process DOIR `comptime`, First-Class `type` Generics, and DOIR Interop

- **Goal:** Connect Creek's semantic checker directly to DOIR's in-process comptime evaluator inside the shared ECRS store.
- **Deliverables:**
  - Mid-frontend lowering and evaluation of `comptime` variables, `comptime { ... }` blocks, `comptime` functions, and `comptime` expressions usable in every C23 ICE context (array lengths, `_BitInt(N)`, `case`, `alignas`, `static_assert`).
  - `comptime if` branch splicing (`CK-Splice` / `C-Splice`) at top level, namespace scope, struct/union member scope, and expression/statement scope, plus `comptime for`/`while`.
  - First-class `type` values and comptime generic function/type-constructor specialization (`CK-Type`).
  - `import "module.doir" as ns;` (`CK-Import`) and inline `doir { ... }` blocks (`CK-Doir`) parsed directly into the shared ECRS store.
- **Verification:**
  - Differential `H-Det` checks (JIT vs Mizu comptime determinism) and end-to-end tests mixing Creek generics, `.doir` standard-library imports, and inline `doir { ... }` blocks.

---

## Phase 7: Real-World C23 Codebases, Optimization, and Multi-Target Builds

- **Goal:** Compile real multi-TU C23 and Creek projects cleanly across DOIR's targets (Linux x86-64, Mizu, C11, and future Win64/ARM64/Wasm).
- **Deliverables:**
  - System header compatibility pass (GCC/glibc/musl headers, common GNU attributes such as `packed`, `aligned`, `visibility`, `section`, `weak`, `constructor`/`destructor`).
  - Integration with DOIR's `std/optimize.doir` passes (including stack-to-register promotion once landed in DOIR).
  - Driver flags mirroring standard C toolchains (`-c`, `-o`, `-I`, `-D`, `-U`, `-l`, `-L`, `-O`, `-g` DWARF v4 via DOIR).
- **Verification:**
  - Multi-TU C test suites (e.g., c-testsuite, SQLite/lua-sized real C subsystems) built via `creek` and verified against reference C compilers.

---

## Phase 8: Incremental Queries and LSP

- **Goal:** Leverage the shared ECRS store and DOIR's query engine for incremental recompilation and editor tooling.
- **Deliverables:**
  - Query-driven Creek frontend passes integrated with `doir.query` for early cutoff across edits.
  - Language Server Protocol support (`creek lsp`) reusing `doir.lsp` infrastructure for hover, go-to-definition across C/Creek/DOIR boundaries, macro expansion hover, diagnostics, and references.
- **Verification:**
  - Seeded incremental-edit simulation tests (matching `DOIR`'s `doir-simulate` methodology) and LSP protocol tests.
