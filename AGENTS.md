# AGENTS.md

This file provides architectural rules and guidance for building **Creek**, a strict ISO C23 superset frontend with DOIR extensions built in `-betterC` D on top of DOIR, `libparse`, `libECRS`, `libdiagnose`, and `libfp`.
Read `STYLE.md` before writing or reviewing code, and consult `creek.spec.md` and `roadmap.md` before changing language syntax, semantics, or lowering.

## Core Mission & Architecture

Creek is a single-binary compiler frontend (`bin/creek`, library package `creek`, modules `creek.*`) that links `libparse` and `DOIR` in-process and operates inside a **single shared `libECRS` store**:

- **Strict C23 superset with Seven Guiding Laws:** Standard `.c` and `.h` translation units compile under ISO/IEC 9899:2024 (C23) rules without breaking existing identifiers.
  Creek extensions (`defer`, `error defer`, `constexpr`, `enum struct`, `enum union`, prefix `T[N]` / slices `T[]`, `or (auto e)`, namespaces, types as namespaces, value `using`, `->` mutating UFCS, `.ck`/`.doir`/header `import` & `export import`, and `language` blocks) are enabled by default in `.ck` files (and `.hk` headers), opt-in via `--std=creek`, and accessible via underscore-reserved aliases (`_Compiles`, `_Defer`, `_Error _Defer`, `_Export`, `_Import`, `_Language`, `_Namespace`, `_Operator`, `_Type`, `_Unittest`, `_Using`) in strict C23 mode.
  Every design and implementation change must preserve the Seven Guiding Laws recorded in [creek.spec.md](creek.spec.md): one language with no hidden modes, no hidden execution, readability at a glance, one canonical way per job, explicit C++ ABI boundaries, uniform declaration/use symmetry, and explicit local customizability.
- **Built-in C23 preprocessor and pure-ECRS header-to-DOIR-module promotion:** Creek implements its own C23 preprocessor (`#include`, `#include_next`, `#define`, `#if`, `#elifdef`, `#elifndef`, `#embed`, `#pragma`, `#warning`, `#error`) targeting real system headers (glibc `/usr/include`) with macro-expansion chains attached to `libdiagnose` locations.
  Top-level include-guarded `#include`s opportunistically promote into DOIR modules (keyed by canonical path, target, dialect, and queried external macros) cached directly as pure-ECRS `.bin.doir` archives with automatic textual fallback for fragment or inline-definition headers, attaching `HeaderMacros` for `#include` replay and promoting eligible macros into `export`ed DOIR `comptime` constants, aliases, and polymorphic `always_inline` functions.
- **Single shared `libECRS` store and `doir/creek.doir` lowering library:** Creek's preprocessor origin spans, `libparse` lossless CST entities (`parse.cst`), disambiguated scopes/types, promoted header modules, and emitted DOIR IR all live directly inside the same `ecrs.context.Context` used by `doir` and `doir-core`.
  Rather than hardcoding C23-to-`std` lowering in D, the frontend emits thin calls to [doir/creek.doir](doir/creek.doir) (`creek.*`) in place through `doir.core.builders`, letting DOIR's tower lower `creek` -> `std` -> target automatically (emitting standalone ELF executables and `-c` `.o` files directly via `format.elf.doir` with zero external `cc`/`ld` dependency).
- **Canonical `libparse` PEG grammar:** `creek.peg` is the single executable `libparse` PEG + Pratt grammar for C23 + Creek + GNU header syntax, loaded directly by `parse.peg` and executed by `parse.vm.parseInto`.
  C's four `SYN-Typedef` ambiguities are resolved in a post-parse semantic pass over the ECRS CST so `libparse` remains context-free and incremental.

## Commands

| Check | Command |
| --- | --- |
| Build compiler | `dub build --config=creek --compiler=ldc2` |
| Unittests & grammar corpus | `dub test --compiler=ldc2` |
| Documentation examples | `python3 tools/doctest.py` |
| Layering, naming, style | `python3 tools/lint.py` |
| End-to-end ELF & ABI suite | `python3 tests/creek_run.py` |

`tools/lint.py` and `tools/doctest.py` enforce the mechanical rules from `STYLE.md` (imports, naming, assert messages, member functions and `private` members, `bool` and `out` parameters, test annotations and module order, packed conditionals, tab indentation, layering, 70-line functions, recursion bounds, comment formatting and length, Python docstrings and ordering, and public DDoc examples).
`python3 tools/lint.py --review` also lists, without failing, findings that need a reader's judgment.

## Toolchain and `-betterC` Gotchas

- **LDC only.** `libfp` refuses DMD with a `static assert`.
- **Optimized debug/unittest builds.** `dub.json` enables `optimize` in `debug` and `unittest` build types because DOIR's Mizu comptime dispatch requires tail-call optimization.
- **`tests/runner.d` is explicit.** `-betterC` has no built-in unittest runner, so add every new module with unittests to `tests/runner.d` or its tests silently do not run.
- **No `creek/package.d`.** Keep module imports explicit (`static import creek.driver;`) so dependency provenance stays visible.
- **No `Nullable` of a slice.** Return `std.typecons.Nullable` only of a struct or pointer, never a slice or non-aggregate value.
- **`@nogc nothrow:` propagation.** Do not repeat `@nogc nothrow` on declarations covered by a label, but members of non-template structs/unions and hooks of non-template structs inside functions or `unittest` must state them explicitly.

## Layering & ECRS Discipline

`libfp` is the bottom of the stack; `bc-threads` builds on it; `libdiagnose`, `libECRS`, `Mizu`, and `bc-fetch` on those; `DOIRcore` and `DOIR` on all of them; `creek` sits directly above `DOIR`.

- Put reusable containers, string/UTF-8 utilities, and OS abstractions in `libfp`, diagnostic rendering in `libdiagnose`, C23/Creek-to-`std` lowering logic in `doir/creek.doir`, and core DOIR IR/backend fixes in `DOIR` rather than duplicating them in `creek`'s D code.
- Never import `core.sys.*` or `core.stdc.*` or call OS APIs directly; reach the OS and C runtime through `libfp`.
- Keep all Creek AST/type/scope components plain-data ECRS structs using `ecrs.registry.EntityId` rather than raw pointers, with `getForWriting` / `findForWriting` / `setComponent` for every mutation (`ECRS-Write` is enabled in `tools/lint.py`).
- Bound every recursion and loop over untrusted source input (macro expansion depth, include depth, expression/declarator nesting, comptime evaluation steps) with named limits and report diagnostics through `libdiagnose` instead of aborting or overflowing the stack.

## Verification and Bugs

- Give every data structure with invariants a `validateInvariants` function asserted at write and read boundaries.
- Give every stateful parser, preprocessor, or semantic table a seeded test using `fp.algorithms.Random` and `fp.testing.limitAllocations`, verifying refused allocations leave state unchanged.
- Keep `creek.peg` and `creek.spec.md` synchronized with every syntax or semantic change.
- If you find a bug while working, fix it with a regression test that would have caught it rather than only reporting it.
