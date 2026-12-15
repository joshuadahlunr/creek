# Creek Implementation Roadmap

This roadmap sequences Creek using a walking-skeleton-first strategy: stand up a complete end-to-end compilation pipeline on real Linux system headers (`#include <stdio.h>` -> standalone ELF executable) in Milestone 1, complete ISO C23 + `.bin.doir` header caching in Milestone 2, layer on the full Creek extension suite in Milestone 3, and finish with real-world codebases, optimization, and incremental LSP in Milestone 4.

---

## Milestone 0: Repository Scaffold and Specification (Complete)

- **Deliverables:**
  - Top-level `creek` submodule, `dub.json`, `AGENTS.md`, `README.md`, `STYLE.md`, `dscanner.ini`, `tools/lint.py`, and `tools/doctest.py`.
  - Normative design specification [creek.spec.md](creek.spec.md) and initial [creek.peg](creek.peg) grammar corpus.
  - Placeholder driver (`source/creek/driver.d`, `source/main.d`, `tests/runner.d`) wired into workspace tooling.

---

## Milestone 1: Walking Skeleton (`#include <stdio.h>` -> Native ELF Executable) (Complete)

- **Goal:** Compile and execute a real C program using `#include <stdio.h>` and `printf` into a standalone Linux x86-64 dynamic ELF executable (and `-c` `.o` relocatable object) completely in-process through `libparse` + DOIR's shared ECRS store, with zero external `cc`/`ld` dependency.
- **Deliverables:**
  - **`libparse` Grammar Integration (`creek.peg`, `creek.syntax.grammar`):**
    - Add `libparse` dependency to `dub.json` and port [creek.peg](creek.peg) to native `libparse` PEG syntax (`@trivia`, `@token`, `@pratt`, `^` cuts, recovery) including GNU header syntax (`__attribute__`, `__restrict`, `__extension__`, `__asm__` symbol rename, `__builtin_va_list`, underscore keyword aliases) and `import <...> as ns;`.
    - Retire Python `pe>=0.6` (`tools/creek_grammar.py`) and run the grammar corpus directly through `libparse` (`dub test` / `bin/creek --syntax`).
  - **Built-in C23 Preprocessor & Builtin Headers (`creek.components.source`, `creek.preprocess`, `include/`):**
    - Native `-betterC` C23 Phases 1–4: line splicing, comment stripping, `#define`/`#undef` (object & function-like, `...`, `__VA_ARGS__`, `__VA_OPT__`, `#`, `##`), `#if`/`#ifdef`/`#ifndef`/`#elif`/`#elifdef`/`#elifndef`/`#else`/`#endif`, `#include`/`#include_next`, `#pragma once`, `#error`/`#warning`, predefined C23/x86-64 Linux macros, and `MacroOrigin` ECRS provenance.
    - Embedded compiler-builtin freestanding headers (`include/stddef.h`, `include/stdarg.h`, `include/stdbool.h`, `include/limits.h`, `include/float.h`).
  - **In-Memory Header-to-DOIR-Module Promotion (`creek.headers`):**
    - Opportunistically promote guarded top-level `#include`s into in-memory DOIR modules keyed by `(canonical_path, target, dialect, queried_external_macros)`, with automatic textual fallback for unguarded/fragment headers (including internal glibc `<bits/*>`).
    - Attach `HeaderMacros` for `#include` replay and promote Tier 1 constant object-like macros and Tier 2 type/symbol aliases into `export`ed DOIR declarations.
  - **Thin Disambiguator, ECRS Emitter, `doir/creek.doir`, and CLI Driver (`creek.sema`, `creek.emit`, `doir/creek.doir`, `creek.driver`, `main`):**
    - Post-parse `SYN-Typedef` disambiguation over `parse.cst`, lexical scopes, `extern` deduplication, basic `struct`/`union`/`enum`/`typedef`, functions, variadic calls (`printf`), literals, locals, pointers, arithmetic/comparisons, `if`/`while`/`for`/`return`, and `extern` globals (`stdin`/`stdout`/`stderr`).
    - Initial [doir/creek.doir](doir/creek.doir) library defining LP64 `creek.types.*`, `creek.ops.*` promotions/conversions/pointer arithmetic, `creek.memory.*`, `libc.so.6` bindings, and the `_start -> main -> exit` entry wrapper.
    - Driver wiring `doir.build.openCommitted` for standalone ELF executables (`-o`), `-c` `.o` objects, `-E`, `-I`, `-D`, `-U`, `-l`, `--std=c23|creek`, `--syntax`, and `--emit-doir`.
- **Verification:**
  - Real `#include <stdio.h>` programs compile and run natively via `bin/creek`, matching `gcc -std=c23` output and exit codes.
  - Repeated `#include <stdio.h>` hits the in-memory promoted DOIR header module and exports Tier 1 constants (`EOF`, `SEEK_SET`, etc.).
  - `-c` produces an ELF `.o` object linkable with `cc`.
  - `dub test`, `tools/doctest.py`, and `tools/lint.py` pass cleanly with seeded allocation-limit tests.

---

## Milestone 2: Core ISO C23 Completeness and On-Disk Header Cache (Complete)

- **Goal:** Support the core ISO C23 language and serialize promoted header modules to an on-disk cache under `--module-root`.
- **Deliverables:**
  - Full C23 declarators and types: multidimensional arrays, VLAs, function pointers, bitfields, `__int128`/`unsigned __int128`, `long double` (`f80`) and `_Complex` (via DOIR Gap 5), `alignas`/`alignof` (via DOIR Gap 4), `_Atomic`, `volatile`, `thread_local`, `static` locals, C variadic function definitions (`va_list`/`va_start`/`va_arg`/`va_copy`/`va_end`), and static data relocations / `freeze_read_only` (via DOIR Gap 1). Arbitrary-precision `_BitInt(N)` integers remain an explicit compiler error for now.
  - Full C23 initializers (designated, nested, compound literals, empty `{}`), `switch`/`goto`/`do-while`, `constexpr`, `auto`, `typeof`/`typeof_unqual`, `_Generic`, `static_assert`, `#embed`/`__has_embed`, and multi-TU linking.
  - On-disk binary `.creekhdr` header module cache (`<moduleRoot>/_creek_headers/*.creekhdr`, `creek.header_cache`) alongside DOIR's `.bin.doir` cache under `--module-root`, with atomic writes, cyclic type-graph persistence, and transitive dependency / queried-macro staleness invalidation.
  - Tier 3/4 automatic macro promotion (pure expression function-like macros, `INT*_C`/`UINT*_C` suffix macros, runtime accessors such as `<errno.h>`'s `errno`, and `comptime type`-taking `sizeof`/`alignof` macros) plus `--header-stats` diagnostics.
- **Verification:**
  - Multi-feature C23 parity suite and cross-compiler `.o` ABI tests verified bit-for-bit against `gcc -std=c23 -O2 -Wall -Wextra`.
  - Cross-invocation `.creekhdr` header cache reuse (executable & `-c`), `-D` macro-context invalidation, and transitive header edit invalidation verified end-to-end.

---

## Milestone 3: Creek Language Extensions and Cross-Language DOIR Interop (Complete)

- **Goal:** Layer Creek's structural, cleanup, comptime, namespace, C++ ABI mangling, meta/builder, `language`, `unittest`, and extensible custom-attribute extensions thinly onto `doir/creek.doir` and DOIR's own passes, comptime engine, and ABI layer.
- **Deliverables:**
  - **Slice 3.1 — Expression Control Flow & Lexical `defer`:** Expression blocks (`CK-Block` -> `std.run_block` + `std.block_result`) with labeled/freestanding block early yield (`blk: { break blk: val; }`), implicit tail return (`CK-TailReturn`), expression `if`/`else` (`CK-If` -> `std.if`), dual-mode expression loops (`CK-LoopCollect` -> `std.for`/`std.while` for fixed `T[N]` and heap `T *` with `creek::loop_size` / `creek::free_loop_result` + `auto` deduction, `CK-LoopBreak` `break expr;` + `else expr`, labeled loops `outer: for/while/do` with `break outer: val;` / `continue outer:;`, `CK-LoopMix`), optional `;` after braced `struct`/`union`/`enum` definitions in Creek mode, and lexical LIFO `defer` (`CK-Defer` -> `std.defer` / `lower_defers`, plus `CK-DeferJump` / `CK-DeferEscape` diagnostics).
  - **Slice 3.2 — Full DOIR `comptime` & Parameterized Functions:** Normal functions with `comptime` parameters (no separate generic syntax, explicit args by default + `auto type T` -> DOIR `deduced type` `D-Deduce`), polymorphic `creek.ops.*` in `doir/creek.doir`, `comptime` vars/functions/blocks, `comptime type` constructors (`TF-Local`/`S-Struct`), and `comptime if`/`for`/`while` (`C-Splice`).
  - **Slice 3.3 — Namespaces, `using`, Generalized C++ ABI Manglers (`DOIR/manglers/`), `[[creek::method]]`, & UFCS:** `namespace a::b` (`R-Merge`), `namespace alias = ...`, `using`, pure-DOIR `DOIR/manglers/mangle.itanium.doir` (SysV) & `DOIR/manglers/mangle.msvc.doir` (Win64) pasted into `DOIR/abis/` (`T-Optional`), `[[creek::method(TYPE)]]`, `[[creek::cxx_class]]`, `[[creek::link_name]]` / `[[creek::unmangled]]`, and general UFCS (`x.f(...)` / `p->f(...)`) in Creek mode.
  - **Slice 3.4 — `doir::` Meta/Builder Passthrough, `language "name" { ... }`, `import`, & `unittest` / `creek test`:** Built-in `doir::` root namespace exposing `std.meta.*`, `std.meta.builder.*`, `std.attributes.*`, `compiler.builder.*`, and `compiler.levels.*`; `language "name" { ... }` / `_Language` (`I-Language`); `import "mod.doir" as ns;`, macro-free `import <stdio.h> as c;`, and `--emit-doir-module`; plus `unittest { ... }` / `unittest "name" { ... }` / `comptime unittest` lowering to DOIR Wave-F-compatible ECRS `unit_test` functions with `creek::expect` / `creek::expect_equal` and `creek test`.
  - **Slice 3.5 — Extensible Custom Attributes (`CK-Attr`):** Opt-in `[[creek::attribute(targets, policy)]]` with built-in `creek::target::*` and `creek::attr_policy::*` (`unique`, `last_wins`, `repeatable`), three unified forms (Form A Data/Marker `struct`s lowering to `std.meta.attributes.mark`/`set`, Form B Active `comptime void` hooks in pure-SSA comptime mode, Form C `comptime type` `type_use` transformers), `[[creek::ecrs(DoirAttrType, ...)]]` raw DOIR bridge, C23 standard attributes (`nodiscard`, `deprecated`, `maybe_unused`, `noreturn`, `fallthrough`, `unsequenced`, `reproducible`), GNU `__attribute__((...))` normalization (`packed`, `aligned`, `weak`, `visibility`, `section`, `used`, `always_inline`, `noinline`, `constructor`/`destructor`, `alias`), `__has_c_attribute`/`__has_attribute` preprocessor feature-test macros, dedicated unshared parameter entities, and `.creekhdr` namespace + attribute metadata persistence.
- **Verification:**
  - End-to-end execution tests for every Creek extension (including all 3 `CK-Attr` forms, `.creekhdr` namespace/attribute caching, and 6 `CK-Attr` negative diagnostics), negative diagnostics for `CK-LoopMix`/`CK-LoopEscape`/`CK-DeferJump`/`CK-DeferEscape`, `g++`/`c++filt` + `clang++ --target=x86_64-pc-windows-msvc`/`llvm-undname` mangling & cross-object C++ ABI parity, `creek test` execution, and `H-Det` (`jit` vs `mizu`) determinism checks.

---

## Milestone 4: Real-World C23 Codebases, Optimization, Multi-Target, and Incremental LSP

- **Goal:** Compile real multi-TU C23/Creek projects across DOIR targets with debug info, optimization libraries, incremental queries, and LSP support.
- **Deliverables:**
  - Expanded glibc/musl and GNU attribute codegen/warning passes (`section`, `constructor`/`destructor`, `alias`, `nodiscard`/`deprecated` diagnostics).
  - Integration with DOIR's `std/optimize.doir` passes, `-g` DWARF v4 debug info mapped through `MacroOrigin`, and multi-target emission (Linux x86-64, Mizu, ISO C11, future targets).
  - Integration with DOIR Phase 15.6 `I-Language` (`bind_peg_frontend`), incremental `doir.query` early cutoff, seeded edit simulation, and `creek lsp`.
- **Verification:**
  - Multi-TU real-world C subsystems verified against reference compilers, incremental simulation tests, and LSP protocol tests.
