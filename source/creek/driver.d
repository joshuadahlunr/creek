/// Top-level compiler driver connecting Creek preprocessing, `libparse` CST parsing, header-to-DOIR-module promotion, ECRS lowering, and in-process DOIR native code generation.
module creek.driver;

static import creek.components.source;
static import creek.comptime_eval;
static import creek.emit_interop;
static import creek.emit_overload;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.headers;
static import creek.preprocess;
static import creek.preprocess_macro;
static import creek.syntax.grammar;
static import creek.types;
static import diagnose;
static import doir.build;
static import doir.components.source;
static import doir.core.builders;
static import doir.core.components.source;
static import doir.core.comptime;
static import doir.core.emission;
static import doir.core.jit;
static import doir.core.jit_native;
static import doir.core.positions;
static import doir.core.strings;
static import doir.engine.locations;
static import doir.module_cache;
static import doir.query;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.os;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import fp.string.numbers;
static import parse.cst;
static import parse.vm;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Selects which language dialect applies to a translation unit.
enum Dialect : ubyte {
	/// ISO/IEC 9899:2024 (strict C23); Creek extensions require underscore aliases or explicit opt-in.
	strictC23,
	/// Full Creek superset (C23 plus expression `if`/loops, `defer`, `comptime`, namespaces, and DOIR interop).
	creek,
}

/// Selects what artifact or output `compileSource` / `compileFile` produces.
enum ActionKind : ubyte {
	/// Compile and link a standalone Linux x86-64 dynamic ELF executable directly through DOIR.
	compileExecutable,
	/// Emit a relocatable ELF `.o` object file directly through DOIR (`-c`).
	compileObject,
	/// Emit a dynamic shared ELF `.so` library directly through DOIR (`-shared`).
	compileShared,
	/// Run Phases 1–4 preprocessing only (`-E`).
	preprocessOnly,
	/// Preprocess and syntax-check with `libparse` without lowering (`--syntax`).
	checkSyntax,
	/// Lower to DOIR in ECRS and format the generated DOIR IR (`--emit-doir`).
	emitDoir,
	/// Emit a standalone importable `.doir` module with exported declarations and promoted macros (`--emit-doir-module`).
	emitDoirModule,
	/// Compile and run all `unittest` and `comptime unittest` declarations in-process through DOIR's JIT (`creek test`).
	runTests,
}

/// Controls opportunistic `#include` header-to-DOIR-module promotion.
enum HeaderModulePolicy : ubyte {
	/// Promote self-contained guarded headers into reusable DOIR `creek_mod_*` namespaces.
	enabled,
	/// Force pure textual C23 `#include` expansion (`--no-header-modules`).
	disabled,
}

/// Compiler warning controls configured via `-Wall`, `-Werror`, `-W*`, and `-Wno-*` CLI flags.
struct WarningFlags {
	bool wError = false; /// Treat any emitted compiler warning as a fatal error (`-Werror`).
	bool wAll = false; /// Enable broad standard warnings (`-Wall`).
	bool wConversion = false; /// Warn on implicit narrowing / signedness-changing arithmetic conversions (`-Wconversion`).
	bool wSignCompare = false; /// Warn on mixed signed/unsigned integer comparisons (`-Wsign-compare`).
	bool wSuggestConst = false; /// Opt-in warning when a non-`const` member receiver/parameter is never mutated (`-Wsuggest-const`).
	bool wNodiscard = true; /// Warn when discarding the return value of a `[[nodiscard]]` call (`-Wno-unused-result` disables).
	bool wDeprecated = true; /// Warn when referencing a `[[deprecated]]` declaration (`-Wno-deprecated-declarations` disables).
	bool wRaii = true; /// Warn when a `[[creek::cxx::destructor]]` local exits scope without cleanup (`-Wno-raii` disables).
	bool wErrnoInDefer = true; /// Warn when a `defer` body reads `errno` that earlier cleanup may have overwritten (`CK-ErrnoDefer`; `-Wno-errno-in-defer` disables).
}

/// Configuration for one Creek compilation unit.
struct CompileOptions {
	const(char)[] sourcePath; /// Display and include-resolution path for the primary source file.
	const(char)[] outputPath; /// Output file path (`-o`), or empty for the action's default.
	const(char)[] doirPreludeDir; /// Directory holding DOIR's `builtin.doir`, `std/standard.doir`, and `reference/`.
	const(char)[] doirModuleRoot; /// Optional `--module-root` directory for DOIR `.bin.doir` caches (empty = disabled).
	const(char[])[] includeDirs; /// User `-I` include search directories.
	const(char[])[] systemIncludeDirs; /// Extra `-isystem` include search directories.
	const(char[])[] forceIncludes; /// Files force-included via `-include` before each translation unit.
	const(char[])[] defines; /// Command-line `-D` macro definitions (`NAME` or `NAME=VALUE`).
	const(char[])[] undefines; /// Command-line `-U` macro undefinitions.
	const(char[])[] libraries; /// Extra `-l` dynamic libraries beyond `libc.so.6`.
	const(char[])[] libraryDirs; /// Extra `-L` library search directories.
	const(char[])[] linkerFlags; /// Extra `-Wl,...` flags forwarded when linking external objects/archives.
	const(char[])[] linkObjects; /// Precompiled `.o` / `.a` / `.so` inputs linked alongside compiled sources.
	const(char)[] depFilePath; /// Optional Make dependency output file path (`-MF`).
	const(char)[] depTarget; /// Optional explicit Make target name (`-MT`).
	const(char)[] targetName; /// Optional DOIR backend target (`x86_linux`, `x86_32_linux`, `c11`, `mizu`, `x86_freestanding`).
	Dialect dialect = Dialect.strictC23; /// Active language dialect.
	ActionKind action = ActionKind.compileExecutable; /// Compilation pipeline endpoint.
	HeaderModulePolicy headerModules = HeaderModulePolicy.enabled; /// Opportunistic header promotion switch.
	doir.core.comptime.ComptimeHost comptimeHost = doir.core.comptime.ComptimeHost.auto_; /// DOIR comptime evaluation host (`auto_`, `jit`, or `mizu`).
	double comptimeTimeout = 0; /// Seconds one comptime evaluation may run (`--comptime-timeout`), or `0` to guess them from the program's size.
	WarningFlags warnings; /// Active compiler warning toggles (`-Wall`, `-Werror`, `-Wsuggest-const`, etc.).
	bool explicitDialect = false; /// True when `--std=*` was specified explicitly rather than inferred per file.
	bool emitDeps = false; /// True when `-M` or `-MD` Make dependency output is requested.
	bool depsOnly = false; /// True when `-M` requests dependency generation without compiling.
	bool depPhony = false; /// True when `-MP` emits phony targets for included headers.
	bool freestanding = false; /// True under `-ffreestanding` (sets `__STDC_HOSTED__=0`, omits `libc.so.6`).
	bool pthread = false; /// True under `-pthread` (defines `_REENTRANT` and links `pthread`).
	bool debugInfo = false; /// True under `-g` (selects DOIR `targets.x86_linux_dwarf` backend for DWARF v4 debug info).
}

/// Outcome and owned outputs of a single Creek compilation.
/// Release with `scope(exit) free(result)`.
struct CompileResult {
	bool ok = false; /// True when compilation succeeded with no errors.
	fp.string.String outputText; /// Preprocessed C (`-E`) or formatted DOIR (`--emit-doir`) output; owned.
	fp.string.String errorText; /// Human-readable diagnostic text on failure; owned.
	fp.string.String warningText; /// Accumulated non-fatal compiler warning lines; owned.
	size_t promotedHeaders = 0; /// Count of newly promoted header DOIR modules.
	size_t cacheHits = 0; /// Count of promoted header module cache hits (in-memory plus on-disk).
	size_t diskCacheHits = 0; /// Count of promoted header module hits served from on-disk `.bin.doir` files.
	size_t textualFallbacks = 0; /// Count of guarded headers that fell back to textual inclusion.
}


// --- public API --------------------------------------------------------------

/// Determines the default language dialect for a source file path from its extension.
///
/// Params:
///     path = File path to inspect (case-sensitive extension match).
///
/// Returns:
///     `Dialect.creek` for `.ck` and `.hk` files, and `Dialect.strictC23` for `.c`, `.h`, or any other extension.
///
/// Examples:
/// ---
/// assert(dialectForPath("main.ck") == Dialect.creek);
/// assert(dialectForPath("types.hk") == Dialect.creek);
/// assert(dialectForPath("legacy.c") == Dialect.strictC23);
/// assert(dialectForPath("stdio.h") == Dialect.strictC23);
/// ---
Dialect dialectForPath(const(char)[] path) @safe {
	if (fp.string.endsWith(path, ".ck")) return Dialect.creek;
	if (fp.string.endsWith(path, ".hk")) return Dialect.creek;
	return Dialect.strictC23;
}

/// Releases all owned string buffers inside `result`.
///
/// Params:
///     result = Compilation result to release.
///
/// Examples:
/// ---
/// CompileResult outcome;
/// free(outcome);
/// assert(!outcome.ok);
/// ---
void free(ref CompileResult result) {
	fp.string.free(result.outputText);
	fp.string.free(result.errorText);
	fp.string.free(result.warningText);
	result = CompileResult.init;
}

/// Discovers the DOIR prelude directory containing `builtin.doir` and `std/standard.doir`.
/// Checks `explicitPath`, `$DOIR_PRELUDE`, paths relative to `executablePath`, and standard local fallbacks.
///
/// Params:
///     executablePath = `argv[0]` path of the running `creek` binary, or empty.
///     explicitPath = Optional `--doir-prelude` CLI override, or empty.
///
/// Returns: Owned directory path string, or an empty `String` if no DOIR prelude was located.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto found = discoverDoirPrelude("", "/nonexistent/doir/dir");
/// scope(exit) fp.string.free(found);
/// assert(fp.string.slice(found).length >= 0);
/// ---
fp.string.String discoverDoirPrelude(const(char)[] executablePath, const(char)[] explicitPath = null) {
	if (explicitPath.length > 0 && hasPreludeFiles(explicitPath)) {
		const copy = fp.string.clone(explicitPath);
		if (!copy.isNull) return cast(fp.string.String) copy.get;
	}
	auto envPath = readEnvironmentVariable("DOIR_PRELUDE");
	if (fp.string.size(envPath) > 0 && hasPreludeFiles(fp.string.slice(envPath)))
		return envPath;
	fp.string.free(envPath);

	if (executablePath.length > 0) {
		auto relative = probeExecutablePrelude(executablePath);
		if (fp.string.size(relative) > 0) return relative;
	}
	static immutable string[3] fallbackDirs = [".", "../DOIR", "DOIR"];
	foreach (candidate; fallbackDirs) {
		if (!hasPreludeFiles(candidate)) continue;
		const copy = fp.string.clone(candidate);
		if (!copy.isNull) return cast(fp.string.String) copy.get;
	}
	return fp.string.String.init;
}

/// Compiles in-memory C23 or Creek `source` according to `options` inside a single shared ECRS context.
///
/// Params:
///     source = Primary source text.
///     options = Compilation configuration.
///
/// Returns: Owned `CompileResult` holding status, diagnostics, and any text output.
///
/// Examples:
/// ---
/// CompileOptions opts;
/// opts.sourcePath = "sample.c";
/// opts.action = ActionKind.emitDoir;
/// auto outcome = compileSource("int main(void) { return 0; }\n", opts);
/// scope(exit) free(outcome);
/// assert(outcome.ok);
/// ---
CompileResult compileSource(const(char)[] source, ref const CompileOptions options) @trusted {
	CompileResult outcome;
	auto store = ecrs.context.create();
	scope(exit) {
		creek.emit_state.freeAllHeaderExports(store);
		creek.components.source.freeAllSourceComponents(store);
		ecrs.context.free(store);
	}
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	engine.strings = &strings;
	engine.trackDependencies = false;

	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	if (!creek.syntax.grammar.loadGrammar(grammar, options.dialect))
		return failDriver(outcome, "failed to load Creek PEG grammar");
	creek.syntax.grammar.CreekGrammar c23Grammar;
	scope(exit) creek.syntax.grammar.free(c23Grammar);
	const(creek.syntax.grammar.CreekGrammar)* c23GrammarPtr = &grammar;
	if (options.dialect == Dialect.creek) {
		if (!creek.syntax.grammar.loadGrammar(c23Grammar, Dialect.strictC23))
			return failDriver(outcome, "failed to load strict C23 PEG grammar");
		c23GrammarPtr = &c23Grammar;
	}

	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	if (!creek.types.initialize(types))
		return failDriver(outcome, "out of memory initializing type table");
	types.targetModel = targetDataModelForOptions(options);

	auto rootBlock = doir.core.builders.createRoot(store);
	auto typesBlock = doir.core.builders.createRoot(store);
	if (rootBlock.block == ecrs.registry.invalidEntity || typesBlock.block == ecrs.registry.invalidEntity)
		return failDriver(outcome, "out of memory creating DOIR root block");

	immutable emitMode = emitModeForOptions(options);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	if (!creek.emit_state.initializeEmitState(state, store, strings, grammar, types, rootBlock, emitMode))
		return failDriver(outcome, "out of memory initializing emitter state");
	if (!configureEmitStateForDriver(state, typesBlock, engine, options))
		return failDriver(outcome, "out of memory configuring emitter state");

	if (!prepareRootPrelude(state, engine, options, outcome))
		return outcome;

	creek.headers.HeaderModuleCache headerCache;
	scope(exit) creek.headers.free(headerCache);
	creek.preprocess.PreprocessOptions preOptions = buildPreprocessOptions(options, headerCache, store, strings, grammar, c23GrammarPtr, types, rootBlock, typesBlock);
	if (headerCache.store !is null)
		state.headerCachePtr = &headerCache;

	const sourcePath = options.sourcePath.length > 0 ? options.sourcePath : "<stdin>";
	state.currentSourcePath = sourcePath;
	if (headerCache.store !is null && options.dialect == Dialect.creek)
		cast(void) creek.headers.registerActiveCreekRoot(headerCache, sourcePath);
	auto unitEnv = SingleUnitEnv(&store, &strings, &engine, &grammar, rootBlock, &preOptions, sourcePath, source);
	return finishSingleUnitCompile(outcome, unitEnv, state, headerCache, options);
}

private struct SingleUnitEnv {
	ecrs.context.Context* store = null;
	doir.core.strings.Strings* strings = null;
	doir.query.QueryEngine* engine = null;
	const(creek.syntax.grammar.CreekGrammar)* grammar = null;
	doir.core.builders.BlockBuilder rootBlock;
	const(creek.preprocess.PreprocessOptions)* preOptions = null;
	const(char)[] sourcePath;
	const(char)[] source;
}

private CompileResult finishSingleUnitCompile(ref CompileResult outcome, ref SingleUnitEnv unitEnv, ref creek.emit_state.EmitState state, ref const creek.headers.HeaderModuleCache headerCache, ref const CompileOptions options) @trusted {
	auto store = unitEnv.store;
	auto strings = unitEnv.strings;
	auto engine = unitEnv.engine;
	const grammar = unitEnv.grammar;
	auto rootBlock = unitEnv.rootBlock;
	const sourcePath = unitEnv.sourcePath;
	auto preprocessed = creek.preprocess.preprocessSource(*store, sourcePath, unitEnv.source, *unitEnv.preOptions);
	scope(exit) creek.preprocess.free(preprocessed);
	copyHeaderStats(outcome, headerCache);
	if (!preprocessed.ok)
		return failDriver(outcome, fp.string.slice(preprocessed.errorMessage));
	state.programBytes += fp.string.size(preprocessed.output);
	if (fp.string.size(preprocessed.warningText) > 0) {
		if (!fp.string.concatenate(state.warningText, fp.string.slice(preprocessed.warningText)))
			return failDriver(outcome, "out of memory buffering preprocessor warnings");
		if (options.action == ActionKind.preprocessOnly && !fp.string.concatenate(outcome.warningText, fp.string.slice(preprocessed.warningText)))
			return failDriver(outcome, "out of memory buffering preprocessor warnings");
	}
	if (options.emitDeps) {
		if (!emitMakeDependencies(outcome, sourcePath, fp.dynarray.slice(preprocessed.includedDeps), options))
			return outcome;
		if (options.depsOnly) {
			outcome.ok = true;
			return outcome;
		}
	}

	if (options.action == ActionKind.preprocessOnly)
		return finishTextAction(outcome, fp.string.slice(preprocessed.output));
	const parsed = creek.syntax.grammar.parseInto(*grammar, *store, fp.string.slice(preprocessed.output));
	if (!parsed.ok)
		return failSyntax(outcome, *store, preprocessed.unitEntity, sourcePath, fp.string.slice(preprocessed.output), parsed);
	if (options.action == ActionKind.checkSyntax) {
		outcome.ok = true;
		return outcome;
	}
	return lowerAndBuild(outcome, state, *engine, *strings, rootBlock, sourcePath, unitEnv.source, preprocessed, parsed.root, options);
}

/// Reads `filePath` from disk and compiles it according to `options`.
///
/// Params:
///     filePath = Path to the `.c` or `.ck` input file.
///     options = Compilation configuration (`sourcePath` defaults to `filePath` when empty).
///
/// Returns: Owned `CompileResult` holding status, diagnostics, and any text output.
///
/// Examples:
/// ---
/// CompileOptions opts;
/// auto outcome = compileFile("no/such/file.c", opts);
/// scope(exit) free(outcome);
/// assert(!outcome.ok);
/// ---
CompileResult compileFile(const(char)[] filePath, ref const CompileOptions options) {
	CompileResult outcome;
	const read = fp.io.readFile(filePath);
	if (read.isNull) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		cast(void) fp.string.append(message, "cannot read input file `", filePath, "`");
		return failDriver(outcome, fp.string.slice(message));
	}
	auto text = cast(fp.string.String) read.get;
	scope(exit) fp.string.free(text);
	CompileOptions effective = options;
	if (effective.sourcePath.length == 0) effective.sourcePath = filePath;
	return compileSource(fp.string.slice(text), effective);
}

/// Compiles and links one or more C23/Creek source files in `filePaths` inside a single shared ECRS context and `HeaderModuleCache`.
///
/// Params:
///     filePaths = Slice of input `.c` / `.ck` source file paths.
///     options = Compilation configuration.
///
/// Returns: Owned `CompileResult` holding status, diagnostics, and any text output.
///
/// Examples:
/// ---
/// CompileOptions opts;
/// auto outcome = compileFiles(null, opts);
/// scope(exit) free(outcome);
/// assert(!outcome.ok);
/// ---
CompileResult compileFiles(const(char[])[] filePaths, ref const CompileOptions options) @trusted {
	CompileResult outcome;
	if (filePaths.length == 0) {
		if (options.linkObjects.length > 0 && (options.action == ActionKind.compileExecutable || options.action == ActionKind.compileShared)) {
			auto outOwned = defaultOutputPath(options.linkObjects[0], options.action);
			scope(exit) fp.string.free(outOwned);
			const outPath = options.outputPath.length > 0 ? options.outputPath : fp.string.slice(outOwned);
			return linkWithHostCompiler(outcome, "", outPath, options);
		}
		return failDriver(outcome, "missing input file");
	}
	if (filePaths.length == 1)
		return compileFile(filePaths[0], options);
	if (options.action == ActionKind.compileObject)
		return failDriver(outcome, "cannot combine `-c` with multiple input files");

	auto store = ecrs.context.create();
	scope(exit) {
		creek.emit_state.freeAllHeaderExports(store);
		creek.components.source.freeAllSourceComponents(store);
		ecrs.context.free(store);
	}
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	engine.strings = &strings;
	engine.trackDependencies = false;

	creek.syntax.grammar.CreekGrammar creekGrammar;
	scope(exit) creek.syntax.grammar.free(creekGrammar);
	creek.syntax.grammar.CreekGrammar c23Grammar;
	scope(exit) creek.syntax.grammar.free(c23Grammar);
	if (!creek.syntax.grammar.loadGrammar(creekGrammar, Dialect.creek)
		|| !creek.syntax.grammar.loadGrammar(c23Grammar, Dialect.strictC23))
		return failDriver(outcome, "failed to load Creek/C23 PEG grammars");

	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	if (!creek.types.initialize(types))
		return failDriver(outcome, "out of memory initializing type table");
	types.targetModel = targetDataModelForOptions(options);

	auto rootBlock = doir.core.builders.createRoot(store);
	auto typesBlock = doir.core.builders.createRoot(store);
	if (rootBlock.block == ecrs.registry.invalidEntity || typesBlock.block == ecrs.registry.invalidEntity)
		return failDriver(outcome, "out of memory creating DOIR root block");

	immutable emitMode = emitModeForOptions(options);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	const initialGrammar = options.dialect == Dialect.creek ? &creekGrammar : &c23Grammar;
	if (!creek.emit_state.initializeEmitState(state, store, strings, *initialGrammar, types, rootBlock, emitMode))
		return failDriver(outcome, "out of memory initializing emitter state");
	if (!configureEmitStateForDriver(state, typesBlock, engine, options))
		return failDriver(outcome, "out of memory configuring emitter state");
	state.tuCount = filePaths.length;

	if (!prepareRootPrelude(state, engine, options, outcome))
		return outcome;

	creek.headers.HeaderModuleCache headerCache;
	scope(exit) creek.headers.free(headerCache);
	creek.preprocess.PreprocessOptions preOptions = buildPreprocessOptions(options, headerCache, store, strings, creekGrammar, &c23Grammar, types, rootBlock, typesBlock);
	if (headerCache.store !is null)
		state.headerCachePtr = &headerCache;
	auto multiEnv = MultiUnitEnv(&engine, &strings, &creekGrammar, &c23Grammar, rootBlock);
	return compileMultipleUnits(outcome, filePaths, options, preOptions, headerCache, state, multiEnv);
}


// --- pipeline helpers --------------------------------------------------------

private bool needsExternalHostLinker(ref const CompileOptions options) @safe {
	if (options.action != ActionKind.compileExecutable && options.action != ActionKind.compileShared)
		return false;
	return options.linkObjects.length > 0 || options.linkerFlags.length > 0;
}

private creek.emit_state.EmitMode emitModeForOptions(ref const CompileOptions options) @safe {
	if (options.action == ActionKind.compileObject || options.action == ActionKind.compileShared || needsExternalHostLinker(options))
		return creek.emit_state.EmitMode.objectFile;
	if (options.action == ActionKind.emitDoirModule) return creek.emit_state.EmitMode.headerModule;
	return creek.emit_state.EmitMode.executable;
}

private bool configureEmitStateForDriver(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder typesBlock, ref doir.query.QueryEngine engine, ref const CompileOptions options) @trusted {
	state.typesBlock = typesBlock;
	state.positions = &engine.positions;
	state.queryEngine = &engine;
	state.debugInfo = options.debugInfo;
	state.includeDirs = options.includeDirs;
	state.includeUnittests = options.action == ActionKind.runTests;
	state.freestanding = options.freestanding || isFreestandingTarget(options);
	state.warnings = options.warnings;
	configureEmitComptime(state, options);
	foreach (dir; options.libraryDirs) {
		const copy = fp.string.clone(dir);
		if (copy.isNull || !fp.dynarray.pushBack(state.libraryDirs, cast(fp.string.String) copy.get)) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (lib; options.libraries)
		if (!appendExtraLibrarySpec(state, lib)) return false;
	if (options.pthread && !appendExtraLibrarySpec(state, "pthread"))
		return false;
	return true;
}

private bool appendExtraLibrarySpec(ref creek.emit_state.EmitState state, const(char)[] lib) {
	foreach (ref existing; fp.dynarray.slice(state.extraLibraries))
		if (fp.string.slice(existing) == lib) return true;
	const copy = fp.string.clone(lib);
	if (copy.isNull || !fp.dynarray.pushBack(state.extraLibraries, cast(fp.string.String) copy.get)) {
		if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
		return false;
	}
	return true;
}

private void copyHeaderStats(ref CompileResult outcome, ref const creek.headers.HeaderModuleCache headerCache) @safe {
	outcome.promotedHeaders = headerCache.cacheMisses;
	outcome.cacheHits = headerCache.cacheHits;
	outcome.diskCacheHits = headerCache.diskCacheHits;
	outcome.textualFallbacks = headerCache.textualFallbacks;
}

private struct ParsedUnit {
	ecrs.registry.EntityId unitEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId cstRoot = ecrs.registry.invalidEntity;
	size_t sourceLength = 0;
	Dialect dialect = Dialect.strictC23;
	bool ndebugDefined = false;
}

private struct MultiUnitEnv {
	doir.query.QueryEngine* engine = null;
	doir.core.strings.Strings* strings = null;
	const(creek.syntax.grammar.CreekGrammar)* creekGrammar = null;
	const(creek.syntax.grammar.CreekGrammar)* c23Grammar = null;
	doir.core.builders.BlockBuilder rootBlock;
}

private CompileResult compileMultipleUnits(ref CompileResult outcome, const(char[])[] filePaths, ref const CompileOptions options, ref creek.preprocess.PreprocessOptions preOptions, ref creek.headers.HeaderModuleCache headerCache, ref creek.emit_state.EmitState state, ref MultiUnitEnv unitEnv) @trusted {
	auto engine = unitEnv.engine;
	auto strings = unitEnv.strings;
	const creekGrammar = unitEnv.creekGrammar;
	const c23Grammar = unitEnv.c23Grammar;
	auto rootBlock = unitEnv.rootBlock;
	fp.dynarray.DynamicArray!ParsedUnit units;
	scope(exit) fp.dynarray.free(units);
	fp.string.String combinedPre;
	scope(exit) fp.string.free(combinedPre);
	size_t totalLength = 0;

	foreach (filePath; filePaths) {
		const read = fp.io.readFile(filePath);
		if (read.isNull) {
			fp.string.String message;
			scope(exit) fp.string.free(message);
			cast(void) fp.string.append(message, "cannot read input file `", filePath, "`");
			return failDriver(outcome, fp.string.slice(message));
		}
		auto text = cast(fp.string.String) read.get;
		scope(exit) fp.string.free(text);
		totalLength += fp.string.size(text);
		immutable unitDialect = options.explicitDialect ? options.dialect : dialectForPath(filePath);
		creek.preprocess.PreprocessOptions unitPreOpts = preOptions;
		unitPreOpts.dialect = unitDialect;
		const unitGrammar = unitDialect == Dialect.creek ? creekGrammar : c23Grammar;
		if (headerCache.store !is null && unitDialect == Dialect.creek)
			cast(void) creek.headers.registerActiveCreekRoot(headerCache, filePath);
		auto preprocessed = creek.preprocess.preprocessSource(*engine.store, filePath, fp.string.slice(text), unitPreOpts);
		scope(exit) creek.preprocess.free(preprocessed);
		if (!preprocessed.ok)
			return failDriver(outcome, fp.string.slice(preprocessed.errorMessage));
		state.programBytes += fp.string.size(preprocessed.output);
		if (fp.string.size(preprocessed.warningText) > 0) {
			if (!fp.string.concatenate(state.warningText, fp.string.slice(preprocessed.warningText)))
				return failDriver(outcome, "out of memory buffering preprocessor warnings");
			if (options.action == ActionKind.preprocessOnly && !fp.string.concatenate(outcome.warningText, fp.string.slice(preprocessed.warningText)))
				return failDriver(outcome, "out of memory buffering preprocessor warnings");
		}
		if (options.action == ActionKind.preprocessOnly) {
			if (!fp.string.concatenate(combinedPre, fp.string.slice(preprocessed.output)))
				return failDriver(outcome, "out of memory buffering preprocessed output");
			continue;
		}
		const parsed = creek.syntax.grammar.parseInto(*unitGrammar, *engine.store, fp.string.slice(preprocessed.output));
		if (!parsed.ok)
			return failSyntax(outcome, *engine.store, preprocessed.unitEntity, filePath, fp.string.slice(preprocessed.output), parsed);
		if (!fp.dynarray.pushBack(units, ParsedUnit(preprocessed.unitEntity, parsed.root, fp.string.size(text), unitDialect, creek.preprocess_macro.isDefined(preprocessed.macros, "NDEBUG"))))
			return failDriver(outcome, "out of memory recording parsed translation unit");
	}
	copyHeaderStats(outcome, headerCache);
	if (options.action == ActionKind.preprocessOnly)
		return finishTextAction(outcome, fp.string.slice(combinedPre));
	if (options.action == ActionKind.checkSyntax) {
		outcome.ok = true;
		return outcome;
	}
	return lowerMultipleUnits(outcome, filePaths, fp.dynarray.slice(units), totalLength, state, *engine, *strings, *creekGrammar, *c23Grammar, rootBlock, options);
}

private CompileResult lowerMultipleUnits(ref CompileResult outcome, const(char[])[] filePaths, const(ParsedUnit)[] units, size_t totalLength, ref creek.emit_state.EmitState state, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ref const creek.syntax.grammar.CreekGrammar creekGrammar, ref const creek.syntax.grammar.CreekGrammar c23Grammar, doir.core.builders.BlockBuilder rootBlock, ref const CompileOptions options) @trusted {
	foreach (ref unit; units) {
		state.grammar = unit.dialect == Dialect.creek ? &creekGrammar : &c23Grammar;
		if (!creek.emit_stmt.collectUnitDefinedSymbols(state, unit.cstRoot))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
	}

	foreach (index, ref unit; units) {
		state.grammar = unit.dialect == Dialect.creek ? &creekGrammar : &c23Grammar;
		state.currentSourcePath = filePaths[index];
		state.currentUnitEntity = unit.unitEntity;
		state.ndebugDefined = unit.ndebugDefined;
		if (!creek.emit_state.resetUnitScope(state, index))
			return failDriver(outcome, "out of memory resetting translation unit scope");
		if (!creek.headers.importPromotedHeadersForUnit(state, unit.unitEntity))
			return failDriver(outcome, "failed importing promoted header modules");
		if (!creek.emit_stmt.emitTranslationUnit(state, unit.cstRoot))
			return failDriver(outcome, fp.string.size(state.errorMessage) > 0 ? fp.string.slice(state.errorMessage) : "lowering failed");
	}
	immutable isFreestandingMode = options.freestanding || isFreestandingTarget(options);
	immutable emitEntry = !needsExternalHostLinker(options)
		&& ((options.action == ActionKind.compileExecutable && (!isFreestandingMode || state.sawMain))
			|| (options.action == ActionKind.emitDoir && state.sawMain));
	if (emitEntry) {
		if (!creek.emit_stmt.emitProgramEntry(state))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
	}
	if (!creek.emit_overload.materializePendingOverloadExterns(state))
		return failDriver(outcome, fp.string.slice(state.errorMessage));
	if (!creek.emit_interop.materializeDefaultPanicHandlerIfNeeded(state))
		return failDriver(outcome, fp.string.slice(state.errorMessage));
	if (!creek.emit_state.spliceTypesIntoRoot(*engine.store, rootBlock.block, state.typesBlock.block))
		return failDriver(outcome, "out of memory ordering DOIR type declarations");
	if (!creek.emit_state.assignTreePositions(*engine.store, engine.positions, rootBlock.block, totalLength))
		return failDriver(outcome, "out of memory assigning DOIR lexical positions");

	if (fp.string.size(state.warningText) > 0)
		cast(void) fp.string.concatenate(outcome.warningText, fp.string.slice(state.warningText));
	if (options.warnings.wError && fp.string.size(outcome.warningText) > 0)
		return failDriver(outcome, "warnings treated as errors (-Werror)");
	if (options.action == ActionKind.emitDoir) {
		if (!creek.emit_interop.printDoirTree(*engine.store, strings, rootBlock.block, outcome.outputText))
			return failDriver(outcome, "out of memory formatting DOIR output");
		outcome.ok = true;
		return outcome;
	}
	auto sharedBuild = creek.comptime_eval.sharedBaseBuild(state);
	if (options.action == ActionKind.runTests)
		return executeDoirUnittests(outcome, engine, strings, rootBlock.block, fp.dynarray.slice(state.unittests), filePaths[0], "", options, comptimeSettings(state), sharedBuild);
	return runDoirCodegen(outcome, engine, strings, rootBlock.block, filePaths[0], "", options, comptimeSettings(state), sharedBuild, emitEntry);
}

private bool prepareRootPrelude(ref creek.emit_state.EmitState state, ref doir.query.QueryEngine engine, ref const CompileOptions options, ref CompileResult outcome) {
	if (options.action == ActionKind.preprocessOnly || options.action == ActionKind.checkSyntax || options.depsOnly)
		return true;
	if (!creek.emit_state.mountCreekLibrary(state, engine.positions)) {
		cast(void) failDriver(outcome, fp.string.slice(state.errorMessage));
		return false;
	}
	if (state.mode == creek.emit_state.EmitMode.executable && !options.freestanding && !isFreestandingTarget(options)) {
		if (!creek.emit_state.ensureLibcLibrary(state) || !creek.emit_state.ensureExtraLibraries(state)) {
			cast(void) failDriver(outcome, fp.string.slice(state.errorMessage));
			return false;
		}
	}
	return true;
}

private creek.preprocess.PreprocessOptions buildPreprocessOptions(ref const CompileOptions options, ref creek.headers.HeaderModuleCache cache, ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref const creek.syntax.grammar.CreekGrammar grammar, const(creek.syntax.grammar.CreekGrammar)* c23Grammar, ref creek.types.TypeTable types, doir.core.builders.BlockBuilder rootBlock, doir.core.builders.BlockBuilder typesBlock) {
	creek.preprocess.PreprocessOptions preOptions;
	preOptions.includeDirs = options.includeDirs;
	preOptions.systemIncludeDirs = options.systemIncludeDirs;
	preOptions.forceIncludes = options.forceIncludes;
	preOptions.defines = options.defines;
	preOptions.undefines = options.undefines;
	preOptions.dialect = options.dialect;
	preOptions.targetModel = targetDataModelForOptions(options);
	preOptions.freestanding = options.freestanding;
	preOptions.pthread = options.pthread;
	if (options.action == ActionKind.emitDoirModule)
		preOptions.tracking = creek.preprocess_macro.QueryTracking.recordExternal;
	immutable needsDoir = options.action != ActionKind.preprocessOnly && options.action != ActionKind.checkSyntax && !options.depsOnly;
	if (needsDoir && options.headerModules == HeaderModulePolicy.enabled) {
		creek.headers.initializeCache(cache, store, strings, grammar, types, rootBlock);
		cache.c23Grammar = c23Grammar;
		cache.typesBlock = typesBlock;
		cache.targetMode = emitModeForOptions(options);
		if (options.doirModuleRoot.length > 0)
			cast(void) creek.headers.setDiskCacheRoot(cache, options.doirModuleRoot);
		preOptions.promoteHook = creek.headers.makePromoteHook(cache);
	}
	return preOptions;
}

private CompileResult lowerAndBuild(ref CompileResult outcome, ref creek.emit_state.EmitState state, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, doir.core.builders.BlockBuilder rootBlock, const(char)[] sourcePath, const(char)[] source, ref creek.preprocess.PreprocessResult preprocessed, ecrs.registry.EntityId cstRoot, ref const CompileOptions options) @trusted {
	state.currentUnitEntity = preprocessed.unitEntity;
	state.ndebugDefined = creek.preprocess_macro.isDefined(preprocessed.macros, "NDEBUG");
	if (!creek.emit_stmt.collectUnitDefinedSymbols(state, cstRoot))
		return failDriver(outcome, fp.string.slice(state.errorMessage));
	if (!creek.headers.importPromotedHeadersForUnit(state, preprocessed.unitEntity))
		return failDriver(outcome, "failed importing promoted header modules");
	if (!creek.emit_stmt.emitTranslationUnit(state, cstRoot))
		return failDriver(outcome, fp.string.size(state.errorMessage) > 0 ? fp.string.slice(state.errorMessage) : "lowering failed");
	if (!creek.emit_overload.materializePendingOverloadExterns(state))
		return failDriver(outcome, fp.string.slice(state.errorMessage));
	if (!creek.emit_interop.materializeDefaultPanicHandlerIfNeeded(state))
		return failDriver(outcome, fp.string.slice(state.errorMessage));
	immutable isFreestandingMode = options.freestanding || isFreestandingTarget(options);
	bool emittedEntry = false;
	if (options.action == ActionKind.emitDoirModule) {
		if (!creek.emit_interop.exportStandaloneModuleDecls(state))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
		cast(void) creek.headers.promoteStandaloneModuleMacros(state, preprocessed.macros, rootBlock, sourcePath);
	} else if (!needsExternalHostLinker(options) && options.action == ActionKind.compileExecutable && (!isFreestandingMode || state.sawMain)) {
		if (!creek.emit_stmt.emitProgramEntry(state))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
		emittedEntry = true;
	} else if (!needsExternalHostLinker(options) && options.action == ActionKind.emitDoir && state.sawMain) {
		if (!creek.emit_stmt.emitProgramEntry(state))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
		emittedEntry = true;
	}
	if (!creek.emit_state.spliceTypesIntoRoot(*engine.store, rootBlock.block, state.typesBlock.block))
		return failDriver(outcome, "out of memory ordering DOIR type declarations");
	if (!creek.emit_state.assignTreePositions(*engine.store, engine.positions, rootBlock.block, source.length))
		return failDriver(outcome, "out of memory assigning DOIR lexical positions");

	if (fp.string.size(state.warningText) > 0)
		cast(void) fp.string.concatenate(outcome.warningText, fp.string.slice(state.warningText));
	if (options.warnings.wError && fp.string.size(outcome.warningText) > 0)
		return failDriver(outcome, "warnings treated as errors (-Werror)");
	if (options.action == ActionKind.emitDoir || options.action == ActionKind.emitDoirModule) {
		if (!creek.emit_interop.printDoirTree(*engine.store, strings, rootBlock.block, outcome.outputText))
			return failDriver(outcome, "out of memory formatting DOIR output");
		outcome.ok = true;
		return outcome;
	}
	auto sharedBuild = creek.comptime_eval.sharedBaseBuild(state);
	if (options.action == ActionKind.runTests)
		return executeDoirUnittests(outcome, engine, strings, rootBlock.block, fp.dynarray.slice(state.unittests), sourcePath, source, options, comptimeSettings(state), sharedBuild);
	return runDoirCodegen(outcome, engine, strings, rootBlock.block, sourcePath, source, options, comptimeSettings(state), sharedBuild, emittedEntry);
}

// The comptime settings every DOIR build of one compile takes: host, time limit, and the program size an unset limit is guessed from.
private struct ComptimeSettings {
	doir.core.comptime.ComptimeHost host; /// Which comptime engine runs evaluations.
	double timeout; /// Seconds one evaluation may run, or `0` to guess them from `programBytes`.
	size_t programBytes; /// Bytes of preprocessed source and embedded stdlib lowered in this compile.
}

// Collects the comptime settings `state` was configured with.
private ComptimeSettings comptimeSettings(ref const creek.emit_state.EmitState state) {
	return ComptimeSettings(state.comptimeHost, state.comptimeTimeout, state.programBytes);
}

// Copies `settings` onto `build`'s comptime host; call it after the build is opened, which resets the program size.
private void applyComptimeSettings(ref doir.build.Build build, ComptimeSettings settings) {
	build.comptime.host = settings.host;
	build.comptime.timeout = settings.timeout;
	build.comptime.programBytes = settings.programBytes;
}

private CompileResult runDoirCodegen(ref CompileResult outcome, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId rootEntity, const(char)[] sourcePath, const(char)[] source, ref const CompileOptions options, ComptimeSettings comptime, doir.build.Build* sharedBuild, bool hasProgramEntry) @trusted {
	immutable subjectFile = attachSubjectFile(engine, strings, rootEntity, sourcePath, source);
	if (subjectFile == ecrs.registry.invalidEntity)
		return failDriver(outcome, "out of memory registering DOIR subject file");

	fp.string.String discoveredPrelude;
	scope(exit) fp.string.free(discoveredPrelude);
	const(char)[] preludeDir = options.doirPreludeDir;
	if (preludeDir.length == 0 || !hasPreludeFiles(preludeDir)) {
		discoveredPrelude = discoverDoirPrelude(null, preludeDir);
		preludeDir = fp.string.slice(discoveredPrelude);
	}
	if (preludeDir.length == 0)
		return failDriver(outcome, "cannot locate DOIR prelude (`builtin.doir`); pass `--doir-prelude <dir>` or set `$DOIR_PRELUDE`");

	fp.string.String defaultOut;
	scope(exit) fp.string.free(defaultOut);
	const(char)[] outPath = options.outputPath;
	if (outPath.length == 0) {
		defaultOut = defaultOutputPath(sourcePath, options.action);
		outPath = fp.string.slice(defaultOut);
	}
	immutable isFs = options.freestanding || isFreestandingTarget(options);
	if (needsExternalHostLinker(options)) {
		fp.string.String tmpObjPath;
		scope(exit) fp.string.free(tmpObjPath);
		if (!fp.string.append(tmpObjPath, outPath, ".creek_tmp.o"))
			return failDriver(outcome, "out of memory creating temporary object path");
		const tmpSlice = fp.string.slice(tmpObjPath);
		auto objOut = executeDoirBuild(outcome, engine, strings, subjectFile, preludeDir, options.doirModuleRoot, tmpSlice, ActionKind.compileObject, comptime, isFs, options.debugInfo, resolvedTargetName(options), sharedBuild, false);
		if (!objOut.ok) return objOut;
		scope(exit) cast(void) fp.io.removeFile(tmpSlice);
		return linkWithHostCompiler(outcome, tmpSlice, outPath, options);
	}
	return executeDoirBuild(outcome, engine, strings, subjectFile, preludeDir, options.doirModuleRoot, outPath, options.action, comptime, isFs, options.debugInfo, resolvedTargetName(options), sharedBuild, hasProgramEntry);
}

private creek.types.TargetDataModel targetDataModelForOptions(ref const CompileOptions options) @safe {
	if (options.targetName == "x86_32_linux" || options.targetName == "targets.x86_32_linux")
		return creek.types.TargetDataModel.ilp32;
	if (options.targetName == "mizu" || options.targetName == "targets.mizu")
		return creek.types.TargetDataModel.lp64DoubleLdouble;
	return creek.types.TargetDataModel.lp64;
}

private bool isFreestandingTarget(ref const CompileOptions options) @safe {
	return options.targetName == "mizu" || options.targetName == "targets.mizu"
		|| options.targetName == "x86_freestanding" || options.targetName == "targets.x86_freestanding";
}

private const(char)[] resolvedTargetName(ref const CompileOptions options) @safe {
	if (options.targetName.length > 0) {
		if (fp.string.startsWith(options.targetName, "targets.")) return options.targetName;
		if (options.targetName == "x86_linux") return "targets.x86_linux";
		if (options.targetName == "x86_linux_dwarf") return "targets.x86_linux_dwarf";
		if (options.targetName == "x86_32_linux") return "targets.x86_32_linux";
		if (options.targetName == "x86_freestanding") return "targets.x86_freestanding";
		if (options.targetName == "c11") return "targets.c11";
		if (options.targetName == "mizu") return "targets.mizu";
	}
	if (options.freestanding) return "targets.x86_freestanding";
	return options.debugInfo ? "targets.x86_linux_dwarf" : "targets.x86_linux";
}

private void configureEmitComptime(ref creek.emit_state.EmitState state, ref const CompileOptions options) {
	state.comptimeHost = options.comptimeHost;
	state.comptimeTimeout = options.comptimeTimeout;
	if (options.doirPreludeDir.length > 0) {
		cast(void) fp.string.concatenate(state.preludeDir, options.doirPreludeDir);
	} else {
		auto discovered = discoverDoirPrelude(null, null);
		scope(exit) fp.string.free(discovered);
		if (fp.string.size(discovered) > 0)
			cast(void) fp.string.concatenate(state.preludeDir, fp.string.slice(discovered));
	}
	if (options.doirModuleRoot.length > 0)
		cast(void) fp.string.concatenate(state.moduleRoot, options.doirModuleRoot);
	cast(void) fp.string.concatenate(state.targetName, resolvedTargetName(options));
}

private CompileResult executeDoirBuild(ref CompileResult outcome, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId subjectFile, const(char)[] preludeDir, const(char)[] moduleRoot, const(char)[] outputPath, ActionKind action, ComptimeSettings comptime, bool freestanding, bool debugInfo, const(char)[] explicitTarget, doir.build.Build* sharedBuild, bool hasProgramEntry) @trusted {
	doir.build.Build localBuild;
	scope(exit) if (sharedBuild is null) doir.build.free(localBuild);
	auto build = sharedBuild !is null ? sharedBuild : &localBuild;
	build.comptime.host = comptime.host;

	auto normalizedPrelude = ensureTrailingSlash(preludeDir);
	scope(exit) fp.string.free(normalizedPrelude);
	const outputDirectory = splitOutputDirectory(outputPath);
	const outputLeaf = splitOutputLeaf(outputPath);

	const outCopy = fp.string.clone(outputLeaf);
	if (fp.string.size(normalizedPrelude) == 0 || outCopy.isNull) {
		if (!outCopy.isNull) { auto owned = cast(fp.string.String) outCopy.get; fp.string.free(owned); }
		return failDriver(outcome, "out of memory configuring DOIR build");
	}
	fp.string.free(build.emission.outputPathOverride);
	build.emission.outputPathOverride = cast(fp.string.String) outCopy.get;
	build.emitAsLibrary = action == ActionKind.compileObject || action == ActionKind.compileShared || (freestanding && !hasProgramEntry);
	build.emission.outputKind = action == ActionKind.compileObject
		? doir.core.emission.OutputKind.objectFile
		: (action == ActionKind.compileShared
			? doir.core.emission.OutputKind.sharedLibrary
			: doir.core.emission.OutputKind.pieExecutable);

	if (sharedBuild !is null) {
		if (!doir.build.bindSharedBaseSubject(*build, subjectFile, doir.build.Role.program))
			return failDriver(outcome, "out of memory binding DOIR subject to shared base");
	} else {
		const targetCopy = fp.string.clone(explicitTarget.length > 0 ? explicitTarget : (debugInfo ? "targets.x86_linux_dwarf" : "targets.x86_linux"));
		if (targetCopy.isNull) return failDriver(outcome, "out of memory configuring DOIR target");
		build.explicitTargetName = cast(fp.string.String) targetCopy.get;
		const prelude = doir.build.Prelude(fp.string.slice(normalizedPrelude), moduleRoot, null, null);
		if (!doir.build.openCommitted(*build, engine, strings, prelude, subjectFile, doir.build.Role.program))
			return failDriver(outcome, "out of memory opening DOIR build");
	}
	applyComptimeSettings(*build, comptime);
	build.semantics.evaluation.requireEntryTerminator = action == ActionKind.compileExecutable && hasProgramEntry;

	immutable status = doir.build.evaluate(*build);
	if (status != doir.build.Outcome.built)
		return failDoirDiagnostics(outcome, *build, status);

	immutable written = doir.build.writeArtifacts(*build, outputDirectory);
	if (written.failed != fp.pointer.notFound || written.files == 0)
		return failDriver(outcome, "failed writing compiled artifact");
	immutable isNonExecFormat = explicitTarget == "targets.c11" || explicitTarget == "targets.mizu";
	if (!isNonExecFormat && (action == ActionKind.compileExecutable || action == ActionKind.compileShared))
		cast(void) fp.io.setFilePermissions(outputPath, 0x1ED);
	outcome.ok = true;
	return outcome;
}

private CompileResult linkWithHostCompiler(ref CompileResult outcome, const(char)[] objectPath, const(char)[] outputPath, ref const CompileOptions options) @trusted {
	fp.dynarray.DynamicArray!(fp.string.String) ownedArgs;
	scope(exit) {
		foreach (ref item; fp.dynarray.slice(ownedArgs)) fp.string.free(item);
		fp.dynarray.free(ownedArgs);
	}
	fp.dynarray.DynamicArray!(const(char)[]) argv;
	scope(exit) fp.dynarray.free(argv);
	if (!fp.dynarray.pushBack(argv, cast(const(char)[]) "cc"))
		return failDriver(outcome, "out of memory building linker command");
	if (options.action == ActionKind.compileShared && !fp.dynarray.pushBack(argv, cast(const(char)[]) "-shared"))
		return failDriver(outcome, "out of memory building linker command");
	if (options.pthread && !fp.dynarray.pushBack(argv, cast(const(char)[]) "-pthread"))
		return failDriver(outcome, "out of memory building linker command");
	if (options.freestanding && !fp.dynarray.pushBack(argv, cast(const(char)[]) "-nostdlib"))
		return failDriver(outcome, "out of memory building linker command");
	if (objectPath.length > 0 && !fp.dynarray.pushBack(argv, objectPath))
		return failDriver(outcome, "out of memory building linker command");
	foreach (objectFile; options.linkObjects)
		if (!fp.dynarray.pushBack(argv, objectFile)) return failDriver(outcome, "out of memory building linker command");
	foreach (dir; options.libraryDirs) {
		if (!pushPrefixedLinkerArg(ownedArgs, argv, "-L", dir))
			return failDriver(outcome, "out of memory building linker command");
	}
	foreach (flag; options.linkerFlags)
		if (!fp.dynarray.pushBack(argv, flag)) return failDriver(outcome, "out of memory building linker command");
	foreach (lib; options.libraries) {
		if (!pushPrefixedLinkerArg(ownedArgs, argv, "-l", lib))
			return failDriver(outcome, "out of memory building linker command");
	}
	if (!fp.dynarray.pushBack(argv, cast(const(char)[]) "-o") || !fp.dynarray.pushBack(argv, outputPath))
		return failDriver(outcome, "out of memory building linker command");

	static immutable string[3] linkers = ["cc", "gcc", "clang"];
	int exitCode = 127;
	foreach (linker; linkers) {
		argv[0] = linker;
		exitCode = fp.os.runProcess(fp.dynarray.slice(argv));
		if (exitCode != 127) break;
	}
	if (exitCode != 0)
		return failDriver(outcome, "host linker failed linking external objects/libraries");
	outcome.ok = true;
	return outcome;
}

private bool pushPrefixedLinkerArg(ref fp.dynarray.DynamicArray!(fp.string.String) ownedArgs, ref fp.dynarray.DynamicArray!(const(char)[]) argv, const(char)[] prefix, const(char)[] value) {
	const joined = fp.string.joined(prefix, value);
	if (joined.isNull) return false;
	auto owned = cast(fp.string.String) joined.get;
	if (!fp.dynarray.pushBack(ownedArgs, owned)) {
		fp.string.free(owned);
		return false;
	}
	return fp.dynarray.pushBack(argv, fp.string.slice(ownedArgs[fp.dynarray.size(ownedArgs) - 1]));
}

private bool emitMakeDependencies(ref CompileResult outcome, const(char)[] sourcePath, const(creek.preprocess.IncludedDep)[] deps, ref const CompileOptions options) {
	fp.string.String targetOwned;
	scope(exit) fp.string.free(targetOwned);
	const(char)[] target = options.depTarget;
	if (target.length == 0) {
		if (options.outputPath.length > 0 && !options.depsOnly) {
			target = options.outputPath;
		} else {
			targetOwned = defaultOutputPath(sourcePath, ActionKind.compileObject);
			target = fp.string.slice(targetOwned);
		}
	}
	fp.string.String rule;
	scope(exit) fp.string.free(rule);
	if (!fp.string.append(rule, target, ": ", sourcePath))
		return failDriver(outcome, "out of memory formatting Make dependency rule").ok;
	foreach (ref dep; deps) {
		if (!fp.string.append(rule, " \\\n  ", fp.string.slice(dep.path)))
			return failDriver(outcome, "out of memory formatting Make dependency rule").ok;
	}
	if (!fp.string.concatenate(rule, "\n"))
		return failDriver(outcome, "out of memory formatting Make dependency rule").ok;
	if (options.depPhony) {
		foreach (ref dep; deps) {
			if (!fp.string.append(rule, "\n", fp.string.slice(dep.path), ":\n"))
				return failDriver(outcome, "out of memory formatting phony Make targets").ok;
		}
	}
	if (options.depFilePath.length > 0) {
		if (!fp.io.writeFile(options.depFilePath, fp.string.slice(rule))) {
			cast(void) failDriver(outcome, "cannot write Make dependency file (`-MF`)");
			return false;
		}
		return true;
	}
	if (options.depsOnly) {
		outcome.outputText = rule;
		rule = fp.string.String.init;
		return true;
	}
	fp.string.String defaultDepPath;
	scope(exit) fp.string.free(defaultDepPath);
	const stemBase = options.outputPath.length > 0 ? options.outputPath : sourcePath;
	size_t dot = stemBase.length;
	while (dot > 0 && stemBase[dot - 1] != '.' && stemBase[dot - 1] != '/') --dot;
	const stem = (dot > 0 && stemBase[dot - 1] == '.') ? stemBase[0 .. dot - 1] : stemBase;
	if (!fp.string.append(defaultDepPath, stem, ".d") || !fp.io.writeFile(fp.string.slice(defaultDepPath), fp.string.slice(rule))) {
		cast(void) failDriver(outcome, "cannot write default `.d` dependency file (`-MD`)");
		return false;
	}
	return true;
}

private CompileResult executeDoirUnittests(ref CompileResult outcome, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId rootEntity, const(creek.emit_state.UnittestRecord)[] tests, const(char)[] sourcePath, const(char)[] source, ref const CompileOptions options, ComptimeSettings comptime, doir.build.Build* sharedBuild) @trusted {
	immutable subjectFile = attachSubjectFile(engine, strings, rootEntity, sourcePath, source);
	if (subjectFile == ecrs.registry.invalidEntity)
		return failDriver(outcome, "out of memory registering DOIR test subject file");

	fp.string.String discoveredPrelude;
	scope(exit) fp.string.free(discoveredPrelude);
	const(char)[] preludeDir = options.doirPreludeDir;
	if (preludeDir.length == 0 || !hasPreludeFiles(preludeDir)) {
		discoveredPrelude = discoverDoirPrelude(null, preludeDir);
		preludeDir = fp.string.slice(discoveredPrelude);
	}
	if (preludeDir.length == 0)
		return failDriver(outcome, "cannot locate DOIR prelude (`builtin.doir`); pass `--doir-prelude <dir>` or set `$DOIR_PRELUDE`");

	doir.build.Build localBuild;
	scope(exit) if (sharedBuild is null) doir.build.free(localBuild);
	auto build = sharedBuild !is null ? sharedBuild : &localBuild;
	build.comptime.host = comptime.host;

	auto normalizedPrelude = ensureTrailingSlash(preludeDir);
	scope(exit) fp.string.free(normalizedPrelude);
	if (sharedBuild !is null) {
		if (!doir.build.bindSharedBaseSubject(*build, subjectFile, doir.build.Role.program))
			return failDriver(outcome, "out of memory binding DOIR test subject");
	} else {
		const prelude = doir.build.Prelude(fp.string.slice(normalizedPrelude), options.doirModuleRoot, null, null);
		if (!doir.build.openCommitted(*build, engine, strings, prelude, subjectFile, doir.build.Role.program))
			return failDriver(outcome, "out of memory opening DOIR test build");
	}
	applyComptimeSettings(*build, comptime);
	build.semantics.evaluation.requireEntryTerminator = false;

	immutable status = doir.build.evaluateForJit(*build);
	if (status != doir.build.Outcome.built)
		return failDoirDiagnostics(outcome, *build, status);

	return runJitUnittestCases(outcome, *build, tests, fp.string.slice(normalizedPrelude), comptime.host);
}

private CompileResult runJitUnittestCases(ref CompileResult outcome, ref doir.build.Build build, const(creek.emit_state.UnittestRecord)[] tests, const(char)[] normalizedPrelude, doir.core.comptime.ComptimeHost comptimeHost) @trusted {
	auto jit = doir.core.jit.create(build.semantics.evaluation);
	scope(exit) doir.core.jit.free(jit);
	doir.core.jit_native.NativeJitContext nativeContext;
	ecrs.registry.EntityId targetRoot = build.comptime.defaultNativeTarget;
	immutable wantMizu = comptimeHost == doir.core.comptime.ComptimeHost.mizu;
	if (!wantMizu && doir.core.jit_native.supported) {
		const diskCache = doir.module_cache.backendDiskCache(&build.moduleCache);
		if (targetRoot != ecrs.registry.invalidEntity
			|| doir.core.jit_native.ensureDefaultComptimeTarget(build.semantics.evaluation, normalizedPrelude, &diskCache, targetRoot)) {
			nativeContext = doir.core.jit_native.NativeJitContext(&build.semantics.evaluation, targetRoot);
			cast(void) doir.core.jit.setNativeEngine(jit, doir.core.jit_native.nativeEngine(), &nativeContext);
		}
	}

	fp.string.String report;
	scope(exit) fp.string.free(report);
	size_t passed = 0;
	size_t failed = 0;
	ulong failCount = 0;
	foreach (ref item; tests) {
		const displayName = fp.string.slice(item.displayName);
		if (item.isComptime) {
			++passed;
			cast(void) fp.string.append(report, "PASS [comptime] ", displayName, "\n");
			continue;
		}
		failCount = 0;
		immutable called = doir.core.jit.call(jit, fp.string.slice(item.runnerDoirName), null, failCount);
		if (!called || failCount != 0) {
			++failed;
			cast(void) fp.string.append(report, "FAIL ", displayName, "\n");
		} else {
			++passed;
			cast(void) fp.string.append(report, "PASS ", displayName, "\n");
		}
	}
	cast(void) fp.string.concatenate(report, "creek test: ");
	cast(void) fp.string.numbers.appendUnsigned(report, passed);
	cast(void) fp.string.concatenate(report, " passed, ");
	cast(void) fp.string.numbers.appendUnsigned(report, failed);
	cast(void) fp.string.concatenate(report, " failed\n");

	outcome.outputText = report;
	report = fp.string.String.init;
	outcome.ok = failed == 0;
	return outcome;
}

private ecrs.registry.EntityId attachSubjectFile(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId rootEntity, const(char)[] sourcePath, const(char)[] source) @trusted {
	immutable file = doir.source.addFile(engine, strings, sourcePath);
	if (file == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	const createdRope = fp.rope.create(source);
	if (createdRope.isNull) return ecrs.registry.invalidEntity;
	auto rope = cast(fp.rope.Rope) createdRope.get;
	const pathId = ecrs.context.getComponent!(doir.components.source.SourceFile)(*engine.store, file).path;
	const pathSlice = doir.core.strings.text(strings, pathId);
	if (!ecrs.context.setComponent!(doir.components.source.SourceText)(*engine.store, file, doir.components.source.SourceText(pathSlice, rope))) {
		fp.rope.free(rope);
		return ecrs.registry.invalidEntity;
	}
	if (!ecrs.context.setComponent!(doir.components.source.FileRoot)(*engine.store, file, doir.components.source.FileRoot([rootEntity]))
		|| !ecrs.context.setComponent!(doir.components.source.InFile)(*engine.store, rootEntity, doir.components.source.InFile([file])))
		return ecrs.registry.invalidEntity;
	return file;
}


// --- path, environment, and diagnostic helpers -------------------------------

private CompileResult failDriver(ref CompileResult outcome, const(char)[] message) {
	outcome.ok = false;
	fp.string.free(outcome.errorText);
	const copy = fp.string.clone(message);
	if (!copy.isNull) outcome.errorText = cast(fp.string.String) copy.get;
	return outcome;
}

private CompileResult finishTextAction(ref CompileResult outcome, const(char)[] text) {
	const copy = fp.string.clone(text);
	if (copy.isNull && text.length > 0)
		return failDriver(outcome, "out of memory copying output text");
	if (!copy.isNull) outcome.outputText = cast(fp.string.String) copy.get;
	outcome.ok = true;
	return outcome;
}

private CompileResult failSyntax(ref CompileResult outcome, ref const ecrs.context.Context store, ecrs.registry.EntityId unitEntity, const(char)[] sourcePath, const(char)[] preprocessedText, ref const parse.vm.ParseIntoResult parsed) @trusted {
	size_t errorStart = 0;
	size_t errorEnd = 0;
	const(char)[] code = null;
	const(char)[] detail = "unexpected token";
	const(char)[] fixTitle = null;
	if (parsed.root != ecrs.registry.invalidEntity) {
		if (const diagList = ecrs.context.findComponent!(parse.cst.DocumentDiagnostics)(store, parsed.root)) {
			const ids = fp.dynarray.slice(diagList.related);
			if (ids.length > 0) {
				if (const info = ecrs.context.findComponent!(parse.cst.DiagnosticInfo)(store, ids[0])) {
					errorStart = info.startByte;
					errorEnd = info.endByte;
					if (fp.string.size(info.code) > 0) code = fp.string.slice(info.code);
					if (fp.string.size(info.message) > 0) detail = fp.string.slice(info.message);
					const fixes = fp.dynarray.slice(info.fixes);
					if (fixes.length > 0 && fp.string.size(fixes[0].title) > 0)
						fixTitle = fp.string.slice(fixes[0].title);
				}
			}
		}
	}
	fp.string.String headline;
	scope(exit) fp.string.free(headline);
	if (code.length > 0)
		cast(void) fp.string.append(headline, "syntax error [", code, "]: ", detail);
	else
		cast(void) fp.string.append(headline, "syntax error: ", detail);
	fp.string.String note;
	scope(exit) fp.string.free(note);
	if (fixTitle.length > 0)
		cast(void) fp.string.append(note, "fix-it: ", fixTitle);
	fp.string.String rendered;
	scope(exit) fp.string.free(rendered);
	if (creek.emit_state.renderLocatedDiagnostic(store, unitEntity, errorStart, errorEnd, sourcePath, preprocessedText, diagnose.Kind.error, fp.string.slice(headline), fp.string.slice(note), rendered))
		return failDriver(outcome, fp.string.slice(rendered));
	immutable location = diagnose.lineColumn(preprocessedText, errorStart);
	fp.string.String message;
	scope(exit) fp.string.free(message);
	cast(void) fp.string.append(message, sourcePath, ":");
	cast(void) fp.string.numbers.appendUnsigned(message, location.line);
	cast(void) fp.string.concatenate(message, ":");
	cast(void) fp.string.numbers.appendUnsigned(message, location.column);
	cast(void) fp.string.append(message, ": ", fp.string.slice(headline));
	if (fp.string.size(note) > 0) cast(void) fp.string.append(message, "\n", fp.string.slice(note));
	return failDriver(outcome, fp.string.slice(message));
}

private CompileResult failDoirDiagnostics(ref CompileResult outcome, ref doir.build.Build build, doir.build.Outcome status) @trusted {
	fp.string.String message;
	scope(exit) fp.string.free(message);
	if (status == doir.build.Outcome.refused)
		return failDriver(outcome, "DOIR backend ran out of memory");
	if (status == doir.build.Outcome.pending) {
		cast(void) fp.string.append(message, "DOIR pending: ", build.semantics.evaluation.pendingReason);
		return failDriver(outcome, fp.string.slice(message));
	}
	if (build.unreadable)
		return failDriver(outcome, "DOIR could not read prelude files");
	foreach (ref diagnostic; fp.dynarray.slice(build.semantics.evaluation.diagnostics)) {
		if (fp.string.size(message) > 0) cast(void) fp.string.concatenate(message, "\n");
		if (build.semantics.evaluation.store !is null && diagnostic.subject != ecrs.registry.invalidEntity) {
			const located = doir.engine.locations.locate(*build.semantics.evaluation.store, diagnostic.subject);
			if (!located.isNull && located.get.file.length > 0) {
				cast(void) fp.string.append(message, located.get.file, ":");
				cast(void) fp.string.numbers.appendUnsigned(message, located.get.start.line);
				cast(void) fp.string.concatenate(message, ":");
				cast(void) fp.string.numbers.appendUnsigned(message, located.get.start.column);
				cast(void) fp.string.concatenate(message, ": ");
			}
		}
		cast(void) fp.string.append(message, "doir: ", fp.string.slice(diagnostic.message));
		const hint = fp.string.slice(diagnostic.hint);
		if (hint.length > 0) cast(void) fp.string.append(message, " (hint: ", hint, ")");
	}
	if (fp.string.size(message) == 0)
		cast(void) fp.string.concatenate(message, "DOIR backend reported an unspecified compilation error");
	return failDriver(outcome, fp.string.slice(message));
}

private fp.string.String defaultOutputPath(const(char)[] sourcePath, ActionKind action) {
	if (action == ActionKind.compileShared)
		return fp.string.clone("liba.so").get(fp.string.String.init);
	if (action != ActionKind.compileObject)
		return fp.string.clone("a.out").get(fp.string.String.init);
	size_t slash = sourcePath.length;
	while (slash > 0 && sourcePath[slash - 1] != '/' && sourcePath[slash - 1] != '\\') --slash;
	const baseName = sourcePath[slash .. $];
	size_t dot = baseName.length;
	while (dot > 0 && baseName[dot - 1] != '.') --dot;
	const stem = dot > 1 ? baseName[0 .. dot - 1] : baseName;
	fp.string.String outPath;
	if (!fp.string.append(outPath, stem.length > 0 ? stem : "a", ".o")) {
		fp.string.free(outPath);
		return fp.string.String.init;
	}
	return outPath;
}

private bool hasPreludeFiles(const(char)[] directory) {
	auto builtinPath = fp.io.joinPath(directory, "builtin.doir");
	if (builtinPath.isNull) return false;
	scope(exit) fp.string.free(builtinPath.get);
	auto probe = fp.io.readFile(fp.string.slice(builtinPath.get));
	if (probe.isNull) return false;
	fp.string.free(probe.get);
	return true;
}

private fp.string.String ensureTrailingSlash(const(char)[] directory) {
	if (directory.length == 0) return fp.string.String.init;
	if (directory[$ - 1] == '/' || directory[$ - 1] == '\\')
		return fp.string.clone(directory).get(fp.string.String.init);
	return fp.string.joined(directory, "/").get(fp.string.String.init);
}

private const(char)[] splitOutputDirectory(const(char)[] outputPath) @safe {
	size_t slash = outputPath.length;
	while (slash > 0 && outputPath[slash - 1] != '/' && outputPath[slash - 1] != '\\') --slash;
	if (slash == 0) return ".";
	return slash == 1 ? outputPath[0 .. 1] : outputPath[0 .. slash - 1];
}

private const(char)[] splitOutputLeaf(const(char)[] outputPath) @safe {
	size_t slash = outputPath.length;
	while (slash > 0 && outputPath[slash - 1] != '/' && outputPath[slash - 1] != '\\') --slash;
	const leaf = outputPath[slash .. $];
	return leaf.length > 0 ? leaf : "a.out";
}

private fp.string.String probeExecutablePrelude(const(char)[] executablePath) {
	const exeDir = fp.io.directoryOf(executablePath);
	const baseDir = exeDir.length > 0 ? exeDir : ".";
	static immutable string[4] suffixes = ["../share/doir", "..", "../../DOIR", "../DOIR"];
	foreach (suffix; suffixes) {
		auto candidate = fp.io.joinPath(baseDir, suffix);
		if (candidate.isNull) continue;
		if (hasPreludeFiles(fp.string.slice(candidate.get)))
			return candidate.get;
		fp.string.free(candidate.get);
	}
	return fp.string.String.init;
}

private fp.string.String readEnvironmentVariable(const(char)[] name) @trusted {
	char[512] smallBuffer;
	immutable needed = fp.os.copyEnvironment(name, smallBuffer[]);
	if (needed <= 0) return fp.string.String.init;
	if (cast(size_t) needed <= smallBuffer.length)
		return fp.string.clone(smallBuffer[0 .. cast(size_t) needed]).get(fp.string.String.init);
	auto buffer = fp.pointer.allocate!char(cast(size_t) needed);
	if (buffer is null) return fp.string.String.init;
	scope(exit) fp.pointer.free(buffer);
	immutable copied = fp.os.copyEnvironment(name, buffer[0 .. cast(size_t) needed]);
	if (copied <= 0) return fp.string.String.init;
	return fp.string.clone(buffer[0 .. cast(size_t) copied]).get(fp.string.String.init);
}


// --- unit tests --------------------------------------------------------------

@safe unittest {
	// Creek source and header extensions enable Creek extensions by default.
	assert(dialectForPath("app.ck") == Dialect.creek, ".ck selects Creek dialect");
	assert(dialectForPath("dir/defs.hk") == Dialect.creek, ".hk selects Creek dialect");
	assert(dialectForPath("plain.c") == Dialect.strictC23, ".c selects strict C23 dialect");
	assert(dialectForPath("plain.h") == Dialect.strictC23, ".h selects strict C23 dialect");
	assert(dialectForPath("noext") == Dialect.strictC23, "unknown extension defaults to strict C23");
	assert(dialectForPath("") == Dialect.strictC23, "empty path defaults to strict C23");
}

@system unittest {
	// End-to-end driver check: preprocess, syntax-check, and `--emit-doir` with real `<stdio.h>` promotion.
	const source = "#include <stdio.h>\nint add(int a, int b) { return a + b; }\nint main(void) { printf(\"%d %d\\n\", add(20, 22), EOF); return 0; }\n";

	CompileOptions preOpts;
	preOpts.sourcePath = "hello.c";
	preOpts.action = ActionKind.preprocessOnly;
	auto preOut = compileSource(source, preOpts);
	scope(exit) free(preOut);
	assert(preOut.ok, "preprocessing hello.c succeeds");
	assert(fp.string.contains(fp.string.slice(preOut.outputText), "printf"), "preprocessed text exposes printf");

	CompileOptions doirOpts;
	doirOpts.sourcePath = "hello.c";
	doirOpts.action = ActionKind.emitDoir;
	auto doirOut = compileSource(source, doirOpts);
	scope(exit) free(doirOut);
	assert(doirOut.ok, "emitting DOIR for hello.c with real <stdio.h> succeeds");
	assert(doirOut.promotedHeaders >= 1, "<stdio.h> promoted into at least one DOIR header module");
	const irText = fp.string.slice(doirOut.outputText);
	assert(fp.string.contains(irText, "creek_mod_stdio_h_"), "emitted DOIR includes promoted stdio module");
	assert(fp.string.contains(irText, "std.os.process.exit"), "emitted DOIR includes executable exit wrapper");
}
