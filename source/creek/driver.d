/// Top-level compiler driver connecting Creek preprocessing, `libparse` CST parsing, header-to-DOIR-module promotion, ECRS lowering, and in-process DOIR native code generation.
module creek.driver;

static import creek.components.source;
static import creek.emit_interop;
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

/// Configuration for one Creek compilation unit.
struct CompileOptions {
	const(char)[] sourcePath; /// Display and include-resolution path for the primary source file.
	const(char)[] outputPath; /// Output file path (`-o`), or empty for the action's default.
	const(char)[] doirPreludeDir; /// Directory holding DOIR's `builtin.doir`, `std/standard.doir`, and `reference/`.
	const(char)[] doirModuleRoot; /// Optional `--module-root` directory for DOIR `.bin.doir` caches (empty = disabled).
	const(char[])[] includeDirs; /// User `-I` include search directories.
	const(char[])[] defines; /// Command-line `-D` macro definitions (`NAME` or `NAME=VALUE`).
	const(char[])[] undefines; /// Command-line `-U` macro undefinitions.
	const(char[])[] libraries; /// Extra `-l` dynamic libraries beyond `libc.so.6`.
	Dialect dialect = Dialect.strictC23; /// Active language dialect.
	ActionKind action = ActionKind.compileExecutable; /// Compilation pipeline endpoint.
	HeaderModulePolicy headerModules = HeaderModulePolicy.enabled; /// Opportunistic header promotion switch.
	doir.core.comptime.ComptimeHost comptimeHost = doir.core.comptime.ComptimeHost.auto_; /// DOIR comptime evaluation host (`auto_`, `jit`, or `mizu`).
}

/// Outcome and owned outputs of a single Creek compilation.
/// Release with `scope(exit) free(result)`.
struct CompileResult {
	bool ok = false; /// True when compilation succeeded with no errors.
	fp.string.String outputText; /// Preprocessed C (`-E`) or formatted DOIR (`--emit-doir`) output; owned.
	fp.string.String errorText; /// Human-readable diagnostic text on failure; owned.
	size_t promotedHeaders = 0; /// Count of newly promoted header DOIR modules.
	size_t cacheHits = 0; /// Count of promoted header module cache hits (in-memory plus on-disk).
	size_t diskCacheHits = 0; /// Count of promoted header module hits served from on-disk `.creekhdr` files.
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

	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	if (!creek.syntax.grammar.loadGrammar(grammar, options.dialect))
		return failDriver(outcome, "failed to load Creek PEG grammar");

	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	if (!creek.types.initialize(types))
		return failDriver(outcome, "out of memory initializing type table");

	auto rootBlock = doir.core.builders.createRoot(store);
	auto typesBlock = doir.core.builders.createRoot(store);
	if (rootBlock.block == ecrs.registry.invalidEntity || typesBlock.block == ecrs.registry.invalidEntity)
		return failDriver(outcome, "out of memory creating DOIR root block");

	immutable emitMode = emitModeForAction(options.action);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	if (!creek.emit_state.initializeEmitState(state, store, strings, grammar, types, rootBlock, emitMode))
		return failDriver(outcome, "out of memory initializing emitter state");
	configureEmitStateForDriver(state, typesBlock, engine.positions, options);

	if (!prepareRootPrelude(state, engine, options, outcome))
		return outcome;

	creek.headers.HeaderModuleCache headerCache;
	scope(exit) creek.headers.free(headerCache);
	creek.preprocess.PreprocessOptions preOptions = buildPreprocessOptions(options, headerCache, store, strings, grammar, types, rootBlock, typesBlock);
	if (headerCache.store !is null)
		state.headerCachePtr = &headerCache;

	const sourcePath = options.sourcePath.length > 0 ? options.sourcePath : "<stdin>";
	state.currentSourcePath = sourcePath;
	auto preprocessed = creek.preprocess.preprocessSource(store, sourcePath, source, preOptions);
	scope(exit) creek.preprocess.free(preprocessed);
	copyHeaderStats(outcome, headerCache);
	if (!preprocessed.ok)
		return failDriver(outcome, fp.string.slice(preprocessed.errorMessage));

	if (options.action == ActionKind.preprocessOnly)
		return finishTextAction(outcome, fp.string.slice(preprocessed.output));
	const parsed = creek.syntax.grammar.parseInto(grammar, store, fp.string.slice(preprocessed.output));
	if (!parsed.ok)
		return failSyntax(outcome, store, sourcePath, fp.string.slice(preprocessed.output), parsed);
	if (options.action == ActionKind.checkSyntax) {
		outcome.ok = true;
		return outcome;
	}
	return lowerAndBuild(outcome, state, engine, strings, rootBlock, sourcePath, source, preprocessed, parsed.root, options);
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
	if (filePaths.length == 0)
		return failDriver(outcome, "missing input file");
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

	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	if (!creek.syntax.grammar.loadGrammar(grammar, options.dialect))
		return failDriver(outcome, "failed to load Creek PEG grammar");

	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	if (!creek.types.initialize(types))
		return failDriver(outcome, "out of memory initializing type table");

	auto rootBlock = doir.core.builders.createRoot(store);
	auto typesBlock = doir.core.builders.createRoot(store);
	if (rootBlock.block == ecrs.registry.invalidEntity || typesBlock.block == ecrs.registry.invalidEntity)
		return failDriver(outcome, "out of memory creating DOIR root block");

	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	if (!creek.emit_state.initializeEmitState(state, store, strings, grammar, types, rootBlock, creek.emit_state.EmitMode.executable))
		return failDriver(outcome, "out of memory initializing emitter state");
	configureEmitStateForDriver(state, typesBlock, engine.positions, options);
	state.tuCount = filePaths.length;

	if (!prepareRootPrelude(state, engine, options, outcome))
		return outcome;

	creek.headers.HeaderModuleCache headerCache;
	scope(exit) creek.headers.free(headerCache);
	creek.preprocess.PreprocessOptions preOptions = buildPreprocessOptions(options, headerCache, store, strings, grammar, types, rootBlock, typesBlock);
	if (headerCache.store !is null)
		state.headerCachePtr = &headerCache;
	return compileMultipleUnits(outcome, filePaths, options, preOptions, headerCache, state, engine, strings, grammar, rootBlock);
}


// --- pipeline helpers --------------------------------------------------------

private creek.emit_state.EmitMode emitModeForAction(ActionKind action) @safe {
	if (action == ActionKind.compileObject) return creek.emit_state.EmitMode.objectFile;
	if (action == ActionKind.emitDoirModule) return creek.emit_state.EmitMode.headerModule;
	return creek.emit_state.EmitMode.executable;
}

private void configureEmitStateForDriver(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder typesBlock, ref doir.core.positions.Positions positions, ref const CompileOptions options) @trusted {
	state.typesBlock = typesBlock;
	state.positions = &positions;
	state.includeDirs = options.includeDirs;
	state.includeUnittests = options.action == ActionKind.runTests;
	configureEmitComptime(state, options);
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
}

private CompileResult compileMultipleUnits(ref CompileResult outcome, const(char[])[] filePaths, ref const CompileOptions options, ref const creek.preprocess.PreprocessOptions preOptions, ref creek.headers.HeaderModuleCache headerCache, ref creek.emit_state.EmitState state, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ref const creek.syntax.grammar.CreekGrammar grammar, doir.core.builders.BlockBuilder rootBlock) @trusted {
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
		auto preprocessed = creek.preprocess.preprocessSource(*engine.store, filePath, fp.string.slice(text), preOptions);
		scope(exit) creek.preprocess.free(preprocessed);
		if (!preprocessed.ok)
			return failDriver(outcome, fp.string.slice(preprocessed.errorMessage));
		if (options.action == ActionKind.preprocessOnly) {
			if (!fp.string.concatenate(combinedPre, fp.string.slice(preprocessed.output)))
				return failDriver(outcome, "out of memory buffering preprocessed output");
			continue;
		}
		const parsed = creek.syntax.grammar.parseInto(grammar, *engine.store, fp.string.slice(preprocessed.output));
		if (!parsed.ok)
			return failSyntax(outcome, *engine.store, filePath, fp.string.slice(preprocessed.output), parsed);
		if (!fp.dynarray.pushBack(units, ParsedUnit(preprocessed.unitEntity, parsed.root, fp.string.size(text))))
			return failDriver(outcome, "out of memory recording parsed translation unit");
	}
	outcome.promotedHeaders = headerCache.cacheMisses;
	outcome.cacheHits = headerCache.cacheHits;
	outcome.diskCacheHits = headerCache.diskCacheHits;
	outcome.textualFallbacks = headerCache.textualFallbacks;
	if (options.action == ActionKind.preprocessOnly)
		return finishTextAction(outcome, fp.string.slice(combinedPre));
	if (options.action == ActionKind.checkSyntax) {
		outcome.ok = true;
		return outcome;
	}
	return lowerMultipleUnits(outcome, filePaths, fp.dynarray.slice(units), totalLength, state, engine, strings, rootBlock, options);
}

private CompileResult lowerMultipleUnits(ref CompileResult outcome, const(char[])[] filePaths, const(ParsedUnit)[] units, size_t totalLength, ref creek.emit_state.EmitState state, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, doir.core.builders.BlockBuilder rootBlock, ref const CompileOptions options) @trusted {
	foreach (ref unit; units)
		if (!creek.emit_stmt.collectUnitDefinedSymbols(state, unit.cstRoot))
			return failDriver(outcome, fp.string.slice(state.errorMessage));

	foreach (index, ref unit; units) {
		state.currentSourcePath = filePaths[index];
		if (!creek.emit_state.resetUnitScope(state, index))
			return failDriver(outcome, "out of memory resetting translation unit scope");
		if (!creek.headers.importPromotedHeadersForUnit(state, unit.unitEntity))
			return failDriver(outcome, "failed importing promoted header modules");
		if (!creek.emit_stmt.emitTranslationUnit(state, unit.cstRoot))
			return failDriver(outcome, fp.string.size(state.errorMessage) > 0 ? fp.string.slice(state.errorMessage) : "lowering failed");
	}
	if (options.action == ActionKind.compileExecutable || (options.action == ActionKind.emitDoir && state.sawMain)) {
		if (!creek.emit_stmt.emitProgramEntry(state))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
	}
	if (!creek.emit_state.spliceTypesIntoRoot(*engine.store, rootBlock.block, state.typesBlock.block))
		return failDriver(outcome, "out of memory ordering DOIR type declarations");
	if (!creek.emit_state.assignTreePositions(*engine.store, engine.positions, rootBlock.block, totalLength))
		return failDriver(outcome, "out of memory assigning DOIR lexical positions");

	if (options.action == ActionKind.emitDoir) {
		if (!creek.emit_interop.printDoirTree(*engine.store, strings, rootBlock.block, outcome.outputText))
			return failDriver(outcome, "out of memory formatting DOIR output");
		outcome.ok = true;
		return outcome;
	}
	if (options.action == ActionKind.runTests)
		return executeDoirUnittests(outcome, engine, strings, rootBlock.block, fp.dynarray.slice(state.unittests), filePaths[0], "", options);
	return runDoirCodegen(outcome, engine, strings, rootBlock.block, filePaths[0], "", options);
}

private bool prepareRootPrelude(ref creek.emit_state.EmitState state, ref doir.query.QueryEngine engine, ref const CompileOptions options, ref CompileResult outcome) {
	if (options.action == ActionKind.preprocessOnly || options.action == ActionKind.checkSyntax)
		return true;
	if (!creek.emit_state.mountCreekLibrary(state, engine.positions)) {
		cast(void) failDriver(outcome, fp.string.slice(state.errorMessage));
		return false;
	}
	if (state.mode == creek.emit_state.EmitMode.executable && !creek.emit_state.ensureLibcLibrary(state)) {
		cast(void) failDriver(outcome, fp.string.slice(state.errorMessage));
		return false;
	}
	return true;
}

private creek.preprocess.PreprocessOptions buildPreprocessOptions(ref const CompileOptions options, ref creek.headers.HeaderModuleCache cache, ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref const creek.syntax.grammar.CreekGrammar grammar, ref creek.types.TypeTable types, doir.core.builders.BlockBuilder rootBlock, doir.core.builders.BlockBuilder typesBlock) {
	creek.preprocess.PreprocessOptions preOptions;
	preOptions.includeDirs = options.includeDirs;
	preOptions.defines = options.defines;
	preOptions.undefines = options.undefines;
	preOptions.dialect = options.dialect;
	if (options.action == ActionKind.emitDoirModule)
		preOptions.tracking = creek.preprocess_macro.QueryTracking.recordExternal;
	immutable needsDoir = options.action != ActionKind.preprocessOnly && options.action != ActionKind.checkSyntax;
	if (needsDoir && options.headerModules == HeaderModulePolicy.enabled) {
		creek.headers.initializeCache(cache, store, strings, grammar, types, rootBlock);
		cache.typesBlock = typesBlock;
		cache.targetMode = options.action == ActionKind.compileObject
			? creek.emit_state.EmitMode.objectFile
			: creek.emit_state.EmitMode.executable;
		if (options.doirModuleRoot.length > 0)
			cast(void) creek.headers.setDiskCacheRoot(cache, options.doirModuleRoot);
		preOptions.promoteHook = creek.headers.makePromoteHook(cache);
	}
	return preOptions;
}

private CompileResult lowerAndBuild(ref CompileResult outcome, ref creek.emit_state.EmitState state, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, doir.core.builders.BlockBuilder rootBlock, const(char)[] sourcePath, const(char)[] source, ref creek.preprocess.PreprocessResult preprocessed, ecrs.registry.EntityId cstRoot, ref const CompileOptions options) @trusted {
	if (!creek.headers.importPromotedHeadersForUnit(state, preprocessed.unitEntity))
		return failDriver(outcome, "failed importing promoted header modules");
	if (!creek.emit_stmt.emitTranslationUnit(state, cstRoot))
		return failDriver(outcome, fp.string.size(state.errorMessage) > 0 ? fp.string.slice(state.errorMessage) : "lowering failed");
	if (options.action == ActionKind.emitDoirModule) {
		if (!creek.emit_interop.exportStandaloneModuleDecls(state))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
		cast(void) creek.headers.promoteStandaloneModuleMacros(state, preprocessed.macros, rootBlock, sourcePath);
	} else if (options.action == ActionKind.compileExecutable) {
		if (!creek.emit_stmt.emitProgramEntry(state))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
	} else if (options.action == ActionKind.emitDoir && state.sawMain) {
		if (!creek.emit_stmt.emitProgramEntry(state))
			return failDriver(outcome, fp.string.slice(state.errorMessage));
	}
	if (!creek.emit_state.spliceTypesIntoRoot(*engine.store, rootBlock.block, state.typesBlock.block))
		return failDriver(outcome, "out of memory ordering DOIR type declarations");
	if (!creek.emit_state.assignTreePositions(*engine.store, engine.positions, rootBlock.block, source.length))
		return failDriver(outcome, "out of memory assigning DOIR lexical positions");

	if (options.action == ActionKind.emitDoir || options.action == ActionKind.emitDoirModule) {
		if (!creek.emit_interop.printDoirTree(*engine.store, strings, rootBlock.block, outcome.outputText))
			return failDriver(outcome, "out of memory formatting DOIR output");
		outcome.ok = true;
		return outcome;
	}
	if (options.action == ActionKind.runTests)
		return executeDoirUnittests(outcome, engine, strings, rootBlock.block, fp.dynarray.slice(state.unittests), sourcePath, source, options);
	return runDoirCodegen(outcome, engine, strings, rootBlock.block, sourcePath, source, options);
}

private CompileResult runDoirCodegen(ref CompileResult outcome, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId rootEntity, const(char)[] sourcePath, const(char)[] source, ref const CompileOptions options) @trusted {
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
	return executeDoirBuild(outcome, engine, strings, subjectFile, preludeDir, options.doirModuleRoot, outPath, options.action, options.comptimeHost);
}

private void configureEmitComptime(ref creek.emit_state.EmitState state, ref const CompileOptions options) {
	state.comptimeHost = options.comptimeHost;
	if (options.doirPreludeDir.length > 0)
		cast(void) fp.string.concatenate(state.preludeDir, options.doirPreludeDir);
	if (options.doirModuleRoot.length > 0)
		cast(void) fp.string.concatenate(state.moduleRoot, options.doirModuleRoot);
}

private CompileResult executeDoirBuild(ref CompileResult outcome, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId subjectFile, const(char)[] preludeDir, const(char)[] moduleRoot, const(char)[] outputPath, ActionKind action, doir.core.comptime.ComptimeHost comptimeHost) @trusted {
	doir.build.Build build;
	scope(exit) doir.build.free(build);
	build.comptime.host = comptimeHost;

	auto normalizedPrelude = ensureTrailingSlash(preludeDir);
	scope(exit) fp.string.free(normalizedPrelude);
	const outputDirectory = splitOutputDirectory(outputPath);
	const outputLeaf = splitOutputLeaf(outputPath);

	const targetCopy = fp.string.clone("targets.x86_linux");
	const outCopy = fp.string.clone(outputLeaf);
	if (fp.string.size(normalizedPrelude) == 0 || targetCopy.isNull || outCopy.isNull) {
		if (!targetCopy.isNull) { auto owned = cast(fp.string.String) targetCopy.get; fp.string.free(owned); }
		if (!outCopy.isNull) { auto owned = cast(fp.string.String) outCopy.get; fp.string.free(owned); }
		return failDriver(outcome, "out of memory configuring DOIR build");
	}
	build.explicitTargetName = cast(fp.string.String) targetCopy.get;
	build.emission.outputPathOverride = cast(fp.string.String) outCopy.get;
	build.emitAsLibrary = action == ActionKind.compileObject;
	build.emission.outputKind = action == ActionKind.compileObject
		? doir.core.emission.OutputKind.objectFile
		: doir.core.emission.OutputKind.pieExecutable;

	const prelude = doir.build.Prelude(fp.string.slice(normalizedPrelude), moduleRoot, null, null);
	if (!doir.build.openCommitted(build, engine, strings, prelude, subjectFile, doir.build.Role.program))
		return failDriver(outcome, "out of memory opening DOIR build");
	build.semantics.evaluation.requireEntryTerminator = action == ActionKind.compileExecutable;

	immutable status = doir.build.evaluate(build);
	if (status != doir.build.Outcome.built)
		return failDoirDiagnostics(outcome, build, status);

	immutable written = doir.build.writeArtifacts(build, outputDirectory);
	if (written.failed != fp.pointer.notFound || written.files == 0)
		return failDriver(outcome, "failed writing compiled ELF artifact");
	if (action == ActionKind.compileExecutable)
		cast(void) fp.io.setFilePermissions(outputPath, 0x1ED);
	outcome.ok = true;
	return outcome;
}

private CompileResult executeDoirUnittests(ref CompileResult outcome, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId rootEntity, const(creek.emit_state.UnittestRecord)[] tests, const(char)[] sourcePath, const(char)[] source, ref const CompileOptions options) @trusted {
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

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	build.comptime.host = options.comptimeHost;

	auto normalizedPrelude = ensureTrailingSlash(preludeDir);
	scope(exit) fp.string.free(normalizedPrelude);
	const prelude = doir.build.Prelude(fp.string.slice(normalizedPrelude), options.doirModuleRoot, null, null);
	if (!doir.build.openCommitted(build, engine, strings, prelude, subjectFile, doir.build.Role.program))
		return failDriver(outcome, "out of memory opening DOIR test build");
	build.semantics.evaluation.requireEntryTerminator = false;

	immutable status = doir.build.evaluateForJit(build);
	if (status != doir.build.Outcome.built)
		return failDoirDiagnostics(outcome, build, status);

	return runJitUnittestCases(outcome, build, tests, fp.string.slice(normalizedPrelude), options.comptimeHost);
}

private CompileResult runJitUnittestCases(ref CompileResult outcome, ref doir.build.Build build, const(creek.emit_state.UnittestRecord)[] tests, const(char)[] normalizedPrelude, doir.core.comptime.ComptimeHost comptimeHost) @trusted {
	auto jit = doir.core.jit.create(build.semantics.evaluation);
	scope(exit) doir.core.jit.free(jit);
	doir.core.jit_native.NativeJitContext nativeContext;
	ecrs.registry.EntityId targetRoot = ecrs.registry.invalidEntity;
	immutable wantMizu = comptimeHost == doir.core.comptime.ComptimeHost.mizu;
	if (!wantMizu && doir.core.jit_native.supported) {
		const diskCache = doir.module_cache.backendDiskCache(&build.moduleCache);
		if (doir.core.jit_native.ensureDefaultComptimeTarget(build.semantics.evaluation, normalizedPrelude, &diskCache, targetRoot)) {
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

private CompileResult failSyntax(ref CompileResult outcome, ref const ecrs.context.Context store, const(char)[] sourcePath, const(char)[] preprocessedText, ref const parse.vm.ParseIntoResult parsed) @trusted {
	size_t errorOffset = 0;
	const(char)[] detail = "unexpected token";
	if (parsed.root != ecrs.registry.invalidEntity) {
		if (const diagList = ecrs.context.findComponent!(parse.cst.DocumentDiagnostics)(store, parsed.root)) {
			const ids = fp.dynarray.slice(diagList.related);
			if (ids.length > 0) {
				if (const info = ecrs.context.findComponent!(parse.cst.DiagnosticInfo)(store, ids[0])) {
					errorOffset = info.startByte;
					if (fp.string.size(info.message) > 0)
						detail = fp.string.slice(info.message);
				}
			}
		}
	}
	immutable location = diagnose.lineColumn(preprocessedText, errorOffset);
	fp.string.String message;
	scope(exit) fp.string.free(message);
	cast(void) fp.string.append(message, sourcePath, ":");
	cast(void) fp.string.numbers.appendUnsigned(message, location.line);
	cast(void) fp.string.concatenate(message, ":");
	cast(void) fp.string.numbers.appendUnsigned(message, location.column);
	cast(void) fp.string.append(message, ": syntax error: ", detail);
	return failDriver(outcome, fp.string.slice(message));
}

private CompileResult failDoirDiagnostics(ref CompileResult outcome, ref const doir.build.Build build, doir.build.Outcome status) {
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
		cast(void) fp.string.append(message, "doir: ", fp.string.slice(diagnostic.message));
		const hint = fp.string.slice(diagnostic.hint);
		if (hint.length > 0) cast(void) fp.string.append(message, " (hint: ", hint, ")");
	}
	if (fp.string.size(message) == 0)
		cast(void) fp.string.concatenate(message, "DOIR backend reported an unspecified compilation error");
	return failDriver(outcome, fp.string.slice(message));
}

private fp.string.String defaultOutputPath(const(char)[] sourcePath, ActionKind action) {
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
