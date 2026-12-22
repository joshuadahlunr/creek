/// Opportunistic in-memory and on-disk Header-to-DOIR-Module promotion and Tier 1–4 automatic macro promotion (`PP-Headers`, `PP-MacroPromote`).
/// Guarded top-level `#include`s are parsed once into a `creek_mod_*` DOIR namespace inside the shared `ecrs.context.Context`, keyed by `(canonicalPath, dialect, queriedExternalMacros)`, with optional pure-ECRS `.bin.doir` persistence under `--module-root` and transparent textual fallback for fragment headers.
module creek.headers;

static import creek.components.source;
static import creek.driver;
static import creek.emit_expr;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
static import creek.header_codec;
static import creek.preprocess;
static import creek.preprocess_macro;
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;
static import fp.string.numbers;
static import parse.cst;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Maximum recursive header-module promotion depth permitted (`PP-Limits`).
enum size_t maxHeaderPromotionDepth = 32;

/// Negative cache record remembering a header that fell back to textual `#include` under a specific external macro environment (`PP-Headers`).
private struct FailedHeaderEntry {
	fp.string.String canonicalPath; /// Normalized header path; owned.
	creek.driver.Dialect dialect = creek.driver.Dialect.strictC23; /// Header dialect attempted.
	fp.dynarray.DynamicArray!(creek.components.source.QueriedMacro) queriedExternalMacros; /// External macro dependencies consulted before fallback; owned.
}

/// Session-wide cache of promoted header DOIR modules living inside the shared ECRS store.
/// Release with `scope(exit) free(cache)`.
struct HeaderModuleCache {
	ecrs.context.Context* store = null; /// Shared ECRS context holding CSTs, header metadata, and DOIR IR; borrowed.
	doir.core.strings.Strings* strings = null; /// Shared DOIR string interner; borrowed.
	const(creek.syntax.grammar.CreekGrammar)* grammar = null; /// Compiled primary `libparse` grammar; borrowed.
	const(creek.syntax.grammar.CreekGrammar)* c23Grammar = null; /// Optional strict C23 grammar used for `.h` / `<...>` headers when the caller is `.ck`; borrowed.
	creek.types.TypeTable* types = null; /// Session-wide canonical C23 type table; borrowed.
	doir.core.builders.BlockBuilder rootBlock; /// TU DOIR root block where promoted `creek_mod_*` namespaces mount.
	doir.core.builders.BlockBuilder typesBlock; /// Block receiving canonical `_c_*` type declarations prior to user functions.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) promotedEntities; /// Cached promoted header entities in `store`; owned.
	fp.dynarray.DynamicArray!FailedHeaderEntry failedPromotions; /// Negative cache of headers that fell back to textual `#include`; owned.
	fp.dynarray.DynamicArray!(fp.string.String) activeCreekModules; /// Canonical paths of `.ck` modules currently being compiled (cycle guard); owned.
	fp.string.String diskCacheDir; /// Optional `<moduleRoot>/_creek_headers` directory for `.bin.doir` header cache files; owned.
	creek.emit_state.EmitMode targetMode = creek.emit_state.EmitMode.executable; /// Target compilation mode for header extern bindings.
	size_t activeDepth = 0; /// Current recursive header promotion nesting depth.
	uint nextModuleId = 1; /// Monotonic suffix counter ensuring unique DOIR module namespace names.
	size_t cacheHits = 0; /// Number of `#include`s served directly from cached DOIR header modules.
	size_t diskCacheHits = 0; /// Number of `#include`s served directly from on-disk `.bin.doir` header cache entries.
	size_t cacheMisses = 0; /// Number of headers newly promoted into DOIR modules.
	size_t textualFallbacks = 0; /// Number of guarded headers that fell back to textual `#include`.
}


// --- lifecycle ---------------------------------------------------------------

/// Initializes `cache` bound to the shared ECRS `store`, DOIR `strings`, `grammar`, `types`, and `rootBlock`.
///
/// Params:
///   cache = Header cache to initialize.
///   store = Shared ECRS context.
///   strings = Shared DOIR string table.
///   grammar = Compiled Creek `libparse` grammar.
///   types = Session-wide C23 type table.
///   rootBlock = Target DOIR root block receiving promoted `creek_mod_*` namespaces.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// HeaderModuleCache cache;
/// scope(exit) free(cache);
/// initializeCache(cache, store, strings, grammar, types, root);
/// assert(validateInvariants(cache));
/// ---
void initializeCache(ref HeaderModuleCache cache, ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref const creek.syntax.grammar.CreekGrammar grammar, ref creek.types.TypeTable types, doir.core.builders.BlockBuilder rootBlock) @trusted {
	free(cache);
	cache.store = &store;
	cache.strings = &strings;
	cache.grammar = &grammar;
	cache.types = &types;
	cache.rootBlock = rootBlock;
	cache.typesBlock = rootBlock;

	assert(validateInvariants(cache), "initialized header cache satisfies invariants");
}

/// Configures on-disk `.bin.doir` header caching under `<moduleRoot>/_creek_headers`, or disables it when `moduleRoot` is empty.
///
/// Params:
///   cache = Initialized header cache.
///   moduleRoot = DOIR `--module-root` directory path, or empty to disable disk caching.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// HeaderModuleCache cache;
/// scope(exit) free(cache);
/// assert(setDiskCacheRoot(cache, "/tmp/doir_mod_root"));
/// assert(fp.string.endsWith(fp.string.slice(cache.diskCacheDir), "_creek_headers"));
/// ---
bool setDiskCacheRoot(ref HeaderModuleCache cache, const(char)[] moduleRoot) {
	fp.string.free(cache.diskCacheDir);
	if (moduleRoot.length == 0) return true;
	const separator = moduleRoot[$ - 1] == '/' ? "" : "/";
	const joined = fp.string.joined(moduleRoot, separator, "_creek_headers");
	if (joined.isNull) return false;
	cache.diskCacheDir = cast(fp.string.String) joined.get;
	return true;
}

/// Registers the primary translation unit's canonical path on `cache.activeCreekModules` so circular imports back to the root `.ck` file are detected (`CK-Import`).
///
/// Params:
///   cache = Initialized header module cache.
///   sourcePath = Path of the active root `.ck` translation unit.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// HeaderModuleCache cache;
/// scope(exit) free(cache);
/// assert(registerActiveCreekRoot(cache, "app.ck"));
/// ---
bool registerActiveCreekRoot(ref HeaderModuleCache cache, const(char)[] sourcePath) {
	if (sourcePath.length == 0 || sourcePath[0] == '<') return true;
	auto normalized = creek.preprocess.normalizeFilePath(sourcePath);
	if (fp.string.size(normalized) == 0) return false;
	const normSlice = fp.string.slice(normalized);
	foreach (ref active; fp.dynarray.slice(cache.activeCreekModules)) {
		if (fp.string.slice(active) == normSlice) {
			fp.string.free(normalized);
			return true;
		}
	}
	if (!fp.dynarray.pushBack(cache.activeCreekModules, normalized)) {
		fp.string.free(normalized);
		return false;
	}
	return true;
}

/// Attaches hidden anonymous type namespaces onto `state` for any record or enum types referenced by `exports` that belong to transitively imported `.ck` modules.
/// This keeps methods callable on returned types from private dependencies without exposing the private dependency's module namespace.
package bool attachHiddenReferencedTypeNamespaces(ref const HeaderModuleCache cache, ref creek.emit_state.EmitState state, ref const creek.emit_state.HeaderExports exports) @trusted {
	if (cache.store is null || state.types is null) return true;
	fp.dynarray.DynamicArray!(creek.types.TypeId) referenced;
	scope(exit) fp.dynarray.free(referenced);
	collectExportsReferencedTypes(*state.types, exports, referenced);
	foreach (typeId; fp.dynarray.slice(referenced)) {
		if (creek.emit_state.lookupTypeNamespace(state, typeId) != 0) continue;
		if (!attachTransitiveTypeFromCache(cache, state, typeId)) return false;
	}
	return true;
}

private void collectExportsReferencedTypes(ref const creek.types.TypeTable types, ref const creek.emit_state.HeaderExports exports, ref fp.dynarray.DynamicArray!(creek.types.TypeId) output) {
	foreach (ref td; fp.dynarray.slice(exports.typedefs))
		collectTypeIdsRecursive(types, td.typeId, output, 0);
	foreach (ref tg; fp.dynarray.slice(exports.tags))
		collectTypeIdsRecursive(types, tg.typeId, output, 0);
	foreach (ref sy; fp.dynarray.slice(exports.symbols))
		collectTypeIdsRecursive(types, sy.typeId, output, 0);
	foreach (ref ov; fp.dynarray.slice(exports.overloadSets))
		foreach (ref mem; fp.dynarray.slice(ov.members))
			collectTypeIdsRecursive(types, mem.typeId, output, 0);
	foreach (ref ns; fp.dynarray.slice(exports.namespaces)) {
		collectTypeIdsRecursive(types, ns.ownerTypeId, output, 0);
		foreach (ref td; fp.dynarray.slice(ns.typedefs))
			collectTypeIdsRecursive(types, td.typeId, output, 0);
		foreach (ref tg; fp.dynarray.slice(ns.tags))
			collectTypeIdsRecursive(types, tg.typeId, output, 0);
		foreach (ref sy; fp.dynarray.slice(ns.symbols))
			collectTypeIdsRecursive(types, sy.typeId, output, 0);
	}
}

// bounded: `16`, collecting canonical record/enum `TypeId`s reachable through exported declarations
private void collectTypeIdsRecursive(ref const creek.types.TypeTable types, creek.types.TypeId typeId, ref fp.dynarray.DynamicArray!(creek.types.TypeId) output, size_t depth) {
	if (typeId == creek.types.invalidType || depth >= 16) return;
	const info = &creek.types.typeOf(types, typeId);
	if (info.kind == creek.types.TypeKind.pointer || info.kind == creek.types.TypeKind.array || info.kind == creek.types.TypeKind.slice) {
		collectTypeIdsRecursive(types, info.inner, output, depth + 1);
		return;
	}
	if (info.kind == creek.types.TypeKind.function_) {
		collectTypeIdsRecursive(types, info.inner, output, depth + 1);
		foreach (paramType; fp.dynarray.slice(info.parameters))
			collectTypeIdsRecursive(types, paramType, output, depth + 1);
		return;
	}
	if (info.kind != creek.types.TypeKind.record && !info.isEnumTag && !info.isScopedEnum) return;
	foreach (existing; fp.dynarray.slice(output))
		if (existing == typeId) return;
	if (!fp.dynarray.pushBack(output, typeId)) return;
	if (info.kind == creek.types.TypeKind.record) {
		foreach (ref field; fp.dynarray.slice(info.fields))
			collectTypeIdsRecursive(types, field.fieldType, output, depth + 1);
		foreach (ref variant; fp.dynarray.slice(info.variants))
			collectTypeIdsRecursive(types, variant.payloadType, output, depth + 1);
	}
}

private bool attachTransitiveTypeFromCache(ref const HeaderModuleCache cache, ref creek.emit_state.EmitState state, creek.types.TypeId typeId) @trusted {
	foreach (entity; fp.dynarray.slice(cache.promotedEntities)) {
		const modExports = ecrs.context.findComponent!(creek.emit_state.HeaderExports)(*cache.store, entity);
		if (modExports is null) continue;
		foreach (ref nsItem; fp.dynarray.slice(modExports.namespaces)) {
			if (nsItem.ownerTypeId == typeId)
				return creek.emit_state.attachHiddenTypeNamespace(state, *modExports, nsItem);
		}
	}
	return true;
}

private struct SavedTypeNamespaces {
	fp.dynarray.DynamicArray!size_t indices;
}

private bool saveTypeNamespaces(ref const creek.types.TypeTable types, ref SavedTypeNamespaces saved) {
	foreach (ref entry; fp.dynarray.slice(types.entries)) {
		if (!fp.dynarray.pushBack(saved.indices, entry.typeNamespace)) {
			fp.dynarray.free(saved.indices);
			return false;
		}
	}
	return true;
}

private void restoreTypeNamespaces(ref creek.types.TypeTable types, ref SavedTypeNamespaces saved) {
	const count = fp.dynarray.size(saved.indices);
	auto entries = fp.dynarray.slice(types.entries);
	foreach (index; 0 .. count) {
		if (index < entries.length)
			entries[index].typeNamespace = saved.indices[index];
	}
	fp.dynarray.free(saved.indices);
}

/// Releases owned index arrays and disk-cache path inside `cache` (ECRS components in `store` are freed via `freeAllSourceComponents` / `freeAllHeaderExports`).
///
/// Params:
///   cache = Header cache to release.
///
/// Examples:
/// ---
/// HeaderModuleCache cache;
/// free(cache);
/// assert(validateInvariants(cache));
/// ---
void free(ref HeaderModuleCache cache) {
	fp.dynarray.free(cache.promotedEntities);
	foreach (ref failed; fp.dynarray.slice(cache.failedPromotions)) {
		fp.string.free(failed.canonicalPath);
		foreach (ref queried; fp.dynarray.slice(failed.queriedExternalMacros))
			creek.components.source.free(queried);
		fp.dynarray.free(failed.queriedExternalMacros);
	}
	fp.dynarray.free(cache.failedPromotions);
	foreach (ref modPath; fp.dynarray.slice(cache.activeCreekModules))
		fp.string.free(modPath);
	fp.dynarray.free(cache.activeCreekModules);
	fp.string.free(cache.diskCacheDir);
	cache = HeaderModuleCache.init;

	assert(validateInvariants(cache), "freed header cache satisfies invariants");
}


// --- promotion hook & import helpers -----------------------------------------

// wrapper: binds private callback pointer and typed `HeaderModuleCache` context into `HeaderPromoteHook`
/// Builds a `creek.preprocess.HeaderPromoteHook` wired to `cache` for opportunistic `#include` promotion.
///
/// Params:
///   cache = Initialized header module cache (must outlive the preprocessing call).
///
/// Returns: Hook struct assignable to `PreprocessOptions.promoteHook`.
///
/// Examples:
/// ---
/// HeaderModuleCache cache;
/// const hook = makePromoteHook(cache);
/// assert(hook.tryPromote !is null);
/// ---
creek.preprocess.HeaderPromoteHook makePromoteHook(ref HeaderModuleCache cache) @trusted {
	return creek.preprocess.HeaderPromoteHook(&tryPromoteHeaderCallback, &cache);
}

/// Promotes a C/Creek header specified as `<hdr.h>` or `"hdr.h"` into a cached `creek_mod_*` DOIR module for macro-free Creek `import` (`CK-Import`).
///
/// Params:
///   cache = Active session header module cache.
///   spec = Header specifier including `<...>` or `"..."`.
///   currentFile = Path of the importing translation unit.
///   includeDirs = User `-I` include directories.
///   dialect = Language dialect to parse the header under.
///
/// Returns: Promoted header entity carrying `HeaderExports`, or `ecrs.registry.invalidEntity` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import ecrs.registry;
/// HeaderModuleCache cache;
/// assert(promoteHeaderForImport(cache, "", "", null, creek.driver.Dialect.strictC23) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId promoteHeaderForImport(ref HeaderModuleCache cache, const(char)[] spec, const(char)[] currentFile, const(char[])[] includeDirs, creek.driver.Dialect dialect) @trusted {
	if (cache.store is null || spec.length < 3 || cache.activeDepth >= maxHeaderPromotionDepth)
		return ecrs.registry.invalidEntity;
	creek.preprocess.ResolvedHeaderFile resolved;
	scope(exit) creek.preprocess.freeResolvedHeaderFile(resolved);
	if (!creek.preprocess.resolveHeaderSpec(spec, currentFile, includeDirs, resolved))
		return ecrs.registry.invalidEntity;

	const canonical = fp.string.slice(resolved.canonicalPath);
	immutable headerDialect = dialectForPromotedHeader(canonical, dialect);
	const headerGrammar = (headerDialect == creek.driver.Dialect.strictC23 && cache.c23Grammar !is null)
		? cache.c23Grammar
		: cache.grammar;
	creek.preprocess_macro.MacroTable emptyMacros;
	scope(exit) creek.preprocess_macro.free(emptyMacros);
	immutable existing = findMatchingCachedHeader(cache, canonical, headerDialect, emptyMacros);
	if (existing != ecrs.registry.invalidEntity) {
		++cache.cacheHits;
		return existing;
	}
	if (fp.string.size(cache.diskCacheDir) > 0) {
		immutable fromDisk = tryLoadDiskCachedHeader(cache, canonical, resolved.textSlice, headerDialect, emptyMacros);
		if (fromDisk != ecrs.registry.invalidEntity) return fromDisk;
	}

	++cache.activeDepth;
	scope(exit) --cache.activeDepth;
	creek.preprocess.PreprocessOptions childOptions;
	childOptions.includeDirs = includeDirs;
	childOptions.dialect = headerDialect;
	childOptions.promoteHook = makePromoteHook(cache);
	childOptions.tracking = creek.preprocess_macro.QueryTracking.recordExternal;
	childOptions.startSearchIndex = resolved.searchIndex;

	auto pre = creek.preprocess.preprocessSource(*cache.store, canonical, resolved.textSlice, childOptions, null);
	scope(exit) creek.preprocess.free(pre);
	if (!pre.ok) return ecrs.registry.invalidEntity;

	const parsed = creek.syntax.grammar.parseInto(*headerGrammar, *cache.store, fp.string.slice(pre.output));
	if (!parsed.ok) return ecrs.registry.invalidEntity;

	immutable built = buildPromotedHeaderModule(cache, canonical, resolved.textSlice, headerDialect, headerGrammar, pre, parsed.root, StaticInlinePolicy.skipForImport);
	return built.outcome == creek.preprocess.HeaderPromoteOutcome.promoted ? built.headerEntity : ecrs.registry.invalidEntity;
}

/// Compiles a first-class `.ck` module once per canonical path into `cache.rootBlock` and returns its cached `HeaderExports` entity (`CK-Import`, `CK-Export`).
/// Only `export`-marked declarations are exposed in the module's `HeaderExports`.
///
/// Params:
///   cache = Active session module cache.
///   canonicalPath = Canonical path of the `.ck` module file.
///   rawText = UTF-8 source text of the `.ck` module.
///   includeDirs = User `-I` include directories for nested imports/includes.
///   errorOut = Receives diagnostic message on compile or cycle error; owned by caller.
///
/// Returns: Cached module entity carrying `HeaderExports`, or `ecrs.registry.invalidEntity` on failure.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import fp.string;
/// HeaderModuleCache cache;
/// fp.string.String errorText;
/// scope(exit) fp.string.free(errorText);
/// assert(promoteCreekModuleForImport(cache, "", "", null, errorText) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId promoteCreekModuleForImport(ref HeaderModuleCache cache, const(char)[] canonicalPath, const(char)[] rawText, const(char[])[] includeDirs, ref fp.string.String errorOut) @trusted {
	if (cache.store is null || canonicalPath.length == 0 || cache.activeDepth >= maxHeaderPromotionDepth)
		return ecrs.registry.invalidEntity;

	creek.preprocess_macro.MacroTable emptyMacros;
	scope(exit) creek.preprocess_macro.free(emptyMacros);
	immutable existing = findMatchingCachedHeader(cache, canonicalPath, creek.driver.Dialect.creek, emptyMacros);
	if (existing != ecrs.registry.invalidEntity) {
		++cache.cacheHits;
		return existing;
	}
	foreach (ref active; fp.dynarray.slice(cache.activeCreekModules)) {
		if (fp.string.slice(active) == canonicalPath) {
			cast(void) fp.string.concatenate(errorOut, "circular `.ck` module import detected");
			return ecrs.registry.invalidEntity;
		}
	}
	const activeCopy = fp.string.clone(canonicalPath);
	if (activeCopy.isNull || !fp.dynarray.pushBack(cache.activeCreekModules, cast(fp.string.String) activeCopy.get)) {
		if (!activeCopy.isNull) { auto owned = cast(fp.string.String) activeCopy.get; fp.string.free(owned); }
		return ecrs.registry.invalidEntity;
	}
	++cache.activeDepth;
	scope(exit) {
		--cache.activeDepth;
		immutable lastIdx = fp.dynarray.size(cache.activeCreekModules) - 1;
		fp.string.free(cache.activeCreekModules[lastIdx]);
		fp.dynarray.removeAt(cache.activeCreekModules, lastIdx);
	}

	creek.preprocess.PreprocessOptions childOptions;
	childOptions.includeDirs = includeDirs;
	childOptions.dialect = creek.driver.Dialect.creek;
	childOptions.promoteHook = makePromoteHook(cache);
	childOptions.tracking = creek.preprocess_macro.QueryTracking.recordExternal;
	auto pre = creek.preprocess.preprocessSource(*cache.store, canonicalPath, rawText, childOptions, null);
	scope(exit) creek.preprocess.free(pre);
	if (!pre.ok) {
		cast(void) fp.string.concatenate(errorOut, fp.string.size(pre.errorMessage) > 0 ? fp.string.slice(pre.errorMessage) : "preprocessing imported `.ck` module failed");
		return ecrs.registry.invalidEntity;
	}
	const parsed = creek.syntax.grammar.parseInto(*cache.grammar, *cache.store, fp.string.slice(pre.output));
	if (!parsed.ok) {
		cast(void) fp.string.concatenate(errorOut, "syntax error parsing imported `.ck` module");
		return ecrs.registry.invalidEntity;
	}
	return buildCreekModuleEntity(cache, canonicalPath, includeDirs, pre, parsed.root, errorOut);
}

private ecrs.registry.EntityId buildCreekModuleEntity(ref HeaderModuleCache cache, const(char)[] canonicalPath, const(char[])[] includeDirs, ref creek.preprocess.PreprocessResult pre, ecrs.registry.EntityId cstRoot, ref fp.string.String errorOut) @trusted {
	SavedTypeNamespaces savedTypeNs;
	if (!saveTypeNamespaces(*cache.types, savedTypeNs)) return ecrs.registry.invalidEntity;
	scope(exit) restoreTypeNamespaces(*cache.types, savedTypeNs);

	auto modName = makeModuleNamespaceName(canonicalPath, cache.nextModuleId++);
	if (fp.string.size(modName) == 0) return ecrs.registry.invalidEntity;
	scope(exit) fp.string.free(modName);

	creek.emit_state.EmitState childState;
	scope(exit) creek.emit_state.free(childState);
	if (!creek.emit_state.initializeEmitState(childState, *cache.store, *cache.strings, *cache.grammar, *cache.types, cache.rootBlock, cache.targetMode))
		return ecrs.registry.invalidEntity;
	childState.typesBlock = cache.typesBlock;
	childState.headerCachePtr = &cache;
	childState.includeDirs = includeDirs;
	childState.currentSourcePath = canonicalPath;
	childState.isCreekModule = true;
	childState.bindHeaderExternsToLibc = cache.targetMode == creek.emit_state.EmitMode.executable;
	childState.hasLibcHandle = blockDeclaresLibcHandle(*cache.store, *cache.strings, cache.rootBlock.block);
	const prefixCopy = fp.string.clone(fp.string.slice(modName));
	if (prefixCopy.isNull) return ecrs.registry.invalidEntity;
	childState.modulePrefix = cast(fp.string.String) prefixCopy.get;

	if (!importPromotedHeadersForUnit(childState, pre.unitEntity) || !creek.emit_stmt.emitTranslationUnit(childState, cstRoot)) {
		cast(void) fp.string.concatenate(errorOut, fp.string.size(childState.errorMessage) > 0 ? fp.string.slice(childState.errorMessage) : "lowering imported `.ck` module failed");
		return ecrs.registry.invalidEntity;
	}

	creek.components.source.PromotedHeader meta;
	scope(exit) creek.components.source.free(meta);
	if (!populatePromotedHeaderMeta(meta, canonicalPath, fp.string.slice(modName), creek.driver.Dialect.creek, 0, pre))
		return ecrs.registry.invalidEntity;
	creek.emit_state.HeaderExports exports;
	scope(exit) creek.emit_state.freeHeaderExports(exports);
	if (!creek.emit_state.captureFileExports(childState, exports, creek.emit_state.ExportFilter.exportedOnly))
		return ecrs.registry.invalidEntity;
	immutable entity = ecrs.context.addEntity(*cache.store);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!ecrs.context.setComponent!(creek.components.source.PromotedHeader)(*cache.store, entity, meta))
		return ecrs.registry.invalidEntity;
	meta = creek.components.source.PromotedHeader.init;
	if (!ecrs.context.setComponent!(creek.emit_state.HeaderExports)(*cache.store, entity, exports))
		return ecrs.registry.invalidEntity;
	exports = creek.emit_state.HeaderExports.init;
	if (!fp.dynarray.pushBack(cache.promotedEntities, entity))
		return ecrs.registry.invalidEntity;
	++cache.cacheMisses;
	return entity;
}

private bool blockDeclaresLibcHandle(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId rootEnt) @trusted {
	const blk = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, rootEnt);
	if (blk is null) return false;
	foreach (child; fp.dynarray.slice(blk.related)) {
		const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, child);
		if (nameComp !is null && doir.core.strings.text(strings, nameComp.value) == "_creek_libc")
			return true;
	}
	return false;
}

/// Promotes eligible Tier 1–4 macros from `macros` directly into `rootBlock` when emitting a standalone `.doir` module (`--emit-doir-module`).
///
/// Params:
///   state = Emitter state for the standalone module.
///   macros = Preprocessor macro table from the input header/source.
///   rootBlock = Target DOIR root block receiving `export`ed constants/aliases/functions.
///   sourcePath = Display/canonical path of the input header.
///
/// Returns: Count of promoted macro exports added to `rootBlock`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.preprocess_macro;
/// static import doir.core.builders;
/// creek.emit_state.EmitState state;
/// creek.preprocess_macro.MacroTable macros;
/// doir.core.builders.BlockBuilder block;
/// assert(promoteStandaloneModuleMacros(state, macros, block, "") == 0);
/// ---
size_t promoteStandaloneModuleMacros(ref creek.emit_state.EmitState state, ref creek.preprocess_macro.MacroTable macros, ref doir.core.builders.BlockBuilder rootBlock, const(char)[] sourcePath) @trusted {
	if (state.store is null) return 0;
	fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList;
	scope(exit) freePromotedList(promotedList);
	return promoteHeaderMacros(state, macros, rootBlock, sourcePath, promotedList, MacroPromoteScope.includeImported);
}

/// Imports every promoted header recorded on `unitEntity`'s `ImportedHeaders` component into `state`.
///
/// Params:
///   state = Destination translation-unit emitter state.
///   unitEntity = Preprocessed unit entity carrying optional `ImportedHeaders`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.emit_state;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// assert(importPromotedHeadersForUnit(state, ecrs.context.addEntity(store)));
/// ---
bool importPromotedHeadersForUnit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId unitEntity) @trusted {
	if (unitEntity == ecrs.registry.invalidEntity) return true;
	auto imported = ecrs.context.findComponent!(creek.components.source.ImportedHeaders)(*state.store, unitEntity);
	if (imported is null) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) headerIds;
	scope(exit) fp.dynarray.free(headerIds);
	foreach (headerId; fp.dynarray.slice(imported.related))
		if (!fp.dynarray.pushBack(headerIds, headerId)) return false;
	foreach (headerId; fp.dynarray.slice(headerIds)) {
		auto exports = ecrs.context.findComponent!(creek.emit_state.HeaderExports)(*state.store, headerId);
		if (exports is null) continue;
		if (!creek.emit_state.importHeaderExports(state, *exports)) return false;
	}
	return true;
}

/// Validates structural invariants of `cache`.
///
/// Params:
///   cache = Header cache to inspect.
///
/// Returns: True when `cache` is either empty or holds valid borrowed pointers.
///
/// Examples:
/// ---
/// HeaderModuleCache cache;
/// assert(validateInvariants(cache));
/// ---
bool validateInvariants(ref const HeaderModuleCache cache) {
	if (cache.store is null) return fp.dynarray.size(cache.promotedEntities) == 0;
	return cache.strings !is null && cache.grammar !is null && cache.types !is null;
}


// --- promotion entry & disk cache replay -------------------------------------

private creek.preprocess.HeaderPromoteResult promoteUncachedHeader(ref HeaderModuleCache cache, ref const creek.preprocess.HeaderPromoteCandidate candidate, creek.driver.Dialect headerDialect, const(creek.syntax.grammar.CreekGrammar)* headerGrammar, ref const creek.preprocess_macro.MacroTable effectiveMacros, const creek.preprocess.PreprocessOptions callerOptions, ref ecrs.context.Context store) @trusted {
	creek.preprocess.HeaderPromoteResult fallback;
	++cache.activeDepth;
	scope(exit) --cache.activeDepth;

	creek.preprocess.PreprocessOptions childOptions;
	childOptions.includeDirs = callerOptions.includeDirs;
	childOptions.systemIncludeDirs = callerOptions.systemIncludeDirs;
	childOptions.dialect = headerDialect;
	childOptions.freestanding = callerOptions.freestanding;
	childOptions.pthread = callerOptions.pthread;
	childOptions.promoteHook = makePromoteHook(cache);
	childOptions.tracking = creek.preprocess_macro.QueryTracking.recordExternal;
	childOptions.startSearchIndex = candidate.searchIndex;
	childOptions.ignoreGuardMacro = candidate.guardMacro;

	auto pre = creek.preprocess.preprocessSource(store, candidate.canonicalPath, candidate.rawText, childOptions, &effectiveMacros);
	scope(exit) creek.preprocess.free(pre);
	if (!pre.ok) {
		recordFailedHeader(cache, candidate.canonicalPath, headerDialect, fp.dynarray.slice(pre.macros.queriedExternal));
		++cache.textualFallbacks;
		return fallback;
	}

	const parsed = creek.syntax.grammar.parseInto(*headerGrammar, store, fp.string.slice(pre.output));
	if (!parsed.ok) {
		recordFailedHeader(cache, candidate.canonicalPath, headerDialect, fp.dynarray.slice(pre.macros.queriedExternal));
		++cache.textualFallbacks;
		return fallback;
	}

	immutable built = buildPromotedHeaderModule(cache, candidate.canonicalPath, candidate.rawText, headerDialect, headerGrammar, pre, parsed.root);
	if (built.outcome != creek.preprocess.HeaderPromoteOutcome.promoted)
		recordFailedHeader(cache, candidate.canonicalPath, headerDialect, fp.dynarray.slice(pre.macros.queriedExternal));
	return built;
}

private ecrs.registry.EntityId findAlreadyPromotedByPath(ref const HeaderModuleCache cache, const(char)[] canonicalPath, creek.driver.Dialect dialect) @trusted {
	foreach_reverse (entity; fp.dynarray.slice(cache.promotedEntities)) {
		const meta = ecrs.context.findComponent!(creek.components.source.PromotedHeader)(*cache.store, entity);
		if (meta is null) continue;
		if (meta.dialect == dialect && fp.string.slice(meta.canonicalPath) == canonicalPath)
			return entity;
	}
	return ecrs.registry.invalidEntity;
}

private creek.preprocess.HeaderPromoteResult tryPromoteHeaderCallback(void* userData, ref const creek.preprocess.HeaderPromoteCandidate candidate, ref const creek.preprocess_macro.MacroTable callerMacros, const creek.preprocess.PreprocessOptions callerOptions, ref ecrs.context.Context store) @trusted {
	auto cache = cast(HeaderModuleCache*) userData;
	creek.preprocess.HeaderPromoteResult fallback;
	if (cache is null || cache.activeDepth >= maxHeaderPromotionDepth) return fallback;

	immutable headerDialect = dialectForPromotedHeader(candidate.canonicalPath, callerOptions.dialect);
	const headerGrammar = (headerDialect == creek.driver.Dialect.strictC23 && cache.c23Grammar !is null)
		? cache.c23Grammar
		: cache.grammar;

	// Honor guard suppression without ripping off a header's include guard while its side-effect macros stay defined.
	if (candidate.guardMacro.length > 0 && creek.preprocess_macro.isDefined(callerMacros, candidate.guardMacro)) {
		if (cache.activeDepth == 0) return fallback;
		immutable alreadyPromoted = findAlreadyPromotedByPath(*cache, candidate.canonicalPath, headerDialect);
		if (alreadyPromoted != ecrs.registry.invalidEntity) {
			++cache.cacheHits;
			return creek.preprocess.HeaderPromoteResult(creek.preprocess.HeaderPromoteOutcome.promoted, alreadyPromoted);
		}
		return fallback;
	}

	immutable existing = findMatchingCachedHeader(*cache, candidate.canonicalPath, headerDialect, callerMacros);
	if (existing != ecrs.registry.invalidEntity) {
		++cache.cacheHits;
		return creek.preprocess.HeaderPromoteResult(creek.preprocess.HeaderPromoteOutcome.promoted, existing);
	}
	if (isNegativelyCachedHeader(*cache, candidate.canonicalPath, headerDialect, callerMacros)) {
		++cache.textualFallbacks;
		return fallback;
	}
	if (fp.string.size(cache.diskCacheDir) > 0) {
		immutable fromDisk = tryLoadDiskCachedHeader(*cache, candidate.canonicalPath, candidate.rawText, headerDialect, callerMacros);
		if (fromDisk != ecrs.registry.invalidEntity)
			return creek.preprocess.HeaderPromoteResult(creek.preprocess.HeaderPromoteOutcome.promoted, fromDisk);
	}
	return promoteUncachedHeader(*cache, candidate, headerDialect, headerGrammar, callerMacros, callerOptions, store);
}

private bool isNegativelyCachedHeader(ref const HeaderModuleCache cache, const(char)[] canonicalPath, creek.driver.Dialect dialect, ref const creek.preprocess_macro.MacroTable callerMacros) {
	foreach (ref item; fp.dynarray.slice(cache.failedPromotions)) {
		if (item.dialect != dialect) continue;
		if (fp.string.slice(item.canonicalPath) != canonicalPath) continue;
		if (creek.preprocess_macro.matchesQueriedMacros(callerMacros, fp.dynarray.slice(item.queriedExternalMacros)))
			return true;
	}
	return false;
}

private bool cloneQueriedMacroEntry(ref const creek.components.source.QueriedMacro source, ref creek.components.source.QueriedMacro destination) {
	const nameCopy = fp.string.clone(fp.string.slice(source.name));
	if (nameCopy.isNull) return false;
	const bodyCopy = fp.string.clone(fp.string.slice(source.body));
	if (bodyCopy.isNull) {
		auto ownedName = cast(fp.string.String) nameCopy.get;
		fp.string.free(ownedName);
		return false;
	}
	destination.name = cast(fp.string.String) nameCopy.get;
	destination.body = cast(fp.string.String) bodyCopy.get;
	destination.presence = source.presence;
	return true;
}

private void freeFailedHeaderEntry(ref FailedHeaderEntry entry) {
	fp.string.free(entry.canonicalPath);
	foreach (ref stored; fp.dynarray.slice(entry.queriedExternalMacros))
		creek.components.source.free(stored);
	fp.dynarray.free(entry.queriedExternalMacros);
}

private void recordFailedHeader(ref HeaderModuleCache cache, const(char)[] canonicalPath, creek.driver.Dialect dialect, const(creek.components.source.QueriedMacro)[] queried) {
	FailedHeaderEntry entry;
	const pathCopy = fp.string.clone(canonicalPath);
	if (pathCopy.isNull) return;
	entry.canonicalPath = cast(fp.string.String) pathCopy.get;
	entry.dialect = dialect;
	foreach (ref item; queried) {
		creek.components.source.QueriedMacro cloned;
		if (!cloneQueriedMacroEntry(item, cloned) || !fp.dynarray.pushBack(entry.queriedExternalMacros, cloned)) {
			creek.components.source.free(cloned);
			freeFailedHeaderEntry(entry);
			return;
		}
	}
	if (!fp.dynarray.pushBack(cache.failedPromotions, entry))
		freeFailedHeaderEntry(entry);
}

private creek.driver.Dialect dialectForPromotedHeader(const(char)[] canonicalPath, creek.driver.Dialect callerDialect) @safe {
	if (fp.string.endsWith(canonicalPath, ".hk") || fp.string.endsWith(canonicalPath, ".ck"))
		return creek.driver.Dialect.creek;
	if (fp.string.startsWith(canonicalPath, "<builtin>/") || fp.string.endsWith(canonicalPath, ".h"))
		return creek.driver.Dialect.strictC23;
	return callerDialect;
}

private ecrs.registry.EntityId findMatchingCachedHeader(ref const HeaderModuleCache cache, const(char)[] canonicalPath, creek.driver.Dialect dialect, ref const creek.preprocess_macro.MacroTable callerMacros) @trusted {
	foreach (entity; fp.dynarray.slice(cache.promotedEntities)) {
		const meta = ecrs.context.findComponent!(creek.components.source.PromotedHeader)(*cache.store, entity);
		if (meta is null) continue;
		if (meta.dialect != dialect) continue;
		if (fp.string.slice(meta.canonicalPath) != canonicalPath) continue;
		if (creek.preprocess_macro.matchesQueriedMacros(callerMacros, fp.dynarray.slice(meta.queriedExternalMacros)))
			return entity;
	}
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId tryLoadDiskCachedHeader(ref HeaderModuleCache cache, const(char)[] canonicalPath, const(char)[] rawText, creek.driver.Dialect dialect, ref const creek.preprocess_macro.MacroTable callerMacros) @trusted {
	creek.header_codec.LoadedDiskHeader loaded;
	scope(exit) creek.header_codec.free(loaded);
	if (!creek.header_codec.tryReadDiskHeaderModule(fp.string.slice(cache.diskCacheDir), canonicalPath, rawText, dialect, callerMacros, *cache.types, loaded))
		return ecrs.registry.invalidEntity;

	auto modName = makeModuleNamespaceName(canonicalPath, cache.nextModuleId++);
	if (fp.string.size(modName) == 0) return ecrs.registry.invalidEntity;
	scope(exit) fp.string.free(modName);

	immutable modNameId = doir.core.strings.intern(*cache.strings, fp.string.slice(modName));
	auto modBlock = doir.core.builders.pushNamespace(cache.rootBlock, modNameId);
	if (modBlock.block == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;

	const modCopy = fp.string.clone(fp.string.slice(modName));
	if (modCopy.isNull || !patchLoadedSymbols(loaded.exports, fp.string.slice(modName), modBlock.block)) {
		if (!modCopy.isNull) { auto owned = cast(fp.string.String) modCopy.get; fp.string.free(owned); }
		discardNamespaceBlock(*cache.store, cache.rootBlock.block, modBlock.block);
		return ecrs.registry.invalidEntity;
	}
	fp.string.free(loaded.meta.moduleName);
	loaded.meta.moduleName = cast(fp.string.String) modCopy.get;

	if (!replayPromotedExportsIntoModule(cache, canonicalPath, fp.string.slice(modName), modBlock, loaded.exports)) {
		discardNamespaceBlock(*cache.store, cache.rootBlock.block, modBlock.block);
		return ecrs.registry.invalidEntity;
	}

	immutable entity = attachPromotedHeaderComponents(cache, modBlock.block, loaded.meta, loaded.macros, loaded.exports);
	if (entity == ecrs.registry.invalidEntity) {
		discardNamespaceBlock(*cache.store, cache.rootBlock.block, modBlock.block);
		return ecrs.registry.invalidEntity;
	}
	++cache.cacheHits;
	++cache.diskCacheHits;
	return entity;
}

private bool patchLoadedSymbols(ref creek.emit_state.HeaderExports exports, const(char)[] modName, ecrs.registry.EntityId modBlockEntity) {
	foreach (ref sym; fp.dynarray.slice(exports.symbols)) {
		if (sym.kind == creek.emit_state.SymbolKind.functionDecl
			|| sym.kind == creek.emit_state.SymbolKind.externGlobal
			|| sym.kind == creek.emit_state.SymbolKind.comptimeConstant) {
			const qualified = fp.string.joined(modName, ".", fp.string.slice(sym.name));
			if (qualified.isNull) return false;
			fp.string.free(sym.doirName);
			sym.doirName = cast(fp.string.String) qualified.get;
			sym.moduleBlock = modBlockEntity;
			sym.doirMaterialized = sym.kind == creek.emit_state.SymbolKind.comptimeConstant;
		}
	}
	return true;
}

private bool replayPromotedExportsIntoModule(ref HeaderModuleCache cache, const(char)[] canonicalPath, const(char)[] modName, ref doir.core.builders.BlockBuilder modBlock, ref creek.emit_state.HeaderExports exports) @trusted {
	if (fp.dynarray.size(exports.promotedExports) == 0) return true;
	SavedTypeNamespaces savedTypeNs;
	if (!saveTypeNamespaces(*cache.types, savedTypeNs)) return false;
	scope(exit) restoreTypeNamespaces(*cache.types, savedTypeNs);

	creek.emit_state.EmitState replayState;
	scope(exit) creek.emit_state.free(replayState);
	if (!creek.emit_state.initializeEmitState(replayState, *cache.store, *cache.strings, *cache.grammar, *cache.types, modBlock, creek.emit_state.EmitMode.headerModule))
		return false;
	replayState.typesBlock = cache.typesBlock;
	replayState.bindHeaderExternsToLibc = cache.targetMode == creek.emit_state.EmitMode.executable;
	replayState.hasLibcHandle = replayState.bindHeaderExternsToLibc;
	const prefixCopy = fp.string.clone(modName);
	if (prefixCopy.isNull) return false;
	replayState.modulePrefix = cast(fp.string.String) prefixCopy.get;
	if (!creek.emit_state.importHeaderExports(replayState, exports)) return false;

	immutable allowExterns = isSystemHeaderPath(canonicalPath);
	foreach (ref item; fp.dynarray.slice(exports.promotedExports))
		cast(void) emitOnePromotedExport(replayState, modBlock, item, allowExterns);

	// Propagate any externs materialized during Tier 4 replay so user TUs do not duplicate them.
	foreach (ref exportedSym; fp.dynarray.slice(exports.symbols)) {
		if (exportedSym.doirMaterialized) continue;
		const looked = creek.emit_state.lookupSymbol(replayState, fp.string.slice(exportedSym.name));
		if (looked !is null && looked.doirMaterialized)
			exportedSym.doirMaterialized = true;
	}
	return true;
}

private bool emitOnePromotedExport(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, ref const creek.emit_state.PromotedExport item, bool allowExterns) @trusted {
	const name = fp.string.slice(item.name);
	if (item.kind == creek.emit_state.PromotedExportKind.intConstant)
		return emitIntegerExport(state, modBlock, name, item.typeId, item.signedValue, item.isUnsigned);
	if (item.kind == creek.emit_state.PromotedExportKind.floatConstant)
		return emitFloatExport(state, modBlock, name, item.typeId, item.floatValue);
	if (item.kind == creek.emit_state.PromotedExportKind.stringConstant)
		return emitStringExport(state, modBlock, name, fp.string.slice(item.textValue));
	if (item.kind == creek.emit_state.PromotedExportKind.nullPointer)
		return emitNullPointerExport(state, modBlock, name);
	if (item.kind == creek.emit_state.PromotedExportKind.typeAlias)
		return emitTypeAliasExport(state, modBlock, name, item.typeId);
	if (item.kind == creek.emit_state.PromotedExportKind.constCastFn)
		return emitConstCastFunction(state, modBlock, name, item.typeId);
	if (item.kind == creek.emit_state.PromotedExportKind.typeQueryFn)
		return emitTypeQueryFunction(state, modBlock, name, fp.string.slice(item.textValue) == "alignof");
	if (item.kind == creek.emit_state.PromotedExportKind.exprMacroFn) {
		creek.types.TypeId unusedReturn = creek.types.invalidType;
		return emitExprMacroFunction(state, modBlock, name, fp.string.slice(item.textValue), fp.dynarray.size(item.macroParams), unusedReturn);
	}
	if (item.kind == creek.emit_state.PromotedExportKind.runtimeAccessor) {
		creek.types.TypeId unusedReturn = creek.types.invalidType;
		return emitRuntimeAccessorFunction(state, modBlock, name, fp.string.slice(item.textValue), allowExterns, unusedReturn);
	}
	return false;
}


// --- cold promotion & Tier 1-4 macro promotion -------------------------------

private enum StaticInlinePolicy : ubyte {
	textualFallback,
	skipForImport,
}

private creek.preprocess.HeaderPromoteResult buildPromotedHeaderModule(ref HeaderModuleCache cache, const(char)[] canonicalPath, const(char)[] rawText, creek.driver.Dialect dialect, const(creek.syntax.grammar.CreekGrammar)* headerGrammar, ref creek.preprocess.PreprocessResult pre, ecrs.registry.EntityId cstRoot, StaticInlinePolicy staticInlinePolicy = StaticInlinePolicy.textualFallback) @trusted {
	creek.preprocess.HeaderPromoteResult fallback;
	SavedTypeNamespaces savedTypeNs;
	if (!saveTypeNamespaces(*cache.types, savedTypeNs)) return fallback;
	scope(exit) restoreTypeNamespaces(*cache.types, savedTypeNs);

	auto modName = makeModuleNamespaceName(canonicalPath, cache.nextModuleId++);
	if (fp.string.size(modName) == 0) return fallback;
	scope(exit) fp.string.free(modName);

	immutable modNameId = doir.core.strings.intern(*cache.strings, fp.string.slice(modName));
	auto modBlock = doir.core.builders.pushNamespace(cache.rootBlock, modNameId);
	if (modBlock.block == ecrs.registry.invalidEntity) return fallback;

	creek.emit_state.EmitState childState;
	scope(exit) creek.emit_state.free(childState);
	if (!creek.emit_state.initializeEmitState(childState, *cache.store, *cache.strings, *headerGrammar, *cache.types, modBlock, creek.emit_state.EmitMode.headerModule)) {
		discardNamespaceBlock(*cache.store, cache.rootBlock.block, modBlock.block);
		return fallback;
	}
	childState.typesBlock = cache.typesBlock;
	childState.allowHeaderStaticInlineSkip = staticInlinePolicy == StaticInlinePolicy.skipForImport;
	childState.bindHeaderExternsToLibc = cache.targetMode == creek.emit_state.EmitMode.executable;
	childState.hasLibcHandle = childState.bindHeaderExternsToLibc;
	const prefixCopy = fp.string.clone(fp.string.slice(modName));
	if (prefixCopy.isNull) {
		discardNamespaceBlock(*cache.store, cache.rootBlock.block, modBlock.block);
		return fallback;
	}
	childState.modulePrefix = cast(fp.string.String) prefixCopy.get;

	if (!importPromotedHeadersForUnit(childState, pre.unitEntity) || !creek.emit_stmt.emitTranslationUnit(childState, cstRoot)) {
		discardNamespaceBlock(*cache.store, cache.rootBlock.block, modBlock.block);
		++cache.textualFallbacks;
		return fallback;
	}

	// Promote eligible public macros (Tier 1 constants, Tier 2 aliases, Tier 3 pure functions, Tier 4 accessors & type queries).
	fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList;
	immutable promotedCount = promoteHeaderMacros(childState, pre.macros, modBlock, canonicalPath, promotedList, MacroPromoteScope.ownOnly);

	// Persist ECRS components (`PromotedHeader`, `HeaderDoirRoot`, `HeaderMacros`, `HeaderExports`) and write `.bin.doir`.
	const bundle = PromotedHeaderBundle(canonicalPath, rawText, fp.string.slice(modName), dialect, modBlock.block, promotedCount);
	immutable headerEntity = persistPromotedHeaderEntity(cache, bundle, pre, childState, promotedList);
	if (headerEntity == ecrs.registry.invalidEntity) {
		freePromotedList(promotedList);
		discardNamespaceBlock(*cache.store, cache.rootBlock.block, modBlock.block);
		return fallback;
	}
	++cache.cacheMisses;
	return creek.preprocess.HeaderPromoteResult(creek.preprocess.HeaderPromoteOutcome.promoted, headerEntity);
}

private void discardNamespaceBlock(ref ecrs.context.Context store, ecrs.registry.EntityId rootEntity, ecrs.registry.EntityId modEntity) @trusted {
	auto block = ecrs.context.findForWriting!(doir.core.components.ast.Block)(store, rootEntity);
	if (block !is null) {
		foreach (index, entry; fp.dynarray.slice(block.related)) {
			if (entry == modEntity) {
				fp.dynarray.removeAt(block.related, index);
				break;
			}
		}
	}
	cast(void) ecrs.context.removeEntity(store, modEntity);
}

private enum MacroPromoteScope : ubyte {
	ownOnly,
	includeImported,
}

private size_t promoteHeaderMacros(ref creek.emit_state.EmitState childState, ref creek.preprocess_macro.MacroTable headerMacros, ref doir.core.builders.BlockBuilder modBlock, const(char)[] canonicalPath, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList, MacroPromoteScope scopeKind) @trusted {
	size_t promoted = 0;
	immutable allowExterns = isSystemHeaderPath(canonicalPath);
	foreach (ref entry; fp.dynarray.slice(headerMacros.exportedDelta)) {
		if (entry.action != creek.components.source.MacroAction.define) continue;
		if (scopeKind == MacroPromoteScope.ownOnly && entry.fromImportedHeader) continue;
		const name = fp.string.slice(entry.name);
		if (name.length == 0 || name[0] == '_' || isDoirReservedName(name)) continue;
		// Respect `WF-Unique`: keep existing C declarations when a macro shadows the same name (e.g., `stderr`, `getc`).
		if (creek.emit_state.lookupSymbol(childState, name) !is null) continue;
		if (creek.emit_state.lookupTypedef(childState, name) != creek.types.invalidType) continue;
		if (fp.string.size(entry.body) == 0) continue;

		if (entry.kind == creek.components.source.MacroKind.objectLike) {
			if (promoteObjectLikeMacro(childState, headerMacros, modBlock, name, fp.string.slice(entry.body), allowExterns, promotedList))
				++promoted;
		} else if (entry.kind == creek.components.source.MacroKind.functionLike && entry.variadic == creek.components.source.MacroVariadic.fixed) {
			if (promoteFunctionLikeMacro(childState, headerMacros, modBlock, name, entry, promotedList))
				++promoted;
		}
	}
	return promoted;
}

private bool promoteObjectLikeMacro(ref creek.emit_state.EmitState childState, ref creek.preprocess_macro.MacroTable headerMacros, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] rawBody, bool allowExterns, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) @trusted {
	fp.string.String expanded;
	scope(exit) fp.string.free(expanded);
	if (!creek.preprocess_macro.expandText(headerMacros, rawBody, expanded)) return false;
	const expandedSlice = fp.string.slice(expanded);
	if (expandedSlice.length == 0) return false;

	if (tryPromoteTierOneConstant(childState, modBlock, name, expandedSlice, promotedList)) return true;
	if (tryPromoteTierTwoTypeAlias(childState, modBlock, name, expandedSlice, promotedList)) return true;
	return tryPromoteTierFourAccessor(childState, modBlock, name, expandedSlice, allowExterns, promotedList);
}

private bool promoteFunctionLikeMacro(ref creek.emit_state.EmitState childState, ref creek.preprocess_macro.MacroTable headerMacros, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, ref const creek.components.source.MacroDefinition entry, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) @trusted {
	const parameters = fp.dynarray.slice(entry.parameters);
	if (parameters.length == 0 || parameters.length > 4) return false;
	const rawBody = fp.string.slice(entry.body);
	if (parameters.length == 1) {
		const singleParam = fp.string.slice(parameters[0]);
		if (tryPromoteTierFourTypeQuery(childState, modBlock, name, singleParam, rawBody, promotedList))
			return true;
		if (tryPromoteTierThreeConstCast(childState, modBlock, name, singleParam, rawBody, promotedList))
			return true;
	}
	return tryPromoteTierThreeExprMacro(childState, headerMacros, modBlock, name, parameters, rawBody, promotedList);
}


// --- Tier 1 & Tier 2 promotion -----------------------------------------------

private bool tryPromoteTierOneConstant(ref creek.emit_state.EmitState childState, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] expandedExpr, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) @trusted {
	const parsed = creek.syntax.grammar.parseInto(*childState.grammar, *childState.store, expandedExpr, creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!parsed.ok) return false;
	immutable savedRoot = childState.cstRoot;
	childState.cstRoot = parsed.root;
	scope(exit) childState.cstRoot = savedRoot;

	auto folded = creek.emit_types.evaluateConstantExpr(childState, parsed.root);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.invalid) return false;

	bool emitted = false;
	creek.emit_state.PromotedExportKind exportKind = creek.emit_state.PromotedExportKind.intConstant;
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		emitted = emitIntegerExport(childState, modBlock, name, folded.typeId, folded.signedValue, folded.isUnsigned);
		exportKind = creek.emit_state.PromotedExportKind.intConstant;
	} else if (folded.kind == creek.emit_types.ConstantKind.floating) {
		emitted = emitFloatExport(childState, modBlock, name, folded.typeId, folded.floatValue);
		exportKind = creek.emit_state.PromotedExportKind.floatConstant;
	} else if (folded.kind == creek.emit_types.ConstantKind.stringBytes) {
		emitted = emitStringExport(childState, modBlock, name, fp.string.slice(folded.textValue));
		exportKind = creek.emit_state.PromotedExportKind.stringConstant;
	} else if (folded.kind == creek.emit_types.ConstantKind.nullPointer) {
		emitted = emitNullPointerExport(childState, modBlock, name);
		exportKind = creek.emit_state.PromotedExportKind.nullPointer;
	}
	if (!emitted) return false;

	if (folded.kind == creek.emit_types.ConstantKind.integer)
		registerPromotedConstantSymbol(childState, name, folded.typeId, folded.signedValue, folded.isUnsigned);
	cast(void) appendPromotedExport(promotedList, exportKind, name, folded.kind == creek.emit_types.ConstantKind.stringBytes ? fp.string.slice(folded.textValue) : "", folded.typeId, folded.signedValue, folded.floatValue, folded.isUnsigned, 0);
	return true;
}

private void registerPromotedConstantSymbol(ref creek.emit_state.EmitState childState, const(char)[] name, creek.types.TypeId typeId, long signedValue, bool isUnsigned) {
	creek.emit_state.SymbolEntry sym;
	const nameCopy = fp.string.clone(name);
	const qualCopy = fp.string.joined(fp.string.slice(childState.modulePrefix), ".", name);
	if (!nameCopy.isNull && !qualCopy.isNull) {
		sym.name = cast(fp.string.String) nameCopy.get;
		sym.doirName = cast(fp.string.String) qualCopy.get;
		sym.typeId = typeId;
		sym.kind = creek.emit_state.SymbolKind.comptimeConstant;
		sym.moduleBlock = childState.rootBlock.block;
		sym.constantValue = signedValue;
		sym.isUnsignedConstant = isUnsigned;
		sym.doirMaterialized = true;
		cast(void) creek.emit_state.registerSymbol(childState, sym);
	} else {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!qualCopy.isNull) { auto owned = cast(fp.string.String) qualCopy.get; fp.string.free(owned); }
	}
}

private bool emitIntegerExport(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, creek.types.TypeId typeId, long signedValue, bool isUnsigned) {
	immutable nameId = doir.core.strings.intern(*state.strings, name);
	immutable doirType = creek.types.ensureDoirType(*state.types, typeId, state.typesBlock, *state.strings);
	if (doirType == doir.core.strings.refused) return false;
	immutable isNeg = !isUnsigned && signedValue < 0;
	immutable magnitude = isNeg ? (0UL - cast(ulong) signedValue) : cast(ulong) signedValue;
	immutable constVal = isNeg ? doir.core.components.ast.negativeIntegerConstant(magnitude) : doir.core.components.ast.integerConstant(magnitude);
	immutable emitted = doir.core.builders.pushConstant(modBlock, nameId, doirType, constVal);
	return emitted != ecrs.registry.invalidEntity && doir.core.builders.addFlags(*state.store, emitted, doir.core.components.ast.Flags.Export);
}

private bool emitFloatExport(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, creek.types.TypeId typeId, double floatValue) {
	immutable nameId = doir.core.strings.intern(*state.strings, name);
	immutable doirType = creek.types.ensureDoirType(*state.types, typeId, state.typesBlock, *state.strings);
	if (doirType == doir.core.strings.refused) return false;
	immutable emitted = doir.core.builders.pushConstant(modBlock, nameId, doirType, doir.core.components.ast.floatConstant(floatValue));
	return emitted != ecrs.registry.invalidEntity && doir.core.builders.addFlags(*state.store, emitted, doir.core.components.ast.Flags.Export);
}

private bool emitStringExport(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] bytesText) {
	immutable nameId = doir.core.strings.intern(*state.strings, name);
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable bytesId = doir.core.strings.intern(*state.strings, bytesText);
	immutable emitted = doir.core.builders.pushConstant(modBlock, nameId, cstrType, doir.core.components.ast.bytesConstant(bytesId));
	return emitted != ecrs.registry.invalidEntity && doir.core.builders.addFlags(*state.store, emitted, doir.core.components.ast.Flags.Export);
}

private bool emitNullPointerExport(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name) {
	immutable nameId = doir.core.strings.intern(*state.strings, name);
	immutable bytePtrType = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable nullCallee = doir.core.strings.intern(*state.strings, "std.pointers.null");
	immutable doir.core.strings.StringId[0] emptyArgs;
	immutable emitted = doir.core.builders.pushCall(modBlock, nameId, bytePtrType, nullCallee, emptyArgs[]);
	return emitted != ecrs.registry.invalidEntity && doir.core.builders.addFlags(*state.store, emitted, doir.core.components.ast.Flags.Export);
}

private bool tryPromoteTierTwoTypeAlias(ref creek.emit_state.EmitState childState, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] expandedType, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) @trusted {
	const parsed = creek.syntax.grammar.parseInto(*childState.grammar, *childState.store, expandedType, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
	if (!parsed.ok) return false;
	immutable savedRoot = childState.cstRoot;
	childState.cstRoot = parsed.root;
	scope(exit) childState.cstRoot = savedRoot;

	immutable tnNode = creek.emit_types.findDirectChild(childState, parsed.root, childState.grammar.rules.typeName);
	immutable resolvedType = creek.emit_types.resolveTypeName(childState, tnNode);
	if (resolvedType == creek.types.invalidType) return false;
	if (!emitTypeAliasExport(childState, modBlock, name, resolvedType)) return false;
	cast(void) creek.emit_state.registerTypedef(childState, name, resolvedType);
	cast(void) appendPromotedExport(promotedList, creek.emit_state.PromotedExportKind.typeAlias, name, "", resolvedType, 0, 0.0, false, 0);
	return true;
}

private bool emitTypeAliasExport(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, creek.types.TypeId targetType) {
	immutable targetDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	if (targetDoir == doir.core.strings.refused) return false;
	immutable nameId = doir.core.strings.intern(*state.strings, name);
	immutable aliasEntity = doir.core.builders.pushAlias(modBlock, nameId, targetDoir);
	return aliasEntity != ecrs.registry.invalidEntity && doir.core.builders.addFlags(*state.store, aliasEntity, doir.core.components.ast.Flags.Export);
}


// --- Tier 3 & Tier 4 promotion -----------------------------------------------

private bool tryPromoteTierThreeConstCast(ref creek.emit_state.EmitState childState, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] paramName, const(char)[] rawBody, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) {
	immutable targetType = detectConstCastType(*childState.types, name, paramName, rawBody);
	if (targetType == creek.types.invalidType) return false;
	if (!emitConstCastFunction(childState, modBlock, name, targetType)) return false;
	cast(void) appendPromotedExport(promotedList, creek.emit_state.PromotedExportKind.constCastFn, name, "", targetType, 0, 0.0, false, 1);
	return true;
}

private creek.types.TypeId detectConstCastType(ref const creek.types.TypeTable types, const(char)[] macroName, const(char)[] paramName, const(char)[] rawBody) {
	const trimmed = stripOuterParens(rawBody);
	if (trimmed == paramName) {
		if (macroName == "INT8_C" || macroName == "INT16_C" || macroName == "INT32_C" || macroName == "UINT8_C" || macroName == "UINT16_C")
			return creek.types.builtinType(types, creek.types.TypeKind.int_);
		return creek.types.invalidType;
	}
	if (!fp.string.startsWith(trimmed, paramName)) return creek.types.invalidType;
	size_t cursor = paramName.length;
	while (cursor < trimmed.length && (trimmed[cursor] == ' ' || trimmed[cursor] == '\t')) ++cursor;
	if (cursor + 2 > trimmed.length || trimmed[cursor] != '#' || trimmed[cursor + 1] != '#')
		return creek.types.invalidType;
	cursor += 2;
	while (cursor < trimmed.length && (trimmed[cursor] == ' ' || trimmed[cursor] == '\t')) ++cursor;
	const suffix = trimmed[cursor .. $];
	if (suffix == "U" || suffix == "u") return creek.types.builtinType(types, creek.types.TypeKind.uint_);
	if (suffix == "L" || suffix == "l") return creek.types.builtinType(types, creek.types.TypeKind.long_);
	if (suffix == "UL" || suffix == "LU" || suffix == "ul" || suffix == "lu") return creek.types.builtinType(types, creek.types.TypeKind.ulong_);
	if (suffix == "LL" || suffix == "ll") return creek.types.builtinType(types, creek.types.TypeKind.llong);
	if (suffix == "ULL" || suffix == "LLU" || suffix == "ull" || suffix == "llu") return creek.types.builtinType(types, creek.types.TypeKind.ullong);
	return creek.types.invalidType;
}

private bool emitConstCastFunction(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, creek.types.TypeId targetType) {
	immutable doirType = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	if (doirType == doir.core.strings.refused) return false;
	immutable fnTypeName = creek.emit_state.freshName(state, "_c_pm_t_");
	immutable typeKeyword = doir.core.strings.intern(*state.strings, "type");
	immutable fnTypeEntity = doir.core.builders.pushFunctionType(modBlock, fnTypeName, typeKeyword);
	if (fnTypeEntity == ecrs.registry.invalidEntity) return false;
	immutable paramId = doir.core.strings.intern(*state.strings, "_p0");
	if (doir.core.builders.pushParameter(*state.store, fnTypeEntity, paramId, doirType) == ecrs.registry.invalidEntity) return false;
	if (!doir.core.builders.setReturnType(*state.store, fnTypeEntity, doirType)) return false;

	immutable inlineCallee = doir.core.strings.intern(*state.strings, "std.functions.always_inline");
	immutable doir.core.strings.StringId[1] inlineArgs = [fnTypeName];
	if (doir.core.builders.pushCall(modBlock, doir.core.strings.unnamed, typeKeyword, inlineCallee, inlineArgs[]) == ecrs.registry.invalidEntity)
		return false;

	immutable nameId = doir.core.strings.intern(*state.strings, name);
	auto fnBlock = doir.core.builders.pushBlock(modBlock, nameId, fnTypeName);
	if (fnBlock.block == ecrs.registry.invalidEntity) return false;
	if (!doir.core.builders.addFlags(*state.store, fnBlock.block, doir.core.components.ast.Flags.Export)) return false;
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable returnCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable doir.core.strings.StringId[1] returnArgs = [paramId];
	return doir.core.builders.pushCall(fnBlock, doir.core.strings.unnamed, deduced, returnCallee, returnArgs[]) != ecrs.registry.invalidEntity;
}

private bool tryPromoteTierFourTypeQuery(ref creek.emit_state.EmitState childState, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] paramName, const(char)[] rawBody, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) {
	const trimmed = stripOuterParens(rawBody);
	const(char)[] rest;
	bool isAlign = false;
	if (fp.string.startsWith(trimmed, "sizeof")) {
		rest = trimmed["sizeof".length .. $];
	} else if (fp.string.startsWith(trimmed, "alignof")) {
		rest = trimmed["alignof".length .. $];
		isAlign = true;
	} else if (fp.string.startsWith(trimmed, "_Alignof")) {
		rest = trimmed["_Alignof".length .. $];
		isAlign = true;
	} else if (fp.string.startsWith(trimmed, "__alignof__")) {
		rest = trimmed["__alignof__".length .. $];
		isAlign = true;
	} else {
		return false;
	}
	const argText = stripWhitespace(rest);
	if (argText.length < 2 || argText[0] != '(' || argText[$ - 1] != ')') return false;
	if (stripOuterParens(argText) != paramName) return false;

	if (!emitTypeQueryFunction(childState, modBlock, name, isAlign)) return false;
	immutable sizeType = creek.types.builtinType(*childState.types, creek.types.TypeKind.ulong_);
	cast(void) appendPromotedExport(promotedList, creek.emit_state.PromotedExportKind.typeQueryFn, name, isAlign ? "alignof" : "sizeof", sizeType, 0, 0.0, true, 1);
	return true;
}

private bool emitTypeQueryFunction(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, bool isAlign) {
	immutable fnTypeName = creek.emit_state.freshName(state, "_c_pm_t_");
	immutable typeKeyword = doir.core.strings.intern(*state.strings, "type");
	immutable sizeDoir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	immutable fnTypeEntity = doir.core.builders.pushFunctionType(modBlock, fnTypeName, typeKeyword);
	if (fnTypeEntity == ecrs.registry.invalidEntity) return false;
	immutable paramId = doir.core.strings.intern(*state.strings, "T");
	if (doir.core.builders.pushParameter(*state.store, fnTypeEntity, paramId, typeKeyword) == ecrs.registry.invalidEntity) return false;
	if (!doir.core.builders.setReturnType(*state.store, fnTypeEntity, sizeDoir)) return false;

	immutable comptimeCallee = doir.core.strings.intern(*state.strings, "std.types.always_comptime");
	immutable doir.core.strings.StringId[1] modArgs = [fnTypeName];
	if (doir.core.builders.pushCall(modBlock, doir.core.strings.unnamed, typeKeyword, comptimeCallee, modArgs[]) == ecrs.registry.invalidEntity)
		return false;

	immutable nameId = doir.core.strings.intern(*state.strings, name);
	auto fnBlock = doir.core.builders.pushBlock(modBlock, nameId, fnTypeName);
	if (fnBlock.block == ecrs.registry.invalidEntity) return false;
	if (!doir.core.builders.addFlags(*state.store, fnBlock.block, doir.core.components.ast.Flags.Export)) return false;

	immutable resultId = doir.core.strings.intern(*state.strings, "_bytes");
	immutable opCallee = doir.core.strings.intern(*state.strings, isAlign ? "creek.ops.alignof_bytes" : "creek.ops.sizeof_bytes");
	immutable doir.core.strings.StringId[1] opArgs = [paramId];
	if (doir.core.builders.pushCall(fnBlock, resultId, sizeDoir, opCallee, opArgs[]) == ecrs.registry.invalidEntity) return false;
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable returnCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable doir.core.strings.StringId[1] returnArgs = [resultId];
	return doir.core.builders.pushCall(fnBlock, doir.core.strings.unnamed, deduced, returnCallee, returnArgs[]) != ecrs.registry.invalidEntity;
}

private bool tryPromoteTierThreeExprMacro(ref creek.emit_state.EmitState childState, ref creek.preprocess_macro.MacroTable headerMacros, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(fp.string.String)[] parameters, const(char)[] rawBody, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) @trusted {
	if (hasDisqualifyingMacroToken(rawBody)) return false;
	fp.string.String substituted;
	scope(exit) fp.string.free(substituted);
	if (!substituteMacroParameters(rawBody, parameters, substituted)) return false;

	fp.string.String expanded;
	scope(exit) fp.string.free(expanded);
	if (!creek.preprocess_macro.expandText(headerMacros, fp.string.slice(substituted), expanded)) return false;
	const expandedSlice = fp.string.slice(expanded);
	if (expandedSlice.length == 0 || hasDisqualifyingMacroToken(expandedSlice)) return false;

	creek.types.TypeId returnType = creek.types.invalidType;
	if (!emitExprMacroFunction(childState, modBlock, name, expandedSlice, parameters.length, returnType))
		return false;
	cast(void) appendPromotedExport(promotedList, creek.emit_state.PromotedExportKind.exprMacroFn, name, expandedSlice, returnType, 0, 0.0, false, parameters.length);
	return true;
}

private bool emitExprMacroFunction(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] expandedExpr, size_t paramCount, ref creek.types.TypeId returnTypeOut) @trusted {
	const parsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, expandedExpr, creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!parsed.ok) return false;

	auto tempBody = doir.core.builders.createRoot(*state.store);
	if (tempBody.block == ecrs.registry.invalidEntity) return false;
	immutable savedRootCount = blockChildCount(*state.store, modBlock.block);
	auto savedState = saveSpeculativeState(state, tempBody, parsed.root, true);
	scope(exit) restoreSpeculativeState(state, savedState);

	if (!creek.emit_state.pushScope(state)) {
		cast(void) ecrs.context.removeEntity(*state.store, tempBody.block);
		return false;
	}
	scope(exit) creek.emit_state.popScope(state);

	immutable longType = creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
	if (!bindSpeculativeLongParams(state, paramCount, longType)) {
		discardSpeculativeWork(*state.store, modBlock.block, savedRootCount, tempBody.block);
		return false;
	}
	immutable lowered = creek.emit_expr.emitRvalue(state, parsed.root);
	if (!lowered.valid || lowered.isVoid || lowered.typeId == creek.types.invalidType
		|| creek.types.typeOf(*state.types, lowered.typeId).kind == creek.types.TypeKind.function_ || state.failed) {
		discardSpeculativeWork(*state.store, modBlock.block, savedRootCount, tempBody.block);
		return false;
	}
	returnTypeOut = lowered.typeId;
	if (!commitSpeculativeFunction(state, modBlock, tempBody, name, paramCount, longType, lowered.typeId, lowered.doirName)) {
		discardSpeculativeWork(*state.store, modBlock.block, savedRootCount, tempBody.block);
		return false;
	}
	return true;
}

private bool tryPromoteTierFourAccessor(ref creek.emit_state.EmitState childState, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] expandedExpr, bool allowExterns, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) @trusted {
	if (hasDisqualifyingMacroToken(expandedExpr)) return false;
	creek.types.TypeId returnType = creek.types.invalidType;
	if (!emitRuntimeAccessorFunction(childState, modBlock, name, expandedExpr, allowExterns, returnType))
		return false;
	cast(void) appendPromotedExport(promotedList, creek.emit_state.PromotedExportKind.runtimeAccessor, name, expandedExpr, returnType, 0, 0.0, false, 0);
	return true;
}

private bool emitRuntimeAccessorFunction(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] expandedExpr, bool allowExterns, ref creek.types.TypeId returnTypeOut) @trusted {
	const parsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, expandedExpr, creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!parsed.ok) return false;

	auto tempBody = doir.core.builders.createRoot(*state.store);
	if (tempBody.block == ecrs.registry.invalidEntity) return false;
	immutable savedRootCount = blockChildCount(*state.store, modBlock.block);
	fp.dynarray.DynamicArray!ubyte savedMaterialized;
	scope(exit) fp.dynarray.free(savedMaterialized);
	snapshotMaterializedFlags(state, savedMaterialized);

	auto savedState = saveSpeculativeState(state, tempBody, parsed.root, !allowExterns);
	scope(exit) restoreSpeculativeState(state, savedState);

	immutable lowered = creek.emit_expr.emitExpression(state, parsed.root);
	if (!lowered.valid || lowered.isVoid || lowered.typeId == creek.types.invalidType || lowered.isBitfield
		|| creek.types.typeOf(*state.types, lowered.typeId).kind == creek.types.TypeKind.function_ || state.failed) {
		restoreMaterializedFlags(state, fp.dynarray.slice(savedMaterialized));
		discardSpeculativeWork(*state.store, modBlock.block, savedRootCount, tempBody.block);
		return false;
	}
	immutable resultType = lowered.isLvalue
		? creek.types.makePointer(*state.types, lowered.typeId)
		: lowered.typeId;
	if (resultType == creek.types.invalidType) {
		restoreMaterializedFlags(state, fp.dynarray.slice(savedMaterialized));
		discardSpeculativeWork(*state.store, modBlock.block, savedRootCount, tempBody.block);
		return false;
	}
	returnTypeOut = resultType;
	if (!commitSpeculativeFunction(state, modBlock, tempBody, name, 0, creek.types.invalidType, resultType, lowered.doirName)) {
		restoreMaterializedFlags(state, fp.dynarray.slice(savedMaterialized));
		discardSpeculativeWork(*state.store, modBlock.block, savedRootCount, tempBody.block);
		return false;
	}
	return true;
}


// --- speculative lowering & AST helpers --------------------------------------

private struct SpeculativeSnapshot {
	ecrs.registry.EntityId activeBlock = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId cstRoot = ecrs.registry.invalidEntity;
	fp.string.String errorMessage;
	bool inFunction = false;
	bool blockTerminated = false;
	bool failed = false;
	bool unresolvedType = false;
	bool forbidExternMaterialization = false;
}

private SpeculativeSnapshot saveSpeculativeState(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder tempBody, ecrs.registry.EntityId parsedRoot, bool forbidExterns) {
	SpeculativeSnapshot snapshot;
	snapshot.activeBlock = state.activeBlock.block;
	snapshot.cstRoot = state.cstRoot;
	snapshot.errorMessage = state.errorMessage;
	snapshot.inFunction = state.inFunction;
	snapshot.blockTerminated = state.blockTerminated;
	snapshot.failed = state.failed;
	snapshot.unresolvedType = state.unresolvedType;
	snapshot.forbidExternMaterialization = state.forbidExternMaterialization;

	state.activeBlock = tempBody;
	state.cstRoot = parsedRoot;
	state.errorMessage = fp.string.String.init;
	state.inFunction = true;
	state.blockTerminated = false;
	state.failed = false;
	state.unresolvedType = false;
	state.forbidExternMaterialization = forbidExterns;
	return snapshot;
}

private void restoreSpeculativeState(ref creek.emit_state.EmitState state, SpeculativeSnapshot snapshot) {
	fp.string.free(state.errorMessage);
	state.activeBlock.block = snapshot.activeBlock;
	state.cstRoot = snapshot.cstRoot;
	state.errorMessage = snapshot.errorMessage;
	state.inFunction = snapshot.inFunction;
	state.blockTerminated = snapshot.blockTerminated;
	state.failed = snapshot.failed;
	state.unresolvedType = snapshot.unresolvedType;
	state.forbidExternMaterialization = snapshot.forbidExternMaterialization;
}

private bool bindSpeculativeLongParams(ref creek.emit_state.EmitState state, size_t paramCount, creek.types.TypeId longType) {
	immutable ptrType = creek.types.makePointer(*state.types, longType);
	immutable longDoir = creek.types.ensureDoirType(*state.types, longType, state.typesBlock, *state.strings);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (longDoir == doir.core.strings.refused || ptrDoir == doir.core.strings.refused) return false;

	foreach (index; 0 .. paramCount) {
		fp.string.String paramName;
		scope(exit) fp.string.free(paramName);
		fp.string.String placeholderName;
		scope(exit) fp.string.free(placeholderName);
		if (!fp.string.concatenate(paramName, "_p") || !fp.string.numbers.appendUnsigned(paramName, index)) return false;
		if (!fp.string.concatenate(placeholderName, "_pm_") || !fp.string.numbers.appendUnsigned(placeholderName, index)) return false;

		immutable slotId = creek.emit_state.freshName(state, "_s_");
		immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
		immutable doir.core.strings.StringId[1] allocArgs = [longDoir];
		if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity)
			return false;
		immutable paramId = doir.core.strings.intern(*state.strings, fp.string.slice(paramName));
		immutable storeCallee = doir.core.strings.intern(*state.strings, "std.pointers.store");
		immutable doir.core.strings.StringId[2] storeArgs = [slotId, paramId];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, longDoir, storeCallee, storeArgs[]) == ecrs.registry.invalidEntity)
			return false;

		creek.emit_state.SymbolEntry sym;
		const cCopy = fp.string.clone(fp.string.slice(placeholderName));
		const dCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
		if (cCopy.isNull || dCopy.isNull) {
			if (!cCopy.isNull) { auto owned = cast(fp.string.String) cCopy.get; fp.string.free(owned); }
			if (!dCopy.isNull) { auto owned = cast(fp.string.String) dCopy.get; fp.string.free(owned); }
			return false;
		}
		sym.name = cast(fp.string.String) cCopy.get;
		sym.doirName = cast(fp.string.String) dCopy.get;
		sym.typeId = longType;
		sym.kind = creek.emit_state.SymbolKind.localSlot;
		if (creek.emit_state.registerSymbol(state, sym) is null) return false;
	}
	return true;
}

private bool commitSpeculativeFunction(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder modBlock, ref doir.core.builders.BlockBuilder tempBody, const(char)[] name, size_t paramCount, creek.types.TypeId paramType, creek.types.TypeId returnType, doir.core.strings.StringId returnValueName) @trusted {
	immutable returnDoir = creek.types.ensureDoirType(*state.types, returnType, state.typesBlock, *state.strings);
	if (returnDoir == doir.core.strings.refused) return false;
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable returnCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable doir.core.strings.StringId[1] returnArgs = [returnValueName];
	if (doir.core.builders.pushCall(tempBody, doir.core.strings.unnamed, deduced, returnCallee, returnArgs[]) == ecrs.registry.invalidEntity)
		return false;

	immutable fnTypeName = creek.emit_state.freshName(state, "_c_pm_t_");
	immutable typeKeyword = doir.core.strings.intern(*state.strings, "type");
	immutable fnTypeEntity = doir.core.builders.pushFunctionType(modBlock, fnTypeName, typeKeyword);
	if (fnTypeEntity == ecrs.registry.invalidEntity) return false;
	immutable paramDoir = paramCount > 0 ? creek.types.ensureDoirType(*state.types, paramType, state.typesBlock, *state.strings) : doir.core.strings.unnamed;
	foreach (index; 0 .. paramCount) {
		fp.string.String paramName;
		scope(exit) fp.string.free(paramName);
		if (!fp.string.concatenate(paramName, "_p") || !fp.string.numbers.appendUnsigned(paramName, index)) return false;
		immutable paramId = doir.core.strings.intern(*state.strings, fp.string.slice(paramName));
		if (doir.core.builders.pushParameter(*state.store, fnTypeEntity, paramId, paramDoir) == ecrs.registry.invalidEntity)
			return false;
	}
	if (!doir.core.builders.setReturnType(*state.store, fnTypeEntity, returnDoir)) return false;
	immutable inlineCallee = doir.core.strings.intern(*state.strings, "std.functions.always_inline");
	immutable doir.core.strings.StringId[1] inlineArgs = [fnTypeName];
	if (doir.core.builders.pushCall(modBlock, doir.core.strings.unnamed, typeKeyword, inlineCallee, inlineArgs[]) == ecrs.registry.invalidEntity)
		return false;

	immutable nameId = doir.core.strings.intern(*state.strings, name);
	auto fnBlock = doir.core.builders.pushBlock(modBlock, nameId, fnTypeName);
	if (fnBlock.block == ecrs.registry.invalidEntity) return false;
	if (!doir.core.builders.addFlags(*state.store, fnBlock.block, doir.core.components.ast.Flags.Export)) return false;
	return moveBlockChildren(*state.store, tempBody.block, fnBlock.block);
}

private bool moveBlockChildren(ref ecrs.context.Context store, ecrs.registry.EntityId sourceBlock, ecrs.registry.EntityId destBlock) @trusted {
	const source = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, sourceBlock);
	if (source is null) return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) children;
	scope(exit) fp.dynarray.free(children);
	foreach (child; fp.dynarray.slice(source.related))
		if (!fp.dynarray.pushBack(children, child)) return false;
	foreach (child; fp.dynarray.slice(children)) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, child, doir.core.components.ast.Parent([destBlock])))
			return false;
		if (!fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, destBlock).related, child))
			return false;
	}
	cast(void) ecrs.context.removeEntity(store, sourceBlock);
	return true;
}

private size_t blockChildCount(ref const ecrs.context.Context store, ecrs.registry.EntityId blockEntity) @trusted {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	return block is null ? 0 : fp.dynarray.size(block.related);
}

private void discardSpeculativeWork(ref ecrs.context.Context store, ecrs.registry.EntityId modEntity, size_t savedRootCount, ecrs.registry.EntityId tempBody) @trusted {
	auto block = ecrs.context.findForWriting!(doir.core.components.ast.Block)(store, modEntity);
	if (block !is null) {
		while (fp.dynarray.size(block.related) > savedRootCount) {
			immutable tailIndex = fp.dynarray.size(block.related) - 1;
			immutable tailEntity = block.related[tailIndex];
			fp.dynarray.removeAt(block.related, tailIndex);
			cast(void) ecrs.context.removeEntity(store, tailEntity);
		}
	}
	cast(void) ecrs.context.removeEntity(store, tempBody);
}

private void snapshotMaterializedFlags(ref const creek.emit_state.EmitState state, ref fp.dynarray.DynamicArray!ubyte output) {
	if (fp.dynarray.size(state.scopes) == 0) return;
	foreach (ref sym; fp.dynarray.slice(state.scopes[0].symbols))
		cast(void) fp.dynarray.pushBack(output, cast(ubyte) (sym.doirMaterialized ? 1 : 0));
}

private void restoreMaterializedFlags(ref creek.emit_state.EmitState state, const(ubyte)[] snapshot) {
	if (fp.dynarray.size(state.scopes) == 0) return;
	auto symbols = fp.dynarray.slice(state.scopes[0].symbols);
	foreach (index; 0 .. snapshot.length) {
		if (index >= symbols.length) break;
		symbols[index].doirMaterialized = snapshot[index] != 0;
	}
}


// --- lexical & persistence helpers -------------------------------------------

private bool substituteMacroParameters(const(char)[] bodyText, const(fp.string.String)[] parameters, ref fp.string.String output) {
	size_t cursor = 0;
	while (cursor < bodyText.length) {
		immutable byteChar = bodyText[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			immutable start = cursor++;
			while (cursor < bodyText.length && bodyText[cursor] != byteChar) {
				if (bodyText[cursor] == '\\' && cursor + 1 < bodyText.length) ++cursor;
				++cursor;
			}
			if (cursor < bodyText.length) ++cursor;
			if (!fp.string.concatenate(output, bodyText[start .. cursor])) return false;
			continue;
		}
		if (fp.string.ascii.isLetter(byteChar) || byteChar == '_') {
			immutable start = cursor++;
			while (cursor < bodyText.length && (fp.string.ascii.isLetter(bodyText[cursor]) || fp.string.ascii.isDigit(bodyText[cursor]) || bodyText[cursor] == '_'))
				++cursor;
			const ident = bodyText[start .. cursor];
			size_t matched = fp.pointer.notFound;
			foreach (index, ref paramName; parameters) {
				if (fp.string.slice(paramName) == ident) {
					matched = index;
					break;
				}
			}
			if (matched != fp.pointer.notFound) {
				if (!fp.string.concatenate(output, "_pm_") || !fp.string.numbers.appendUnsigned(output, matched))
					return false;
			} else if (!fp.string.concatenate(output, ident)) {
				return false;
			}
			continue;
		}
		immutable char[1] single = [byteChar];
		if (!fp.string.concatenate(output, single[])) return false;
		++cursor;
	}
	return true;
}

private bool hasDisqualifyingMacroToken(const(char)[] text) @safe {
	size_t cursor = 0;
	while (cursor < text.length) {
		immutable byteChar = text[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			++cursor;
			while (cursor < text.length && text[cursor] != byteChar) {
				if (text[cursor] == '\\' && cursor + 1 < text.length) ++cursor;
				++cursor;
			}
			if (cursor < text.length) ++cursor;
			continue;
		}
		if (byteChar == '#' || byteChar == '{' || byteChar == '}' || byteChar == ';') return true;
		if ((byteChar == '+' && cursor + 1 < text.length && text[cursor + 1] == '+')
			|| (byteChar == '-' && cursor + 1 < text.length && text[cursor + 1] == '-'))
			return true;
		if (byteChar == '=') {
			immutable prevChar = cursor > 0 ? text[cursor - 1] : '\0';
			immutable nextChar = cursor + 1 < text.length ? text[cursor + 1] : '\0';
			if (nextChar != '=' && prevChar != '=' && prevChar != '!' && prevChar != '<' && prevChar != '>')
				return true;
		}
		++cursor;
	}
	return false;
}

private const(char)[] stripWhitespace(const(char)[] text) @safe {
	size_t start = 0;
	while (start < text.length && (text[start] == ' ' || text[start] == '\t' || text[start] == '\r' || text[start] == '\n')) ++start;
	size_t finish = text.length;
	while (finish > start && (text[finish - 1] == ' ' || text[finish - 1] == '\t' || text[finish - 1] == '\r' || text[finish - 1] == '\n')) --finish;
	return text[start .. finish];
}

private const(char)[] stripOuterParens(const(char)[] text) @safe {
	const(char)[] current = stripWhitespace(text);
	while (current.length >= 2 && current[0] == '(' && current[$ - 1] == ')') {
		int depth = 0;
		bool wrapsWhole = true;
		foreach (index, byteChar; current) {
			if (byteChar == '(') ++depth;
			else if (byteChar == ')') {
				--depth;
				if (depth == 0 && index + 1 < current.length) {
					wrapsWhole = false;
					break;
				}
			}
		}
		if (!wrapsWhole || depth != 0) break;
		current = stripWhitespace(current[1 .. $ - 1]);
	}
	return current;
}

private bool isSystemHeaderPath(const(char)[] canonicalPath) @safe {
	return fp.string.startsWith(canonicalPath, "/usr/") || fp.string.startsWith(canonicalPath, "<builtin>/");
}

private bool isDoirReservedName(const(char)[] name) @safe {
	return name == "type" || name == "void" || name == "namespace" || name == "block"
		|| name == "alias" || name == "export" || name == "pack" || name == "deduced"
		|| name == "inline" || name == "flatten" || name == "tail"
		|| name == "std" || name == "compiler" || name == "creek";
}

private bool appendPromotedExport(ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) list, creek.emit_state.PromotedExportKind kind, const(char)[] name, const(char)[] textValue, creek.types.TypeId typeId, long signedValue, double floatValue, bool isUnsigned, size_t paramCount) {
	creek.emit_state.PromotedExport item;
	const nameCopy = fp.string.clone(name);
	if (nameCopy.isNull) return false;
	item.name = cast(fp.string.String) nameCopy.get;
	if (textValue.length > 0) {
		const textCopy = fp.string.clone(textValue);
		if (textCopy.isNull) {
			fp.string.free(item.name);
			return false;
		}
		item.textValue = cast(fp.string.String) textCopy.get;
	}
	foreach (index; 0 .. paramCount) {
		fp.string.String paramName;
		if (!fp.string.concatenate(paramName, "_pm_") || !fp.string.numbers.appendUnsigned(paramName, index)
			|| !fp.dynarray.pushBack(item.macroParams, paramName)) {
			fp.string.free(paramName);
			freeOnePromotedExport(item);
			return false;
		}
	}
	item.typeId = typeId;
	item.signedValue = signedValue;
	item.floatValue = floatValue;
	item.kind = kind;
	item.isUnsigned = isUnsigned;
	if (!fp.dynarray.pushBack(list, item)) {
		freeOnePromotedExport(item);
		return false;
	}
	return true;
}

private void freeOnePromotedExport(ref creek.emit_state.PromotedExport item) {
	fp.string.free(item.name);
	fp.string.free(item.textValue);
	foreach (ref paramName; fp.dynarray.slice(item.macroParams))
		fp.string.free(paramName);
	fp.dynarray.free(item.macroParams);
}

private void freePromotedList(ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) list) {
	foreach (ref item; fp.dynarray.slice(list))
		freeOnePromotedExport(item);
	fp.dynarray.free(list);
}

private bool populatePromotedHeaderMeta(ref creek.components.source.PromotedHeader meta, const(char)[] canonicalPath, const(char)[] modName, creek.driver.Dialect dialect, size_t promotedCount, ref const creek.preprocess.PreprocessResult pre) {
	const pathCopy = fp.string.clone(canonicalPath);
	const modCopy = fp.string.clone(modName);
	if (pathCopy.isNull || modCopy.isNull) {
		if (!pathCopy.isNull) { auto owned = cast(fp.string.String) pathCopy.get; fp.string.free(owned); }
		if (!modCopy.isNull) { auto owned = cast(fp.string.String) modCopy.get; fp.string.free(owned); }
		return false;
	}
	meta.canonicalPath = cast(fp.string.String) pathCopy.get;
	meta.moduleName = cast(fp.string.String) modCopy.get;
	meta.dialect = dialect;
	meta.promotedConstantCount = promotedCount;
	foreach (ref item; fp.dynarray.slice(pre.macros.queriedExternal)) {
		const qName = fp.string.clone(fp.string.slice(item.name));
		const qBody = fp.string.clone(fp.string.slice(item.body));
		if (qName.isNull || qBody.isNull || !fp.dynarray.pushBack(meta.queriedExternalMacros, creek.components.source.QueriedMacro(cast(fp.string.String) qName.get, cast(fp.string.String) qBody.get, item.presence))) {
			if (!qName.isNull) { auto owned = cast(fp.string.String) qName.get; fp.string.free(owned); }
			if (!qBody.isNull) { auto owned = cast(fp.string.String) qBody.get; fp.string.free(owned); }
			return false;
		}
	}
	meta.queriedMacrosHash = creek.components.source.hashQueriedMacros(fp.dynarray.slice(meta.queriedExternalMacros));
	foreach (ref dep; fp.dynarray.slice(pre.includedDeps)) {
		const depCopy = fp.string.clone(fp.string.slice(dep.path));
		if (depCopy.isNull || !fp.dynarray.pushBack(meta.includedDeps, creek.components.source.HeaderDependency(cast(fp.string.String) depCopy.get, dep.contentHash))) {
			if (!depCopy.isNull) { auto owned = cast(fp.string.String) depCopy.get; fp.string.free(owned); }
			return false;
		}
	}
	return true;
}

private struct PromotedHeaderBundle {
	const(char)[] canonicalPath;
	const(char)[] rawText;
	const(char)[] modName;
	creek.driver.Dialect dialect;
	ecrs.registry.EntityId modBlockEntity;
	size_t promotedCount;
}

private ecrs.registry.EntityId persistPromotedHeaderEntity(ref HeaderModuleCache cache, ref const PromotedHeaderBundle bundle, ref const creek.preprocess.PreprocessResult pre, ref const creek.emit_state.EmitState childState, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) promotedList) @trusted {
	creek.components.source.PromotedHeader meta;
	if (!populatePromotedHeaderMeta(meta, bundle.canonicalPath, bundle.modName, bundle.dialect, bundle.promotedCount, pre)) {
		creek.components.source.free(meta);
		return ecrs.registry.invalidEntity;
	}

	creek.components.source.HeaderMacros headerMacros;
	foreach (ref item; fp.dynarray.slice(pre.macros.exportedDelta)) {
		const cloned = creek.components.source.cloneMacro(item);
		if (cloned.isNull || !fp.dynarray.pushBack(headerMacros.entries, cast(creek.components.source.MacroDefinition) cloned.get)) {
			if (!cloned.isNull) { auto owned = cast(creek.components.source.MacroDefinition) cloned.get; creek.components.source.free(owned); }
			creek.components.source.free(headerMacros);
			creek.components.source.free(meta);
			return ecrs.registry.invalidEntity;
		}
	}

	creek.emit_state.HeaderExports exports;
	if (!creek.emit_state.captureFileExports(childState, exports)) {
		creek.emit_state.freeHeaderExports(exports);
		creek.components.source.free(headerMacros);
		creek.components.source.free(meta);
		return ecrs.registry.invalidEntity;
	}
	exports.promotedExports = promotedList;
	promotedList = fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport).init;

	if (fp.string.size(cache.diskCacheDir) > 0) {
		cast(void) creek.header_codec.writeDiskHeaderModule(fp.string.slice(cache.diskCacheDir), meta, creek.header_codec.hashBytes(bundle.rawText), fp.dynarray.slice(pre.includedDeps), headerMacros, exports, *cache.types);
	}

	immutable entity = attachPromotedHeaderComponents(cache, bundle.modBlockEntity, meta, headerMacros, exports);
	if (entity == ecrs.registry.invalidEntity) {
		creek.emit_state.freeHeaderExports(exports);
		creek.components.source.free(headerMacros);
		creek.components.source.free(meta);
		return ecrs.registry.invalidEntity;
	}
	return entity;
}

private ecrs.registry.EntityId attachPromotedHeaderComponents(ref HeaderModuleCache cache, ecrs.registry.EntityId modBlockEntity, ref creek.components.source.PromotedHeader meta, ref creek.components.source.HeaderMacros headerMacros, ref creek.emit_state.HeaderExports exports) @trusted {
	immutable entity = ecrs.context.addEntity(*cache.store);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!ecrs.context.setComponent!(creek.components.source.PromotedHeader)(*cache.store, entity, meta))
		return ecrs.registry.invalidEntity;
	meta = creek.components.source.PromotedHeader.init;
	if (!ecrs.context.setComponent!(creek.components.source.HeaderDoirRoot)(*cache.store, entity, creek.components.source.HeaderDoirRoot([modBlockEntity])))
		return ecrs.registry.invalidEntity;
	if (!ecrs.context.setComponent!(creek.components.source.HeaderMacros)(*cache.store, entity, headerMacros))
		return ecrs.registry.invalidEntity;
	headerMacros = creek.components.source.HeaderMacros.init;
	if (!ecrs.context.setComponent!(creek.emit_state.HeaderExports)(*cache.store, entity, exports))
		return ecrs.registry.invalidEntity;
	exports = creek.emit_state.HeaderExports.init;
	if (!fp.dynarray.pushBack(cache.promotedEntities, entity))
		return ecrs.registry.invalidEntity;
	return entity;
}

private fp.string.String makeModuleNamespaceName(const(char)[] canonicalPath, uint uniqueId) {
	size_t baseStart = canonicalPath.length;
	while (baseStart > 0 && canonicalPath[baseStart - 1] != '/') --baseStart;
	const base = canonicalPath[baseStart .. $];

	fp.string.String name;
	if (!fp.string.concatenate(name, "creek_mod_")) return fp.string.String.init;
	foreach (byteChar; base) {
		immutable char mapped = (fp.string.ascii.isLetter(byteChar) || fp.string.ascii.isDigit(byteChar)) ? byteChar : '_';
		immutable char[1] single = [mapped];
		if (!fp.string.concatenate(name, single[])) {
			fp.string.free(name);
			return fp.string.String.init;
		}
	}
	if (!fp.string.concatenate(name, "_") || !fp.string.numbers.appendUnsigned(name, uniqueId)) {
		fp.string.free(name);
		return fp.string.String.init;
	}
	return name;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Real Linux `<stdio.h>` promotes to a cached DOIR module exporting Tier 1 comptime constants (`EOF`, `SEEK_SET`, `BUFSIZ`) and serves repeated includes from cache.
	auto store = ecrs.context.create();
	scope(exit) {
		creek.emit_state.freeAllHeaderExports(store);
		creek.components.source.freeAllSourceComponents(store);
		ecrs.context.free(store);
	}
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23), "grammar loads");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "types initialize");
	auto root = doir.core.builders.createRoot(store);

	HeaderModuleCache cache;
	scope(exit) free(cache);
	initializeCache(cache, store, strings, grammar, types, root);

	creek.preprocess.PreprocessOptions options;
	options.dialect = creek.driver.Dialect.strictC23;
	options.promoteHook = makePromoteHook(cache);

	auto first = creek.preprocess.preprocessSource(store, "a.c", "#include <stdio.h>\nint x = EOF;\n", options);
	scope(exit) creek.preprocess.free(first);
	assert(first.ok, "first translation unit preprocesses with promoted stdio.h");
	assert(cache.cacheMisses >= 1, "stdio.h promoted into DOIR module");
	assert(!fp.string.contains(first.output, "extern int printf"), "promoted stdio.h emitted no textual C declarations into caller");
	assert(fp.string.contains(first.output, "(-1)"), "HeaderMacros replayed EOF macro");

	// Inspect the promoted stdio.h DOIR module entity for promoted Tier 1 comptime constants.
	bool foundStdioConstants = false;
	foreach (entity; fp.dynarray.slice(cache.promotedEntities)) {
		const meta = ecrs.context.getComponent!(creek.components.source.PromotedHeader)(store, entity);
		if (fp.string.endsWith(meta.canonicalPath, "/stdio.h")) {
			assert(meta.promotedConstantCount >= 4, "stdio.h promoted EOF/SEEK_*/BUFSIZ constants");
			foundStdioConstants = true;
		}
	}
	assert(foundStdioConstants, "found promoted /usr/include/stdio.h DOIR module");

	// A second translation unit including `<stdio.h>` with matching macros hits the cache directly.
	auto second = creek.preprocess.preprocessSource(store, "b.c", "#include <stdio.h>\nint y = SEEK_END;\n", options);
	scope(exit) creek.preprocess.free(second);
	assert(second.ok, "second translation unit preprocesses from cached header module");
	assert(cache.cacheHits >= 1, "second #include <stdio.h> hit promoted header DOIR module cache");
}
