/// Opportunistic in-memory Header-to-DOIR-Module promotion and Tier 1/2 automatic macro promotion (`PP-Headers`, `PP-MacroPromote`).
/// Guarded top-level `#include`s are parsed once into a `creek_mod_*` DOIR namespace inside the shared `ecrs.context.Context`, keyed by `(canonicalPath, dialect, queriedExternalMacros)`, with transparent textual fallback for fragment headers.
module creek.headers;

static import creek.components.source;
static import creek.driver;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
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

/// Session-wide cache of promoted header DOIR modules living inside the shared ECRS store.
/// Release with `scope(exit) free(cache)`.
struct HeaderModuleCache {
	ecrs.context.Context* store = null; /// Shared ECRS context holding CSTs, header metadata, and DOIR IR; borrowed.
	doir.core.strings.Strings* strings = null; /// Shared DOIR string interner; borrowed.
	const(creek.syntax.grammar.CreekGrammar)* grammar = null; /// Compiled `libparse` grammar; borrowed.
	creek.types.TypeTable* types = null; /// Session-wide canonical C23 type table; borrowed.
	doir.core.builders.BlockBuilder rootBlock; /// TU DOIR root block where promoted `creek_mod_*` namespaces mount.
	doir.core.builders.BlockBuilder typesBlock; /// Block receiving canonical `_c_*` type declarations prior to user functions.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) promotedEntities; /// Cached promoted header entities in `store`; owned.
	size_t activeDepth = 0; /// Current recursive header promotion nesting depth.
	uint nextModuleId = 1; /// Monotonic suffix counter ensuring unique DOIR module namespace names.
	size_t cacheHits = 0; /// Number of `#include`s served directly from cached DOIR header modules.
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

/// Releases owned index arrays inside `cache` (ECRS components in `store` are freed via `freeAllSourceComponents` / `freeAllHeaderExports`).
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


// --- helpers -----------------------------------------------------------------

private creek.preprocess.HeaderPromoteResult tryPromoteHeaderCallback(void* userData, ref const creek.preprocess.HeaderPromoteCandidate candidate, ref const creek.preprocess_macro.MacroTable callerMacros, const creek.preprocess.PreprocessOptions callerOptions, ref ecrs.context.Context store) @trusted {
	auto cache = cast(HeaderModuleCache*) userData;
	creek.preprocess.HeaderPromoteResult fallback;
	if (cache is null || cache.activeDepth >= maxHeaderPromotionDepth) return fallback;

	// 1. Check the in-memory cache for a matching `(canonicalPath, dialect, queriedExternalMacros)` module.
	immutable existing = findMatchingCachedHeader(*cache, candidate.canonicalPath, callerOptions.dialect, callerMacros);
	if (existing != ecrs.registry.invalidEntity) {
		++cache.cacheHits;
		return creek.preprocess.HeaderPromoteResult(creek.preprocess.HeaderPromoteOutcome.promoted, existing);
	}

	// 2. Preprocess candidate standalone with demand-tracked external macro recording.
	++cache.activeDepth;
	scope(exit) --cache.activeDepth;

	creek.preprocess.PreprocessOptions childOptions;
	childOptions.includeDirs = callerOptions.includeDirs;
	childOptions.dialect = callerOptions.dialect;
	childOptions.promoteHook = makePromoteHook(*cache);
	childOptions.tracking = creek.preprocess_macro.QueryTracking.recordExternal;
	childOptions.startSearchIndex = candidate.searchIndex;

	auto pre = creek.preprocess.preprocessSource(store, candidate.canonicalPath, candidate.rawText, childOptions, &callerMacros);
	scope(exit) creek.preprocess.free(pre);
	if (!pre.ok) {
		++cache.textualFallbacks;
		return fallback;
	}

	// 3. Parse standalone header into the shared ECRS store via `libparse`.
	const parsed = creek.syntax.grammar.parseInto(*cache.grammar, store, fp.string.slice(pre.output));
	if (!parsed.ok) {
		++cache.textualFallbacks;
		return fallback;
	}

	// 4. Lower standalone header into a fresh `creek_mod_*` DOIR namespace block.
	return buildPromotedHeaderModule(*cache, candidate.canonicalPath, callerOptions.dialect, pre, parsed.root);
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

private creek.preprocess.HeaderPromoteResult buildPromotedHeaderModule(ref HeaderModuleCache cache, const(char)[] canonicalPath, creek.driver.Dialect dialect, ref creek.preprocess.PreprocessResult pre, ecrs.registry.EntityId cstRoot) @trusted {
	creek.preprocess.HeaderPromoteResult fallback;
	auto modName = makeModuleNamespaceName(canonicalPath, cache.nextModuleId++);
	if (fp.string.size(modName) == 0) return fallback;
	scope(exit) fp.string.free(modName);

	immutable modNameId = doir.core.strings.intern(*cache.strings, fp.string.slice(modName));
	auto modBlock = doir.core.builders.pushNamespace(cache.rootBlock, modNameId);
	if (modBlock.block == ecrs.registry.invalidEntity) return fallback;

	creek.emit_state.EmitState childState;
	scope(exit) creek.emit_state.free(childState);
	if (!creek.emit_state.initializeEmitState(childState, *cache.store, *cache.strings, *cache.grammar, *cache.types, modBlock, creek.emit_state.EmitMode.headerModule)) {
		discardNamespaceBlock(*cache.store, cache.rootBlock.block, modBlock.block);
		return fallback;
	}
	childState.typesBlock = cache.typesBlock;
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

	// 5. Promote eligible public object-like macros (Tier 1 constants & Tier 2 type aliases) into DOIR `export`s.
	immutable promotedCount = promoteHeaderMacros(childState, pre.macros, modBlock);

	// 6. Store ECRS components (`PromotedHeader`, `HeaderDoirRoot`, `HeaderMacros`, `HeaderExports`) on the header entity.
	immutable headerEntity = persistPromotedHeaderEntity(cache, canonicalPath, fp.string.slice(modName), dialect, pre, childState, modBlock.block, promotedCount);
	if (headerEntity == ecrs.registry.invalidEntity) {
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

private size_t promoteHeaderMacros(ref creek.emit_state.EmitState childState, ref creek.preprocess_macro.MacroTable headerMacros, ref doir.core.builders.BlockBuilder modBlock) @trusted {
	size_t promoted = 0;
	foreach (ref entry; fp.dynarray.slice(headerMacros.exportedDelta)) {
		if (entry.action != creek.components.source.MacroAction.define) continue;
		if (entry.kind != creek.components.source.MacroKind.objectLike) continue;
		const name = fp.string.slice(entry.name);
		if (name.length == 0 || name[0] == '_' || isDoirReservedName(name)) continue;
		// Respect `WF-Unique`: keep existing C declarations when a macro shadows the same name (e.g., `stderr`).
		if (creek.emit_state.lookupSymbol(childState, name) !is null) continue;
		if (creek.emit_state.lookupTypedef(childState, name) != creek.types.invalidType) continue;
		if (fp.string.size(entry.body) == 0) continue;

		fp.string.String expanded;
		scope(exit) fp.string.free(expanded);
		if (!creek.preprocess_macro.expandText(headerMacros, fp.string.slice(entry.body), expanded)) continue;
		const expandedSlice = fp.string.slice(expanded);
		if (expandedSlice.length == 0) continue;

		if (tryPromoteTierOneConstant(childState, modBlock, name, expandedSlice)) {
			++promoted;
			continue;
		}
		if (tryPromoteTierTwoTypeAlias(childState, modBlock, name, expandedSlice))
			++promoted;
	}
	return promoted;
}

private bool tryPromoteTierOneConstant(ref creek.emit_state.EmitState childState, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] expandedExpr) @trusted {
	const parsed = creek.syntax.grammar.parseInto(*childState.grammar, *childState.store, expandedExpr, creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!parsed.ok) return false;
	immutable savedRoot = childState.cstRoot;
	childState.cstRoot = parsed.root;
	scope(exit) childState.cstRoot = savedRoot;

	auto folded = creek.emit_types.evaluateConstantExpr(childState, parsed.root);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.invalid) return false;

	immutable nameId = doir.core.strings.intern(*childState.strings, name);
	ecrs.registry.EntityId emitted = ecrs.registry.invalidEntity;
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		immutable doirType = creek.types.ensureDoirType(*childState.types, folded.typeId, childState.typesBlock, *childState.strings);
		immutable isNeg = !folded.isUnsigned && folded.signedValue < 0;
		immutable magnitude = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
		immutable constVal = isNeg ? doir.core.components.ast.negativeIntegerConstant(magnitude) : doir.core.components.ast.integerConstant(magnitude);
		emitted = doir.core.builders.pushConstant(modBlock, nameId, doirType, constVal);
	} else if (folded.kind == creek.emit_types.ConstantKind.floating) {
		immutable doirType = creek.types.ensureDoirType(*childState.types, folded.typeId, childState.typesBlock, *childState.strings);
		emitted = doir.core.builders.pushConstant(modBlock, nameId, doirType, doir.core.components.ast.floatConstant(folded.floatValue));
	} else if (folded.kind == creek.emit_types.ConstantKind.stringBytes) {
		immutable cstrType = doir.core.strings.intern(*childState.strings, "std.c_string");
		immutable bytesId = doir.core.strings.intern(*childState.strings, fp.string.slice(folded.textValue));
		emitted = doir.core.builders.pushConstant(modBlock, nameId, cstrType, doir.core.components.ast.bytesConstant(bytesId));
	} else if (folded.kind == creek.emit_types.ConstantKind.nullPointer) {
		immutable bytePtrType = doir.core.strings.intern(*childState.strings, "std.byte_pointer");
		immutable nullCallee = doir.core.strings.intern(*childState.strings, "std.pointers.null");
		immutable doir.core.strings.StringId[0] emptyArgs;
		emitted = doir.core.builders.pushCall(modBlock, nameId, bytePtrType, nullCallee, emptyArgs[]);
	}
	if (emitted == ecrs.registry.invalidEntity) return false;
	if (!doir.core.builders.addFlags(*childState.store, emitted, doir.core.components.ast.Flags.Export))
		return false;

	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		creek.emit_state.SymbolEntry sym;
		const nameCopy = fp.string.clone(name);
		const qualCopy = fp.string.joined(fp.string.slice(childState.modulePrefix), ".", name);
		if (!nameCopy.isNull && !qualCopy.isNull) {
			sym.name = cast(fp.string.String) nameCopy.get;
			sym.doirName = cast(fp.string.String) qualCopy.get;
			sym.typeId = folded.typeId;
			sym.kind = creek.emit_state.SymbolKind.comptimeConstant;
			sym.constantValue = folded.signedValue;
			sym.isUnsignedConstant = folded.isUnsigned;
			sym.doirMaterialized = true;
			cast(void) creek.emit_state.registerSymbol(childState, sym);
		} else {
			if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
			if (!qualCopy.isNull) { auto owned = cast(fp.string.String) qualCopy.get; fp.string.free(owned); }
		}
	}
	return true;
}

private bool tryPromoteTierTwoTypeAlias(ref creek.emit_state.EmitState childState, ref doir.core.builders.BlockBuilder modBlock, const(char)[] name, const(char)[] expandedType) @trusted {
	const parsed = creek.syntax.grammar.parseInto(*childState.grammar, *childState.store, expandedType, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
	if (!parsed.ok) return false;
	immutable savedRoot = childState.cstRoot;
	childState.cstRoot = parsed.root;
	scope(exit) childState.cstRoot = savedRoot;

	immutable tnNode = creek.emit_types.findDirectChild(childState, parsed.root, childState.grammar.rules.typeName);
	immutable resolvedType = creek.emit_types.resolveTypeName(childState, tnNode);
	if (resolvedType == creek.types.invalidType) return false;
	immutable targetDoir = creek.types.ensureDoirType(*childState.types, resolvedType, childState.typesBlock, *childState.strings);
	if (targetDoir == doir.core.strings.refused) return false;
	immutable nameId = doir.core.strings.intern(*childState.strings, name);
	immutable aliasEntity = doir.core.builders.pushAlias(modBlock, nameId, targetDoir);
	if (aliasEntity == ecrs.registry.invalidEntity) return false;
	if (!doir.core.builders.addFlags(*childState.store, aliasEntity, doir.core.components.ast.Flags.Export))
		return false;
	cast(void) creek.emit_state.registerTypedef(childState, name, resolvedType);
	return true;
}

private bool isDoirReservedName(const(char)[] name) @safe {
	return name == "type" || name == "void" || name == "namespace" || name == "block"
		|| name == "alias" || name == "export" || name == "pack" || name == "deduced"
		|| name == "inline" || name == "flatten" || name == "tail"
		|| name == "std" || name == "compiler" || name == "creek";
}

private ecrs.registry.EntityId persistPromotedHeaderEntity(ref HeaderModuleCache cache, const(char)[] canonicalPath, const(char)[] modName, creek.driver.Dialect dialect, ref const creek.preprocess.PreprocessResult pre, ref const creek.emit_state.EmitState childState, ecrs.registry.EntityId modBlockEntity, size_t promotedCount) @trusted {
	creek.components.source.PromotedHeader meta;
	const pathCopy = fp.string.clone(canonicalPath);
	const modCopy = fp.string.clone(modName);
	if (pathCopy.isNull || modCopy.isNull) {
		if (!pathCopy.isNull) { auto owned = cast(fp.string.String) pathCopy.get; fp.string.free(owned); }
		if (!modCopy.isNull) { auto owned = cast(fp.string.String) modCopy.get; fp.string.free(owned); }
		return ecrs.registry.invalidEntity;
	}
	meta.canonicalPath = cast(fp.string.String) pathCopy.get;
	meta.moduleName = cast(fp.string.String) modCopy.get;
	meta.dialect = dialect;
	meta.promotedConstantCount = promotedCount;
	foreach (ref item; fp.dynarray.slice(pre.macros.queriedExternal)) {
		creek.components.source.QueriedMacro copy;
		copy.presence = item.presence;
		const qName = fp.string.clone(fp.string.slice(item.name));
		const qBody = fp.string.clone(fp.string.slice(item.body));
		if (qName.isNull || qBody.isNull || !fp.dynarray.pushBack(meta.queriedExternalMacros, creek.components.source.QueriedMacro(cast(fp.string.String) qName.get, cast(fp.string.String) qBody.get, item.presence))) {
			if (!qName.isNull) { auto owned = cast(fp.string.String) qName.get; fp.string.free(owned); }
			if (!qBody.isNull) { auto owned = cast(fp.string.String) qBody.get; fp.string.free(owned); }
			creek.components.source.free(meta);
			return ecrs.registry.invalidEntity;
		}
	}
	meta.queriedMacrosHash = creek.components.source.hashQueriedMacros(fp.dynarray.slice(meta.queriedExternalMacros));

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

	immutable entity = ecrs.context.addEntity(*cache.store);
	if (entity == ecrs.registry.invalidEntity
		|| !ecrs.context.setComponent!(creek.components.source.PromotedHeader)(*cache.store, entity, meta)
		|| !ecrs.context.setComponent!(creek.components.source.HeaderDoirRoot)(*cache.store, entity, creek.components.source.HeaderDoirRoot([modBlockEntity]))
		|| !ecrs.context.setComponent!(creek.components.source.HeaderMacros)(*cache.store, entity, headerMacros)
		|| !ecrs.context.setComponent!(creek.emit_state.HeaderExports)(*cache.store, entity, exports)
		|| !fp.dynarray.pushBack(cache.promotedEntities, entity)) {
		creek.emit_state.freeHeaderExports(exports);
		creek.components.source.free(headerMacros);
		creek.components.source.free(meta);
		return ecrs.registry.invalidEntity;
	}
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
