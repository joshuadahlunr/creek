/// Creek-to-DOIR interop: `doir::` meta/builder passthrough (`CK-DoirMeta`), `language "name" { ... }` (`CK-Language`), `import` (`CK-Import`), and `unittest` / `creek::expect` (`CK-Unittest`).
module creek.emit_interop;

static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_expr;
static import creek.emit_ns;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
static import creek.headers;
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.strings;
static import doir.printer;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- `language "name" { ... }` lowering (`CK-Language`) ----------------------

// bounded: `creek.emit_state.maxEmitDepth`, lowering embedded `language "doir" { ... }` or foreign `LanguageBlock`
/// Lowers a Creek `language "name" { ... }` / `_Language` block into either spliced DOIR IR (`"doir"`) or a `LanguageBlock` ECRS entity (`I-Language`).
///
/// Params:
///   state = Emitter state.
///   node = `language_block` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on syntax or allocation error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitLanguageBlock(state, ecrs.registry.invalidEntity));
/// ---
bool emitLanguageBlock(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	fp.string.String langName;
	scope(exit) fp.string.free(langName);
	if (!creek.emit_types.decodeAdjacentStrings(state, node, langName) || fp.string.size(langName) == 0)
		return creek.emit_state.failEmit(state, "malformed `language` block: missing language name");

	immutable bracesNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.matchingBraces);
	if (bracesNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed `language` block: missing `{ ... }` body");
	const rawBraces = parse.cst.textOf(*state.store, state.cstRoot, bracesNode);
	if (rawBraces.length < 2 || rawBraces[0] != '{' || rawBraces[$ - 1] != '}')
		return creek.emit_state.failEmit(state, "malformed `language` block braces");
	const bodyText = rawBraces[1 .. $ - 1];

	auto targetBlock = state.inFunction ? state.activeBlock : creek.emit_state.targetDeclBlock(state);
	if (fp.string.slice(langName) == "doir")
		return spliceDoirLanguageBlock(state, targetBlock, bodyText);
	return attachForeignLanguageBlock(state, targetBlock, fp.string.slice(langName), bodyText, bracesNode);
}


// --- `import` lowering (`CK-Import`) -----------------------------------------

/// Lowers `import "mod.doir" [as ns];`, `import <hdr.h> [as ns];`, and `import "hdr.h" [as ns];` (`CK-Import`).
///
/// Params:
///   state = Emitter state.
///   node = `import_declaration` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitImportDeclaration(state, ecrs.registry.invalidEntity));
/// ---
bool emitImportDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity) return true;
	const rules = &state.grammar.rules;
	immutable angleNode = creek.emit_types.findDirectChild(state, node, rules.headerAngleLiteral);
	immutable aliasIdent = creek.emit_types.findDirectChild(state, node, rules.identifier);

	fp.string.String targetPath;
	scope(exit) fp.string.free(targetPath);
	bool isAngle = false;
	if (angleNode != ecrs.registry.invalidEntity) {
		isAngle = true;
		const angleRaw = creek.emit_types.cstTrimmedText(state, angleNode);
		if (angleRaw.length < 3 || angleRaw[0] != '<' || angleRaw[$ - 1] != '>')
			return creek.emit_state.failEmit(state, "malformed angle-bracket header in `import`");
		if (!fp.string.concatenate(targetPath, angleRaw[1 .. $ - 1]))
			return creek.emit_state.failEmit(state, "out of memory copying import header path");
	} else {
		if (!creek.emit_types.decodeAdjacentStrings(state, node, targetPath) || fp.string.size(targetPath) == 0)
			return creek.emit_state.failEmit(state, "malformed string path in `import`");
	}

	fp.string.String derivedStem;
	scope(exit) fp.string.free(derivedStem);
	const(char)[] aliasName = aliasIdent != ecrs.registry.invalidEntity
		? creek.emit_types.extractIdentifierText(state, aliasIdent)
		: deriveImportStem(fp.string.slice(targetPath), derivedStem);
	if (aliasName.length == 0)
		return creek.emit_state.failEmit(state, "cannot derive namespace identifier for `import`");

	const pathSlice = fp.string.slice(targetPath);
	if (!isAngle && fp.string.endsWith(pathSlice, ".doir"))
		return emitDoirModuleImport(state, pathSlice, aliasName);
	return emitHeaderModuleImport(state, pathSlice, isAngle, aliasName);
}


// --- `unittest` / `comptime unittest` & `creek::expect*` (`CK-Unittest`) -----

/// Lowers a `unittest [name] { ... }` or `comptime unittest [name] { ... }` declaration (`CK-Unittest`).
/// Emits nothing when `state.includeUnittests` is false (zero overhead in production builds).
///
/// Params:
///   state = Emitter state.
///   node = `unittest_declaration` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitUnittestDeclaration(state, ecrs.registry.invalidEntity));
/// ---
bool emitUnittestDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity || !state.includeUnittests) return true;
	const raw = creek.emit_types.cstTrimmedText(state, node);
	immutable isComptime = fp.string.startsWith(raw, "comptime") || fp.string.startsWith(raw, "_Comptime");
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.blockExpression);
	if (bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed `unittest` declaration");

	fp.string.String displayName;
	scope(exit) fp.string.free(displayName);
	cast(void) creek.emit_types.decodeAdjacentStrings(state, node, displayName);
	if (fp.string.size(displayName) == 0) {
		cast(void) fp.string.concatenate(displayName, "unittest#");
		cast(void) fp.string.numbers.appendUnsigned(displayName, fp.dynarray.size(state.unittests) + 1);
	}

	immutable voidId = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable creek.types.TypeId[0] noParams;
	immutable baseFnType = creek.types.makeFunction(*state.types, voidId, noParams[], creek.types.VariadicKind.fixed);
	immutable fnType = isComptime
		? creek.types.withFunctionStage(*state.types, baseFnType, creek.types.FunctionStage.alwaysComptime)
		: baseFnType;
	immutable fnDoirType = creek.types.ensureDoirType(*state.types, fnType, state.typesBlock, *state.strings);
	if (fnDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting unittest function type");

	immutable testFnId = creek.emit_state.freshName(state, "_c_ut_");
	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, testFnId, fnDoirType);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unittest body block");

	if (!emitUnittestBody(state, fnBlock, fnType, bodyNode)) return false;
	if (!attachUnitTestAttribute(state, testFnId, fp.string.slice(displayName), isComptime)) return false;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) utAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(utAttrs);
	creek.emit_attr.collectAttributes(state, node, utAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	if (fp.dynarray.size(utAttrs) > 0 && !creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(utAttrs), creek.types.AttrTarget.test, testFnId))
		return false;

	if (isComptime) {
		immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, voidDoir, testFnId, emptyArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory invoking `comptime unittest`");
		return recordUnittestEntry(state, fp.string.slice(displayName), "", true);
	}
	return emitRuntimeUnittestRunner(state, testFnId, fp.string.slice(displayName));
}

// bounded: `creek.emit_state.maxEmitDepth`, dual-stage `creek::expect` / `creek::expect_equal` lowering
/// Lowers built-in `creek::expect(cond)` or `creek::expect_equal(a, b)` in either runtime or comptime contexts (`CK-Unittest`).
///
/// Params:
///   state = Emitter state.
///   callName = Builtin name (`creek::expect`, `::creek::expect`, `creek::expect_equal`, `::creek::expect_equal`).
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Void `EmittedValue` on success, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitCreekExpectCall(state, "creek::expect", ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitCreekExpectCall(ref creek.emit_state.EmitState state, const(char)[] callName, ecrs.registry.EntityId suffixNode, size_t depth = 0) @trusted {
	if (suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, suffixNode, argNodes, 0);

	immutable isEqual = fp.string.endsWith(callName, "expect_equal");
	immutable expectedArity = isEqual ? 2 : 1;
	if (fp.dynarray.size(argNodes) != expectedArity) {
		cast(void) creek.emit_state.failEmit(state, isEqual ? "`creek::expect_equal` requires two arguments" : "`creek::expect` requires one argument");
		return creek.emit_state.EmittedValue.init;
	}

	immutable savedPure = state.emitPureComptime;
	if (state.inComptimeExpr) state.emitPureComptime = true;
	scope(exit) state.emitPureComptime = savedPure;

	doir.core.strings.StringId condFlag = doir.core.strings.refused;
	if (!isEqual) {
		immutable condValue = creek.emit_expr.emitRvalue(state, argNodes[0], depth + 1);
		if (!condValue.valid) return creek.emit_state.EmittedValue.init;
		condFlag = creek.emit_state.emitToU1(state, condValue.doirName, condValue.typeId);
	} else {
		condFlag = emitExpectEqualFlag(state, argNodes[0], argNodes[1], depth + 1);
	}
	if (condFlag == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;

	const helperName = state.inComptimeExpr ? "creek.testing.expect_comptime" : "creek.testing.expect_runtime";
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[1] callArgs = [condFlag];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, helperName), callArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
}


// --- `doir::` passthrough & raw DOIR symbol calls (`CK-DoirMeta`, `CK-Import`)

/// Outcome status of `tryEmitDoirPassthroughCall` / `tryEmitDoirPassthroughValue`.
enum DoirInteropOutcome : ubyte {
	notApplicable, /// Target is not a `doir::` or imported `.doir` passthrough reference.
	matched, /// Reference or call was lowered into `resultOut`.
	failed, /// Target matched a DOIR passthrough path but lowering failed.
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a call into `doir::*` or an imported `.doir` module
/// Lowers a call whose callee resolves through `doir::` or `import "mod.doir"` directly into a DOIR call expression (`CK-DoirMeta`, `CK-Import`).
///
/// Params:
///   state = Emitter state.
///   calleeNode = Callee expression CST entity.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///   resultOut = Receives the lowered `EmittedValue` when matched.
///
/// Returns: `DoirInteropOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitDoirPassthroughCall(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, 0, result) == DoirInteropOutcome.notApplicable);
/// ---
DoirInteropOutcome tryEmitDoirPassthroughCall(ref creek.emit_state.EmitState state, ecrs.registry.EntityId calleeNode, ecrs.registry.EntityId suffixNode, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	resultOut = creek.emit_state.EmittedValue.init;
	if (calleeNode == ecrs.registry.invalidEntity || suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return DoirInteropOutcome.notApplicable;
	const identText = creek.emit_types.extractIdentifierText(state, calleeNode);
	if (identText.length == 0) return DoirInteropOutcome.notApplicable;
	const directSym = creek.emit_state.lookupSymbol(state, identText);
	if (state.failed) return DoirInteropOutcome.failed;
	if (directSym !is null) {
		if (directSym.kind == creek.emit_state.SymbolKind.doirSymbol) {
			resultOut = emitDirectDoirCall(state, fp.string.slice(directSym.doirName), suffixNode, depth + 1);
			return resultOut.valid ? DoirInteropOutcome.matched : DoirInteropOutcome.failed;
		}
		// Let normal Creek symbols take precedence over `using namespace doir::...`.
		if (!fp.string.contains(identText, "::"))
			return DoirInteropOutcome.notApplicable;
	}

	fp.string.String doirDotPath;
	scope(exit) fp.string.free(doirDotPath);
	if (!creek.emit_ns.resolveDoirPassthroughPath(state, identText, doirDotPath))
		return DoirInteropOutcome.notApplicable;
	resultOut = emitDirectDoirCall(state, fp.string.slice(doirDotPath), suffixNode, depth + 1);
	return resultOut.valid ? DoirInteropOutcome.matched : DoirInteropOutcome.failed;
}

/// Lowers a bare value reference resolved through `doir::` or `import "mod.doir"` (e.g. `mod::factor` or `doir::std::functions::visibility_hidden`).
///
/// Params:
///   state = Emitter state.
///   identText = Identifier text from CST.
///   resultOut = Receives the lowered `EmittedValue` when matched.
///
/// Returns: `DoirInteropOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitDoirPassthroughValue(state, "", result) == DoirInteropOutcome.notApplicable);
/// ---
DoirInteropOutcome tryEmitDoirPassthroughValue(ref creek.emit_state.EmitState state, const(char)[] identText, ref creek.emit_state.EmittedValue resultOut) @trusted {
	resultOut = creek.emit_state.EmittedValue.init;
	if (identText.length == 0) return DoirInteropOutcome.notApplicable;
	fp.string.String doirDotPath;
	scope(exit) fp.string.free(doirDotPath);
	if (!creek.emit_ns.resolveDoirPassthroughPath(state, identText, doirDotPath))
		return DoirInteropOutcome.notApplicable;

	immutable refId = doir.core.strings.intern(*state.strings, fp.string.slice(doirDotPath));
	immutable inferType = inferDoirValueType(state, fp.string.slice(doirDotPath));
	if (state.emitPureComptime || state.inComptimeExpr || !state.inFunction) {
		resultOut = creek.emit_state.EmittedValue(refId, inferType, false, false, true);
		return DoirInteropOutcome.matched;
	}
	immutable crossedName = creek.emit_state.freshName(state, "_dv_");
	immutable inferDoir = doir.core.strings.intern(*state.strings, "_");
	immutable doir.core.strings.StringId[1] crossArgs = [refId];
	if (doir.core.builders.pushCall(state.activeBlock, crossedName, inferDoir, doir.core.strings.intern(*state.strings, "std.comptime_to_runtime"), crossArgs[]) == ecrs.registry.invalidEntity)
		return DoirInteropOutcome.failed;
	resultOut = creek.emit_state.EmittedValue(crossedName, inferType, false, false, true);
	return DoirInteropOutcome.matched;
}

/// Lowers a call to a `SymbolKind.doirSymbol` declared inside `language "doir" { ... }`.
///
/// Params:
///   state = Emitter state.
///   calleeId = Interned DOIR function identifier.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Lowered `EmittedValue`, or invalid on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import doir.core.strings;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitDoirSymbolCall(state, doir.core.strings.unnamed, ecrs.registry.invalidEntity, 0).valid);
/// ---
creek.emit_state.EmittedValue emitDoirSymbolCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeId, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	if (calleeId == doir.core.strings.unnamed || suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	return emitDirectDoirCall(state, doir.core.strings.text(*state.strings, calleeId), suffixNode, depth + 1);
}

/// Infers the Creek `TypeId` of a `doir::` or imported `.doir` call expression for `auto` and `typeof` inference.
///
/// Params:
///   state = Emitter state.
///   calleeNode = Callee expression CST entity.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Inferred `TypeId`, or `creek.types.invalidType` when not a DOIR passthrough call.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(tryInferDoirPassthroughCallType(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId tryInferDoirPassthroughCallType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId calleeNode, ecrs.registry.EntityId suffixNode, size_t depth = 0) @trusted {
	if (calleeNode == ecrs.registry.invalidEntity || suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	const identText = creek.emit_types.extractIdentifierText(state, calleeNode);
	if (identText.length == 0) return creek.types.invalidType;
	const directSym = creek.emit_state.lookupSymbol(state, identText);
	if (directSym !is null) {
		if (directSym.kind == creek.emit_state.SymbolKind.doirSymbol)
			return directSym.typeId;
		if (!fp.string.contains(identText, "::"))
			return creek.types.invalidType;
	}
	fp.string.String doirDotPath;
	scope(exit) fp.string.free(doirDotPath);
	if (!creek.emit_ns.resolveDoirPassthroughPath(state, identText, doirDotPath))
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, suffixNode, argNodes, 0);
	return inferDoirCallReturnType(state, fp.string.slice(doirDotPath), fp.dynarray.slice(argNodes), depth + 1);
}

/// Infers the Creek `TypeId` of a bare `doir::` or imported `.doir` value reference.
///
/// Params:
///   state = Emitter state.
///   identText = Qualified or unqualified identifier text.
///
/// Returns: Inferred `TypeId`, or `creek.types.invalidType` when not a DOIR passthrough reference.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(tryInferDoirPassthroughValueType(state, "") == creek.types.invalidType);
/// ---
creek.types.TypeId tryInferDoirPassthroughValueType(ref creek.emit_state.EmitState state, const(char)[] identText) {
	if (identText.length == 0) return creek.types.invalidType;
	fp.string.String doirDotPath;
	scope(exit) fp.string.free(doirDotPath);
	if (!creek.emit_ns.resolveDoirPassthroughPath(state, identText, doirDotPath))
		return creek.types.invalidType;
	return inferDoirValueType(state, fp.string.slice(doirDotPath));
}

/// Materializes and exports top-level typedefs, enum constants, and external prototypes for `--emit-doir-module` (`CK-Import`).
///
/// Params:
///   state = Emitter state initialized in `EmitMode.headerModule` with empty `modulePrefix`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(exportStandaloneModuleDecls(state));
/// ---
bool exportStandaloneModuleDecls(ref creek.emit_state.EmitState state) @trusted {
	if (state.store is null || fp.dynarray.size(state.scopes) == 0) return true;
	auto fileScope = &state.scopes[0];
	foreach (ref item; fp.dynarray.slice(fileScope.typedefs)) {
		const name = fp.string.slice(item.name);
		if (name.length == 0 || name[0] == '_') continue;
		immutable id = doir.core.strings.intern(*state.strings, name);
		if (blockAlreadyDeclaresName(*state.store, state.rootBlock.block, id)) continue;
		immutable targetDoir = creek.types.ensureDoirType(*state.types, item.typeId, state.typesBlock, *state.strings);
		if (targetDoir == doir.core.strings.refused) continue;
		immutable entity = doir.core.builders.pushAlias(state.rootBlock, id, targetDoir);
		if (entity == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, entity, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory exporting standalone module typedef");
	}
	foreach (ref sym; fp.dynarray.slice(fileScope.symbols)) {
		if (sym.isStatic) continue;
		const name = fp.string.slice(sym.name);
		if (name.length == 0) continue;
		if (sym.kind == creek.emit_state.SymbolKind.enumConstant) {
			immutable id = doir.core.strings.intern(*state.strings, name);
			if (blockAlreadyDeclaresName(*state.store, state.rootBlock.block, id)) continue;
			if (!exportEnumConstant(state, id, sym.constantValue, sym.isUnsignedConstant)) return false;
		} else if ((sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.externGlobal) && !sym.doirMaterialized) {
			if (!creek.emit_state.materializeExternSymbol(state, sym)) return false;
		}
	}
	return true;
}

/// Prints a DOIR ECRS `rootBlock` into `output`, formatting any embedded foreign `LanguageBlock` entities as `language "name" { ... }` (`CK-Language`).
///
/// Params:
///   store = Shared ECRS context.
///   strings = Shared DOIR string table.
///   rootBlock = Root DOIR block entity to print.
///   output = Receives the owned formatted DOIR string on success.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// fp.string.String printed;
/// scope(exit) fp.string.free(printed);
/// assert(printDoirTree(store, strings, root.block, printed));
/// ---
bool printDoirTree(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId rootBlock, ref fp.string.String output) @trusted {
	fp.dynarray.DynamicArray!LangBlockPatch patches;
	scope(exit) fp.dynarray.free(patches);
	if (!collectAndSwapLanguageBlocks(store, strings, rootBlock, patches, 0)) {
		restoreLanguageBlocks(store, patches);
		return false;
	}
	const printed = doir.printer.print(store, strings, rootBlock);
	restoreLanguageBlocks(store, patches);
	if (printed.isNull) return false;
	auto rawText = cast(fp.string.String) printed.get;
	if (fp.dynarray.size(patches) == 0) {
		output = rawText;
		return true;
	}
	scope(exit) fp.string.free(rawText);
	return expandLanguageBlockMarkers(strings, fp.string.slice(rawText), fp.dynarray.slice(patches), output);
}

private struct LangBlockPatch {
	ecrs.registry.EntityId parentBlock = ecrs.registry.invalidEntity;
	size_t childIndex = 0;
	ecrs.registry.EntityId originalEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId markerEntity = ecrs.registry.invalidEntity;
	doir.core.strings.StringId markerName = doir.core.strings.unnamed;
	doir.core.strings.StringId langName = doir.core.strings.unnamed;
	doir.core.strings.StringId bodyText = doir.core.strings.unnamed;
}

// bounded: `creek.emit_state.maxEmitDepth`, temporarily swapping `LanguageBlock` entities for marker declarations during `doir.printer.print`
private bool collectAndSwapLanguageBlocks(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId blockEntity, ref fp.dynarray.DynamicArray!LangBlockPatch patches, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return true;
	auto block = ecrs.context.findForWriting!(doir.core.components.ast.Block)(store, blockEntity);
	if (block is null) return true;
	immutable count = fp.dynarray.size(block.related);
	for (size_t index = 0; index < count; ++index) {
		immutable child = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, blockEntity).related[index];
		const lang = ecrs.context.findComponent!(doir.core.components.ast.LanguageBlock)(store, child);
		if (lang !is null) {
			fp.string.String markerBuf;
			scope(exit) fp.string.free(markerBuf);
			if (!fp.string.concatenate(markerBuf, "_creek_lang_block_")
				|| !fp.string.numbers.appendUnsigned(markerBuf, fp.dynarray.size(patches)))
				return false;
			immutable markerName = doir.core.strings.intern(strings, fp.string.slice(markerBuf));
			immutable markerEntity = ecrs.context.addEntity(store);
			immutable u8Type = doir.core.strings.intern(strings, "std.numbers.u8");
			if (markerEntity == ecrs.registry.invalidEntity || markerName == doir.core.strings.refused || u8Type == doir.core.strings.refused
				|| !ecrs.context.setComponent!(doir.core.components.ast.Name)(store, markerEntity, doir.core.components.ast.Name(markerName))
				|| !ecrs.context.setComponent!(doir.core.components.ast.LookupTypeOf)(store, markerEntity, doir.core.components.ast.LookupTypeOf(u8Type))
				|| !ecrs.context.setComponent!(doir.core.components.ast.ConstantVal)(store, markerEntity, doir.core.components.ast.integerConstant(0))
				|| !ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, markerEntity, doir.core.components.ast.Parent([blockEntity])))
				return false;
			ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, blockEntity).related[index] = markerEntity;
			if (!fp.dynarray.pushBack(patches, LangBlockPatch(blockEntity, index, child, markerEntity, markerName, lang.languageName, lang.bodyText)))
				return false;
		} else if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, child)) {
			if (!collectAndSwapLanguageBlocks(store, strings, child, patches, depth + 1)) return false;
		}
	}
	return true;
}

private void restoreLanguageBlocks(ref ecrs.context.Context store, ref fp.dynarray.DynamicArray!LangBlockPatch patches) @trusted {
	foreach (ref patch; fp.dynarray.slice(patches)) {
		if (auto blk = ecrs.context.findForWriting!(doir.core.components.ast.Block)(store, patch.parentBlock)) {
			if (patch.childIndex < fp.dynarray.size(blk.related))
				blk.related[patch.childIndex] = patch.originalEntity;
		}
		cast(void) ecrs.context.removeEntity(store, patch.markerEntity);
	}
}

private bool expandLanguageBlockMarkers(ref const doir.core.strings.Strings strings, const(char)[] text, const(LangBlockPatch)[] patches, ref fp.string.String output) {
	size_t cursor = 0;
	while (cursor < text.length) {
		size_t lineEnd = cursor;
		while (lineEnd < text.length && text[lineEnd] != '\n') ++lineEnd;
		immutable hasNewline = lineEnd < text.length && text[lineEnd] == '\n';
		const line = text[cursor .. lineEnd];
		bool replaced = false;
		foreach (ref patch; patches) {
			const markerText = doir.core.strings.text(strings, patch.markerName);
			if (!fp.string.contains(line, markerText)) continue;
			size_t indent = 0;
			while (indent < line.length && (line[indent] == '\t' || line[indent] == ' ')) ++indent;
			if (!fp.string.append(output, line[0 .. indent], "language \"", doir.core.strings.text(strings, patch.langName), "\" {", doir.core.strings.text(strings, patch.bodyText), "}"))
				return false;
			if (hasNewline && !fp.string.concatenate(output, "\n")) return false;
			replaced = true;
			break;
		}
		if (!replaced) {
			if (!fp.string.concatenate(output, line)) return false;
			if (hasNewline && !fp.string.concatenate(output, "\n")) return false;
		}
		cursor = hasNewline ? lineEnd + 1 : text.length;
	}
	return true;
}

private bool exportEnumConstant(ref creek.emit_state.EmitState state, doir.core.strings.StringId nameId, long constantValue, bool isUnsigned) {
	immutable intDoir = doir.core.strings.intern(*state.strings, isUnsigned ? "creek.types.c_uint" : "creek.types.c_int");
	ecrs.registry.EntityId declEnt = ecrs.registry.invalidEntity;
	if (!isUnsigned && constantValue < 0) {
		immutable magName = creek.emit_state.freshName(state, "_c_eneg_");
		immutable ulong mag = 0UL - cast(ulong) constantValue;
		if (doir.core.builders.pushConstant(state.rootBlock, magName, intDoir, doir.core.components.ast.integerConstant(mag)) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting negative enum magnitude");
		immutable doir.core.strings.StringId[1] negArgs = [magName];
		declEnt = doir.core.builders.pushCall(state.rootBlock, nameId, intDoir, doir.core.strings.intern(*state.strings, "std.integer.negate"), negArgs[]);
	} else {
		declEnt = doir.core.builders.pushConstant(state.rootBlock, nameId, intDoir, doir.core.components.ast.integerConstant(cast(ulong) constantValue));
	}
	if (declEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, declEnt, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory exporting enum constant");
	return true;
}


// --- internal helpers: `language` blocks -------------------------------------

private bool spliceDoirLanguageBlock(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, const(char)[] bodyText) @trusted {
	doir.core.positions.Positions localPositions;
	scope(exit) doir.core.positions.free(localPositions);
	auto posPtr = state.positions !is null ? state.positions : &localPositions;

	if (state.inFunction && !bridgeFunctionLocalsIntoDoir(state, targetBlock, bodyText))
		return false;

	const parsed = doir.core.parse.parse(*state.store, *state.strings, *posPtr, bodyText);
	if (parsed.isNull || parsed.get.errors != 0)
		return creek.emit_state.failEmit(state, "syntax error inside `language \"doir\"` block");

	immutable parsedRoot = parsed.get.root;
	auto parsedBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, parsedRoot);
	if (parsedBlock is null) {
		cast(void) ecrs.context.removeEntity(*state.store, parsedRoot);
		return true;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) children;
	scope(exit) fp.dynarray.free(children);
	foreach (child; fp.dynarray.slice(parsedBlock.related))
		if (!fp.dynarray.pushBack(children, child)) return creek.emit_state.failEmit(state, "out of memory splicing `language \"doir\"`");

	foreach (child; fp.dynarray.slice(children)) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*state.store, child, doir.core.components.ast.Parent([targetBlock.block])))
			return creek.emit_state.failEmit(state, "out of memory reparenting `language \"doir\"` declaration");
		if (!fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, targetBlock.block).related, child))
			return creek.emit_state.failEmit(state, "out of memory appending `language \"doir\"` declaration");
		if (!state.inFunction)
			registerSplicedDoirDeclaration(state, child);
	}
	cast(void) ecrs.context.removeEntity(*state.store, parsedRoot);
	return true;
}

private bool bridgeFunctionLocalsIntoDoir(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, const(char)[] bodyText) @trusted {
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t frameIdx = 1; frameIdx < depth; ++frameIdx) {
		const frame = &fp.dynarray.slice(state.scopes)[frameIdx];
		foreach (ref sym; fp.dynarray.slice(frame.symbols)) {
			if (sym.kind != creek.emit_state.SymbolKind.localSlot) continue;
			const cName = fp.string.slice(sym.name);
			const slotName = fp.string.slice(sym.doirName);
			if (cName.length == 0 || cName == slotName) continue;
			if (!containsWholeWord(bodyText, cName) || declaresIdentifierInDoir(bodyText, cName)) continue;
			immutable aliasId = doir.core.strings.intern(*state.strings, cName);
			if (blockAlreadyDeclaresName(*state.store, targetBlock.block, aliasId)) continue;
			immutable slotId = doir.core.strings.intern(*state.strings, slotName);
			if (doir.core.builders.pushAlias(targetBlock, aliasId, slotId) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory bridging local variable into `language \"doir\"`");
		}
	}
	return true;
}

private bool blockAlreadyDeclaresName(ref const ecrs.context.Context store, ecrs.registry.EntityId blockEntity, doir.core.strings.StringId targetName) @trusted {
	const blk = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	if (blk is null) return false;
	foreach (child; fp.dynarray.slice(blk.related)) {
		const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, child);
		if (nameComp !is null && nameComp.value == targetName) return true;
	}
	return false;
}

private void registerSplicedDoirDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declEntity) @trusted {
	const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(*state.store, declEntity);
	if (nameComp is null || nameComp.value == doir.core.strings.unnamed) return;
	const declName = doir.core.strings.text(*state.strings, nameComp.value);
	if (declName.length == 0 || declName == "_") return;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Flags)(*state.store, declEntity)) {
		immutable flags = ecrs.context.getComponent!(doir.core.components.ast.Flags)(*state.store, declEntity).flags;
		if ((flags & doir.core.components.ast.Flags.Namespace) != 0) {
			auto qualPath = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, declName);
			scope(exit) fp.string.free(qualPath);
			cast(void) creek.emit_ns.registerDoirPassthroughNamespace(state, declName, fp.string.slice(qualPath));
			return;
		}
	}
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(declName);
	auto qualName = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, declName);
	if (nameCopy.isNull || fp.string.size(qualName) == 0) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		fp.string.free(qualName);
		return;
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = qualName;
	entry.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	entry.kind = creek.emit_state.SymbolKind.doirSymbol;
	entry.ownerNamespace = state.currentNamespace;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	cast(void) creek.emit_state.registerSymbol(state, entry);
}

private bool attachForeignLanguageBlock(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, const(char)[] langName, const(char)[] bodyText, ecrs.registry.EntityId bracesNode) @trusted {
	immutable entity = ecrs.context.addEntity(*state.store);
	if (entity == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating `LanguageBlock` entity");
	immutable span = parse.cst.syntaxNodeOf(*state.store, bracesNode);
	immutable startByte = cast(uint) (span.startByte + 1);
	immutable endByte = cast(uint) (span.byteLength > 1 ? span.startByte + span.byteLength - 1 : span.startByte);
	immutable langId = doir.core.strings.intern(*state.strings, langName);
	immutable bodyId = doir.core.strings.intern(*state.strings, bodyText);
	if (langId == doir.core.strings.refused || bodyId == doir.core.strings.refused
		|| !ecrs.context.setComponent!(doir.core.components.ast.LanguageBlock)(*state.store, entity, doir.core.components.ast.LanguageBlock(langId, bodyId, startByte, endByte))
		|| !ecrs.context.setComponent!(doir.core.components.ast.Parent)(*state.store, entity, doir.core.components.ast.Parent([targetBlock.block]))
		|| !fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, targetBlock.block).related, entity))
		return creek.emit_state.failEmit(state, "out of memory attaching `LanguageBlock` component");
	return true;
}

private bool containsWholeWord(const(char)[] text, const(char)[] word) @safe {
	if (word.length == 0 || word.length > text.length) return false;
	for (size_t pos = 0; pos + word.length <= text.length; ++pos) {
		if (text[pos .. pos + word.length] != word) continue;
		immutable leftOk = pos == 0 || !isIdentChar(text[pos - 1]);
		immutable rightOk = pos + word.length == text.length || !isIdentChar(text[pos + word.length]);
		if (leftOk && rightOk) return true;
	}
	return false;
}

private bool declaresIdentifierInDoir(const(char)[] text, const(char)[] word) @safe {
	if (word.length == 0 || word.length > text.length) return false;
	for (size_t pos = 0; pos + word.length <= text.length; ++pos) {
		if (text[pos .. pos + word.length] != word) continue;
		immutable leftOk = pos == 0 || !isIdentChar(text[pos - 1]);
		immutable rightOk = pos + word.length == text.length || !isIdentChar(text[pos + word.length]);
		if (!leftOk || !rightOk) continue;
		size_t after = pos + word.length;
		while (after < text.length && (text[after] == ' ' || text[after] == '\t')) ++after;
		if (after < text.length && text[after] == ':') return true;
	}
	return false;
}

private bool isIdentChar(char byteChar) @safe {
	return (byteChar >= 'a' && byteChar <= 'z') || (byteChar >= 'A' && byteChar <= 'Z')
		|| (byteChar >= '0' && byteChar <= '9') || byteChar == '_';
}


// --- internal helpers: `import` lowering -------------------------------------

private const(char)[] deriveImportStem(const(char)[] path, ref fp.string.String storage) {
	size_t slash = path.length;
	while (slash > 0 && path[slash - 1] != '/' && path[slash - 1] != '\\') --slash;
	const leaf = path[slash .. $];
	size_t dot = leaf.length;
	foreach (index, byteChar; leaf) {
		if (byteChar == '.') { dot = index; break; }
	}
	const stem = leaf[0 .. dot];
	foreach (byteChar; stem) {
		immutable char normalized = isIdentChar(byteChar) ? byteChar : '_';
		immutable char[1] one = [normalized];
		cast(void) fp.string.concatenate(storage, one[]);
	}
	return fp.string.slice(storage);
}

private bool emitDoirModuleImport(ref creek.emit_state.EmitState state, const(char)[] modPath, const(char)[] aliasName) @trusted {
	auto targetBlock = creek.emit_state.targetDeclBlock(state);
	immutable nsDoirId = creek.emit_state.freshName(state, "_c_imp_");
	auto nsBlock = doir.core.builders.pushNamespace(targetBlock, nsDoirId);
	if (nsBlock.block == ecrs.registry.invalidEntity
		|| !doir.core.builders.addFlags(*state.store, nsBlock.block, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory emitting `import` namespace block");

	fp.string.String resolvedPath;
	scope(exit) fp.string.free(resolvedPath);
	const effectivePath = resolveRelativeDoirPath(state, modPath, resolvedPath);

	immutable pathConst = creek.emit_state.freshName(state, "_c_impp_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
	immutable pathLit = doir.core.strings.intern(*state.strings, effectivePath);
	if (doir.core.builders.pushConstant(nsBlock, pathConst, cstrType, doir.core.components.ast.bytesConstant(pathLit)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `std.import` path constant");
	immutable inferType = doir.core.strings.intern(*state.strings, "_");
	immutable impCallee = doir.core.strings.intern(*state.strings, "std.import");
	immutable doir.core.strings.StringId[1] impArgs = [pathConst];
	if (doir.core.builders.pushCall(nsBlock, doir.core.strings.unnamed, inferType, impCallee, impArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `std.import` call");

	auto fullDoirPath = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, doir.core.strings.text(*state.strings, nsDoirId));
	scope(exit) fp.string.free(fullDoirPath);
	if (creek.emit_ns.registerDoirPassthroughNamespace(state, aliasName, fp.string.slice(fullDoirPath)) == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "out of memory registering imported DOIR module namespace");
	return true;
}

private const(char)[] resolveRelativeDoirPath(ref const creek.emit_state.EmitState state, const(char)[] modPath, ref fp.string.String storage) {
	if (modPath.length == 0 || modPath[0] == '/') return modPath;
	if (state.currentSourcePath.length > 0) {
		const dir = fp.io.directoryOf(state.currentSourcePath);
		if (dir.length > 0) {
			auto candidate = fp.io.joinPath(dir, modPath);
			if (!candidate.isNull) {
				auto probe = fp.io.readFile(fp.string.slice(candidate.get));
				if (!probe.isNull) {
					fp.string.free(probe.get);
					storage = cast(fp.string.String) candidate.get;
					return fp.string.slice(storage);
				}
				fp.string.free(candidate.get);
			}
		}
	}
	foreach (incDir; state.includeDirs) {
		auto candidate = fp.io.joinPath(incDir, modPath);
		if (candidate.isNull) continue;
		auto probe = fp.io.readFile(fp.string.slice(candidate.get));
		if (!probe.isNull) {
			fp.string.free(probe.get);
			storage = cast(fp.string.String) candidate.get;
			return fp.string.slice(storage);
		}
		fp.string.free(candidate.get);
	}
	return modPath;
}

private bool emitHeaderModuleImport(ref creek.emit_state.EmitState state, const(char)[] headerPath, bool isAngle, const(char)[] aliasName) @trusted {
	auto cache = cast(creek.headers.HeaderModuleCache*) state.headerCachePtr;
	if (cache is null)
		return creek.emit_state.failEmit(state, "header `import` requires header module promotion to be enabled");

	fp.string.String spec;
	scope(exit) fp.string.free(spec);
	if (!fp.string.append(spec, isAngle ? "<" : "\"", headerPath, isAngle ? ">" : "\""))
		return creek.emit_state.failEmit(state, "out of memory building header import specifier");

	immutable headerDialect = fp.string.endsWith(headerPath, ".hk")
		? creek.driver.Dialect.creek
		: creek.driver.Dialect.strictC23;
	immutable headerEntity = creek.headers.promoteHeaderForImport(*cache, fp.string.slice(spec), state.currentSourcePath, state.includeDirs, headerDialect);
	if (headerEntity == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "failed promoting imported header into DOIR module");

	const exports = ecrs.context.findComponent!(creek.emit_state.HeaderExports)(*state.store, headerEntity);
	if (exports is null)
		return creek.emit_state.failEmit(state, "imported header module produced no exports");

	immutable targetNs = creek.emit_ns.openCreekNamespaceAtCurrent(state, aliasName);
	if (targetNs == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "out of memory creating namespace for imported header");
	return creek.emit_state.importHeaderExportsIntoNamespace(state, *exports, targetNs);
}


// --- internal helpers: `unittest` & `creek::expect*` -------------------------

private bool emitUnittestBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder fnBlock, creek.types.TypeId fnType, ecrs.registry.EntityId bodyNode) @trusted {
	immutable savedBlock = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedInCt = state.inComptimeExpr;
	immutable savedCtFloor = state.comptimeScopeFloor;
	immutable savedRet = state.currentReturnType;
	immutable savedTerm = state.blockTerminated;
	immutable savedFnEnt = state.activeFunctionEntity;
	scope(exit) {
		creek.emit_state.clearGotoLabels(state);
		state.activeBlock.block = savedBlock;
		state.inFunction = savedInFn;
		state.inComptimeExpr = savedInCt;
		state.comptimeScopeFloor = savedCtFloor;
		state.currentReturnType = savedRet;
		state.blockTerminated = savedTerm;
		state.activeFunctionEntity = savedFnEnt;
	}

	creek.emit_state.clearGotoLabels(state);
	state.activeBlock = fnBlock;
	state.activeFunctionEntity = fnBlock.block;
	state.inFunction = true;
	if (creek.types.typeOf(*state.types, fnType).fnStage == creek.types.FunctionStage.alwaysComptime) {
		state.inComptimeExpr = true;
		state.comptimeScopeFloor = fp.dynarray.size(state.scopes);
	}
	state.currentReturnType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	state.blockTerminated = false;

	if (!creek.emit_stmt.emitStatementNode(state, bodyNode, 0)) return false;
	if (!creek.emit_state.validateFunctionGotos(state)) return false;
	if (!state.blockTerminated) {
		immutable inferType = doir.core.strings.intern(*state.strings, "_");
		immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
		immutable nothingId = doir.core.strings.intern(*state.strings, "std.nothing");
		immutable doir.core.strings.StringId[1] retArgs = [nothingId];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, inferType, retCallee, retArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory terminating unittest body");
	}
	return true;
}

private bool attachUnitTestAttribute(ref creek.emit_state.EmitState state, doir.core.strings.StringId testFnId, const(char)[] displayName, bool isComptime) @trusted {
	immutable nameConst = creek.emit_state.freshName(state, "_c_utn_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
	immutable nameLit = doir.core.strings.intern(*state.strings, displayName);
	if (doir.core.builders.pushConstant(state.rootBlock, nameConst, cstrType, doir.core.components.ast.bytesConstant(nameLit)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unit_test name");

	immutable flagConst = creek.emit_state.freshName(state, "_c_utc_");
	immutable u8Type = doir.core.strings.intern(*state.strings, "std.numbers.u8");
	if (doir.core.builders.pushConstant(state.rootBlock, flagConst, u8Type, doir.core.components.ast.integerConstant(isComptime ? 1UL : 0UL)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unit_test flag");

	immutable attrType = doir.core.strings.intern(*state.strings, "creek.testing.unit_test");
	immutable valName = creek.emit_state.freshName(state, "_c_utv_");
	immutable doir.core.strings.StringId[2] ctorArgs = [nameConst, flagConst];
	if (doir.core.builders.pushCall(state.rootBlock, valName, attrType, attrType, ctorArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory constructing unit_test attribute");

	immutable setCallee = doir.core.strings.intern(*state.strings, "std.attributes.set");
	immutable doir.core.strings.StringId[3] setArgs = [testFnId, attrType, valName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, attrType, setCallee, setArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory attaching unit_test attribute");
	return true;
}

private bool emitRuntimeUnittestRunner(ref creek.emit_state.EmitState state, doir.core.strings.StringId testFnId, const(char)[] displayName) @trusted {
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable creek.types.TypeId[0] noParams;
	immutable runnerFnType = creek.types.makeFunction(*state.types, intId, noParams[], creek.types.VariadicKind.fixed);
	immutable runnerDoirType = creek.types.ensureDoirType(*state.types, runnerFnType, state.typesBlock, *state.strings);
	immutable runnerId = creek.emit_state.freshName(state, "_c_ut_run_");
	auto runnerBlock = doir.core.builders.pushBlock(state.rootBlock, runnerId, runnerDoirType);
	if (runnerBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unittest runner");

	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable inferDoir = doir.core.strings.intern(*state.strings, "_");
	immutable doir.core.strings.StringId[0] emptyArgs;
	immutable failVar = creek.emit_state.freshName(state, "_ut_fails_");
	immutable doir.core.strings.StringId[1] retArgs = [failVar];
	if (doir.core.builders.pushCall(runnerBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "creek.testing.reset_failures"), emptyArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(runnerBlock, doir.core.strings.unnamed, voidDoir, testFnId, emptyArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(runnerBlock, failVar, intDoir, doir.core.strings.intern(*state.strings, "creek.testing.get_failures"), emptyArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(runnerBlock, doir.core.strings.unnamed, inferDoir, doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory populating unittest runner");

	return recordUnittestEntry(state, displayName, doir.core.strings.text(*state.strings, runnerId), false);
}

private bool recordUnittestEntry(ref creek.emit_state.EmitState state, const(char)[] displayName, const(char)[] runnerName, bool isComptime) {
	const nameCopy = fp.string.clone(displayName);
	const runnerCopy = fp.string.clone(runnerName);
	if (nameCopy.isNull || (runnerName.length > 0 && runnerCopy.isNull)) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!runnerCopy.isNull) { auto owned = cast(fp.string.String) runnerCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory recording unittest entry");
	}
	auto record = creek.emit_state.UnittestRecord(
		cast(fp.string.String) nameCopy.get,
		runnerCopy.isNull ? fp.string.String.init : cast(fp.string.String) runnerCopy.get,
		isComptime,
	);
	if (!fp.dynarray.pushBack(state.unittests, record)) {
		fp.string.free(record.displayName);
		fp.string.free(record.runnerDoirName);
		return creek.emit_state.failEmit(state, "out of memory storing unittest record");
	}
	return true;
}

private doir.core.strings.StringId emitExpectEqualFlag(ref creek.emit_state.EmitState state, ecrs.registry.EntityId leftNode, ecrs.registry.EntityId rightNode, size_t depth) @trusted {
	immutable left = creek.emit_expr.emitRvalue(state, leftNode, depth);
	immutable right = creek.emit_expr.emitRvalue(state, rightNode, depth);
	if (!left.valid || !right.valid) return doir.core.strings.refused;
	immutable u1Type = doir.core.strings.intern(*state.strings, "std.numbers.u1");
	immutable leftKind = creek.types.typeOf(*state.types, left.typeId).kind;
	immutable rightKind = creek.types.typeOf(*state.types, right.typeId).kind;
	if (leftKind == creek.types.TypeKind.pointer || rightKind == creek.types.TypeKind.pointer) {
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable lConv = creek.emit_state.emitConvert(state, left.doirName, left.typeId, u64Id);
		immutable rConv = creek.emit_state.emitConvert(state, right.doirName, right.typeId, u64Id);
		return creek.emit_state.emitBinaryCall(state, u1Type, "std.integer.is_equal", lConv, rConv);
	}
	immutable common = creek.types.usualArithmeticType(*state.types, left.typeId, right.typeId);
	immutable lConv = creek.emit_state.emitConvert(state, left.doirName, left.typeId, common);
	immutable rConv = creek.emit_state.emitConvert(state, right.doirName, right.typeId, common);
	const cmpCallee = creek.types.isFloatKind(creek.types.typeOf(*state.types, common).kind)
		? "std.float.is_equal"
		: "std.integer.is_equal";
	return creek.emit_state.emitBinaryCall(state, u1Type, cmpCallee, lConv, rConv);
}


// --- internal helpers: `doir::` passthrough calls & inference ----------------

private creek.emit_state.EmittedValue emitDirectDoirCall(ref creek.emit_state.EmitState state, const(char)[] doirCallee, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, suffixNode, argNodes, 0);

	immutable isComptimeApi = isDoirComptimeApiPath(doirCallee);
	immutable savedPure = state.emitPureComptime;
	if (isComptimeApi) state.emitPureComptime = true;
	scope(exit) state.emitPureComptime = savedPure;

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds;
	scope(exit) fp.dynarray.free(argIds);
	foreach (argIndex, argNode; fp.dynarray.slice(argNodes)) {
		immutable lowered = emitDoirCallArg(state, doirCallee, argIndex, argNode, depth + 1);
		if (lowered == doir.core.strings.refused || !fp.dynarray.pushBack(argIds, lowered))
			return creek.emit_state.EmittedValue.init;
	}

	const(char)[] effectiveCallee = doirCallee;
	if (doirCallee == "std.attributes.mark" || doirCallee == "std.attributes.has"
		|| doirCallee == "std.attributes.get" || doirCallee == "std.attributes.set") {
		if (fp.dynarray.size(argIds) < 2) return creek.emit_state.EmittedValue.init;
		immutable entType = doir.core.strings.intern(*state.strings, "std.meta.entity");
		immutable tgtEnt = creek.emit_state.emitUnaryCall(state, entType, "std.meta.entity_of", argIds[0]);
		immutable attrEnt = creek.emit_state.emitUnaryCall(state, entType, "std.meta.entity_of", argIds[1]);
		if (tgtEnt == doir.core.strings.refused || attrEnt == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
		argIds[0] = tgtEnt;
		argIds[1] = attrEnt;
		if (doirCallee == "std.attributes.mark") {
			immutable doir.core.strings.StringId[2] markArgs = [tgtEnt, attrEnt];
			if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, entType, doir.core.strings.intern(*state.strings, "std.meta.attributes.mark"), markArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.EmittedValue.init;
			return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
		}
		if (doirCallee == "std.attributes.has") effectiveCallee = "std.meta.attributes.has";
		else if (doirCallee == "std.attributes.get") effectiveCallee = "std.meta.attributes.get";
		else effectiveCallee = "std.meta.attributes.set";
	}

	immutable retType = inferDoirCallReturnType(state, effectiveCallee, fp.dynarray.slice(argNodes), depth + 1);
	immutable retKind = creek.types.typeOf(*state.types, retType).kind;
	immutable isVoid = retKind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_doir_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "_") : inferDoirResultBindingType(state, effectiveCallee, retType);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, doir.core.strings.intern(*state.strings, effectiveCallee), fp.dynarray.slice(argIds)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (isVoid)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, retType, false, true, true);
	return finalizeDoirCallResult(state, resName, retType, isComptimeApi, savedPure);
}

private creek.emit_state.EmittedValue finalizeDoirCallResult(ref creek.emit_state.EmitState state, doir.core.strings.StringId resName, creek.types.TypeId retType, bool isComptimeApi, bool callerPure) {
	immutable retKind = creek.types.typeOf(*state.types, retType).kind;
	if (retKind == creek.types.TypeKind.bool_) {
		immutable u8Type = doir.core.strings.intern(*state.strings, "creek.types.c_bool");
		immutable widened = creek.emit_state.emitUnaryCall(state, u8Type, "std.numbers.widen", resName);
		if (!isComptimeApi || callerPure || state.inComptimeExpr || !state.inFunction)
			return creek.emit_state.EmittedValue(widened, retType, false, false, widened != doir.core.strings.refused);
		immutable runtimeBool = creek.emit_state.emitUnaryCall(state, u8Type, "std.comptime_to_runtime", widened);
		return creek.emit_state.EmittedValue(runtimeBool, retType, false, false, runtimeBool != doir.core.strings.refused);
	}
	if (retKind == creek.types.TypeKind.record && isComptimeApi) {
		auto recordValue = creek.emit_state.EmittedValue(resName, retType, false, false, true);
		recordValue.isComptimeValue = true;
		return recordValue;
	}
	if (!isComptimeApi || callerPure || state.inComptimeExpr || !state.inFunction || retKind == creek.types.TypeKind.doirType)
		return creek.emit_state.EmittedValue(resName, retType, false, false, true);
	if (creek.types.isIntegerKind(retKind) || creek.types.isFloatKind(retKind)) {
		immutable destDoir = creek.emit_state.emitTypeName(state, retType);
		immutable crossed = creek.emit_state.emitUnaryCall(state, destDoir, "std.comptime_to_runtime", resName);
		return creek.emit_state.EmittedValue(crossed, retType, false, false, crossed != doir.core.strings.refused);
	}
	return creek.emit_state.EmittedValue(resName, retType, false, false, true);
}

private doir.core.strings.StringId emitDoirCallArg(ref creek.emit_state.EmitState state, const(char)[] doirCallee, size_t argIndex, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	const rawText = creek.emit_types.cstTrimmedText(state, argNode);
	if (rawText.length >= 2 && rawText[0] == '"') {
		fp.string.String decoded;
		scope(exit) fp.string.free(decoded);
		if (creek.emit_types.decodeAdjacentStrings(state, argNode, decoded)) {
			immutable litConst = creek.emit_state.freshName(state, "_dstr_");
			const strType = fp.string.startsWith(doirCallee, "compiler.builder.string_")
				? "compiler.byte_pointer"
				: "std.c_string";
			immutable litId = doir.core.strings.intern(*state.strings, fp.string.slice(decoded));
			if (doir.core.builders.pushConstant(state.activeBlock, litConst, doir.core.strings.intern(*state.strings, strType), doir.core.components.ast.bytesConstant(litId)) != ecrs.registry.invalidEntity)
				return litConst;
		}
	}
	if (expectsRawEntityOrSymbolArg(doirCallee, argIndex)) {
		immutable fieldRef = tryResolveRecordFieldDoirRef(state, rawText);
		if (fieldRef != doir.core.strings.unnamed) return fieldRef;
		auto sym = creek.emit_state.lookupSymbol(state, rawText);
		if (sym !is null && (sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.globalSlot || sym.kind == creek.emit_state.SymbolKind.localSlot || sym.kind == creek.emit_state.SymbolKind.doirSymbol || sym.kind == creek.emit_state.SymbolKind.enumConstant || sym.kind == creek.emit_state.SymbolKind.comptimeConstant)) {
			if (!creek.emit_state.materializeExternSymbol(state, *sym)) return doir.core.strings.refused;
			if (fp.string.size(sym.doirName) > 0)
				return doir.core.strings.intern(*state.strings, fp.string.slice(sym.doirName));
		}
		size_t nsIndex = 0;
		fp.string.String nsDot;
		scope(exit) fp.string.free(nsDot);
		if (creek.emit_ns.resolveKnownNamespacePrefix(state, rawText, nsIndex, nsDot) && nsIndex < fp.dynarray.size(state.namespaces)) {
			const nsPath = fp.string.slice(state.namespaces[nsIndex].doirPath);
			if (nsPath.length > 0) return doir.core.strings.intern(*state.strings, nsPath);
		}
	}
	immutable maybeType = tryResolveTypeArg(state, rawText, argNode, depth + 1);
	if (maybeType != creek.types.invalidType) {
		immutable typeDoir = creek.emit_state.emitTypeName(state, maybeType);
		if (fp.string.startsWith(doirCallee, "std.meta.attributes.") && argIndex == 1 && typeDoir != doir.core.strings.refused)
			return creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.meta.entity"), "std.meta.entity_of", typeDoir);
		return typeDoir;
	}
	if ((fp.string.startsWith(doirCallee, "std.attributes.") || fp.string.startsWith(doirCallee, "std.meta.attributes.")) && argIndex == 1) {
		const doirSym = creek.emit_state.lookupSymbol(state, rawText);
		if (doirSym !is null && doirSym.kind == creek.emit_state.SymbolKind.doirSymbol && fp.string.size(doirSym.doirName) > 0) {
			immutable symDoir = doir.core.strings.intern(*state.strings, fp.string.slice(doirSym.doirName));
			if (fp.string.startsWith(doirCallee, "std.meta.attributes."))
				return creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.meta.entity"), "std.meta.entity_of", symDoir);
			return symDoir;
		}
	}

	if (isDoirComptimeApiPath(doirCallee) && expectsUnsignedIndexArg(doirCallee, argIndex)) {
		auto folded = creek.emit_types.evaluateComptimeOrFold(state, argNode, creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_), depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind == creek.emit_types.ConstantKind.integer) {
			immutable idxConst = creek.emit_state.freshName(state, "_didx_");
			const idxType = fp.string.startsWith(doirCallee, "compiler.") ? "compiler.u64" : "std.pointer_sized";
			if (doir.core.builders.pushConstant(state.activeBlock, idxConst, doir.core.strings.intern(*state.strings, idxType), doir.core.components.ast.integerConstant(cast(ulong) folded.signedValue)) != ecrs.registry.invalidEntity)
				return idxConst;
		}
	}
	immutable emittedArg = creek.emit_expr.emitRvalue(state, argNode, depth + 1);
	return emittedArg.valid ? emittedArg.doirName : doir.core.strings.refused;
}

private doir.core.strings.StringId tryResolveRecordFieldDoirRef(ref creek.emit_state.EmitState state, const(char)[] rawText) {
	size_t dotPos = fp.pointer.notFound;
	foreach (index, byteChar; rawText) {
		if (byteChar == '.') { dotPos = index; break; }
	}
	if (dotPos == fp.pointer.notFound || dotPos == 0 || dotPos + 1 >= rawText.length)
		return doir.core.strings.unnamed;
	const recText = rawText[0 .. dotPos];
	const fieldName = rawText[dotPos + 1 .. $];
	creek.types.TypeId recId = creek.emit_state.lookupTypedef(state, recText);
	if (recId == creek.types.invalidType) recId = creek.emit_state.lookupTag(state, recText);
	if (recId == creek.types.invalidType || creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.record)
		return doir.core.strings.unnamed;
	if (creek.types.findField(*state.types, recId, fieldName) == fp.pointer.notFound)
		return doir.core.strings.unnamed;
	immutable recDoir = creek.types.ensureDoirType(*state.types, recId, state.typesBlock, *state.strings);
	if (recDoir == doir.core.strings.refused) return doir.core.strings.unnamed;
	const joined = fp.string.joined(doir.core.strings.text(*state.strings, recDoir), ".", fieldName);
	if (joined.isNull) return doir.core.strings.unnamed;
	auto owned = cast(fp.string.String) joined.get;
	scope(exit) fp.string.free(owned);
	return doir.core.strings.intern(*state.strings, fp.string.slice(owned));
}

private creek.types.TypeId tryResolveTypeArg(ref creek.emit_state.EmitState state, const(char)[] rawText, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	if (fp.string.startsWith(rawText, "type(") || fp.string.startsWith(rawText, "_Type("))
		return creek.emit_comptime.resolveTypeExpression(state, argNode, depth);
	if (fp.string.startsWith(rawText, "typeof(") || fp.string.startsWith(rawText, "typeof_unqual(")) {
		immutable savedRoot = state.cstRoot;
		auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, rawText, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
		if (reparsed.ok) {
			state.cstRoot = reparsed.root;
			scope(exit) state.cstRoot = savedRoot;
			immutable tnNode = creek.emit_types.findDirectChild(state, reparsed.root, state.grammar.rules.typeName);
			immutable resolved = creek.emit_types.resolveTypeName(state, tnNode, depth + 1);
			if (resolved != creek.types.invalidType) return resolved;
		}
	}
	const(char)[] tagQuery = rawText;
	if (fp.string.startsWith(tagQuery, "struct ")) tagQuery = tagQuery[7 .. $];
	else if (fp.string.startsWith(tagQuery, "union ")) tagQuery = tagQuery[6 .. $];
	else if (fp.string.startsWith(tagQuery, "enum ")) tagQuery = tagQuery[5 .. $];
	while (tagQuery.length > 0 && (tagQuery[0] == ' ' || tagQuery[0] == '\t')) tagQuery = tagQuery[1 .. $];
	if (tagQuery.length != rawText.length) {
		immutable tagged = creek.emit_state.lookupTag(state, tagQuery);
		if (tagged != creek.types.invalidType) return tagged;
	}
	immutable asTypedef = creek.emit_state.lookupTypedef(state, rawText);
	if (asTypedef != creek.types.invalidType) return asTypedef;
	if (creek.emit_state.lookupSymbol(state, rawText) is null) {
		immutable asTag = creek.emit_state.lookupTag(state, rawText);
		if (asTag != creek.types.invalidType) return asTag;
	}
	return resolveBuiltinScalarName(state, rawText);
}

private creek.types.TypeId resolveBuiltinScalarName(ref const creek.emit_state.EmitState state, const(char)[] text) {
	if (text == "int") return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (text == "unsigned int") return creek.types.builtinType(*state.types, creek.types.TypeKind.uint_);
	if (text == "long") return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
	if (text == "unsigned long") return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	if (text == "short") return creek.types.builtinType(*state.types, creek.types.TypeKind.short_);
	if (text == "char") return creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
	if (text == "bool") return creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	if (text == "float") return creek.types.builtinType(*state.types, creek.types.TypeKind.float_);
	if (text == "double") return creek.types.builtinType(*state.types, creek.types.TypeKind.double_);
	if (text == "void") return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	return creek.types.invalidType;
}

private bool isDoirComptimeApiPath(const(char)[] path) @safe {
	return fp.string.startsWith(path, "std.meta.") || fp.string.startsWith(path, "std.attributes.")
		|| fp.string.startsWith(path, "std.types.") || fp.string.startsWith(path, "std.functions.")
		|| fp.string.startsWith(path, "std.diagnostics.") || fp.string.startsWith(path, "compiler.");
}

private bool expectsRawEntityOrSymbolArg(const(char)[] path, size_t argIndex) @safe {
	if (argIndex != 0) return false;
	return path == "std.meta.entity_of" || fp.string.startsWith(path, "std.attributes.")
		|| fp.string.startsWith(path, "std.functions.");
}

private bool expectsUnsignedIndexArg(const(char)[] path, size_t argIndex) @safe {
	if (fp.string.endsWith(path, ".query_at") && argIndex == 2) return true;
	if (fp.string.endsWith(path, ".query_at_by_id") && argIndex == 2) return true;
	if (fp.string.endsWith(path, ".parameter") && argIndex == 1) return true;
	if (fp.string.endsWith(path, ".member") && argIndex == 1) return true;
	if (fp.string.endsWith(path, ".argument") && argIndex == 1) return true;
	if (fp.string.endsWith(path, ".statement") && argIndex == 1) return true;
	if (fp.string.endsWith(path, ".string_from_u64") && argIndex == 0) return true;
	return false;
}

private doir.core.strings.StringId inferDoirResultBindingType(ref creek.emit_state.EmitState state, const(char)[] path, creek.types.TypeId retType) {
	if (fp.string.endsWith(path, ".has") || fp.string.endsWith(path, ".string_equal") || fp.string.contains(path, ".is_"))
		return doir.core.strings.intern(*state.strings, "std.numbers.u1");
	if (isDoirComptimeApiPath(path))
		return creek.emit_state.emitTypeName(state, retType);
	return doir.core.strings.intern(*state.strings, "_");
}

private bool isDoirBoolReturnPath(const(char)[] path) @safe {
	return fp.string.endsWith(path, ".has") || fp.string.endsWith(path, ".string_equal") || fp.string.contains(path, ".is_");
}

private bool isDoirCountReturnPath(const(char)[] path) @safe {
	return fp.string.endsWith(path, ".query_count") || fp.string.endsWith(path, ".query_count_by_id")
		|| fp.string.endsWith(path, ".parameter_count") || fp.string.endsWith(path, ".argument_count")
		|| fp.string.endsWith(path, ".member_count") || fp.string.endsWith(path, ".size_bits")
		|| fp.string.endsWith(path, ".align_bits") || fp.string.endsWith(path, ".stride_bits")
		|| fp.string.endsWith(path, ".id_of_type") || fp.string.endsWith(path, ".id_of_name");
}

private bool isDoirEntityReturnPath(const(char)[] path) @safe {
	return fp.string.endsWith(path, ".entity_of") || fp.string.endsWith(path, ".query_at") || fp.string.endsWith(path, ".query_at_by_id")
		|| fp.string.endsWith(path, ".parameter") || fp.string.endsWith(path, ".member")
		|| fp.string.endsWith(path, ".return_type") || fp.string.endsWith(path, ".argument")
		|| fp.string.endsWith(path, ".parent") || fp.string.endsWith(path, ".active_target")
		|| fp.string.endsWith(path, ".mark")
		|| fp.string.startsWith(path, "std.meta.builder.") || fp.string.startsWith(path, "compiler.builder.create_");
}

private bool isDoirVoidReturnPath(const(char)[] path) @safe {
	return fp.string.endsWith(path, ".assert") || fp.string.endsWith(path, ".error") || fp.string.endsWith(path, ".warning")
		|| fp.string.endsWith(path, ".info") || fp.string.endsWith(path, ".bind_pass") || fp.string.startsWith(path, "std.functions.");
}

private creek.types.TypeId inferDoirCallReturnType(ref creek.emit_state.EmitState state, const(char)[] path, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	if (isDoirBoolReturnPath(path))
		return creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	if (isDoirCountReturnPath(path))
		return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	if ((fp.string.endsWith(path, ".get") || fp.string.endsWith(path, ".set")) && argNodes.length >= 2) {
		immutable attrType = tryResolveTypeArg(state, creek.emit_types.cstTrimmedText(state, argNodes[1]), argNodes[1], depth);
		if (attrType != creek.types.invalidType) return attrType;
	}
	if (isDoirEntityReturnPath(path))
		return creek.types.makeDoirType(*state.types, "std.meta.entity");
	if (fp.string.endsWith(path, ".this_file"))
		return creek.types.makeDoirType(*state.types, "compiler.level");
	if (fp.string.endsWith(path, ".name_of"))
		return creek.types.makeDoirType(*state.types, "std.c_string");
	if (fp.string.endsWith(path, ".string_concat") || fp.string.endsWith(path, ".string_from_u64"))
		return creek.types.makeDoirType(*state.types, "compiler.byte_pointer");
	if (isDoirVoidReturnPath(path))
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
}

private creek.types.TypeId inferDoirValueType(ref creek.emit_state.EmitState state, const(char)[] path) {
	if (fp.string.startsWith(path, "std.meta.") || fp.string.startsWith(path, "compiler.attributes."))
		return creek.types.makeDoirType(*state.types, "std.meta.entity");
	return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting `argument_expression` CST nodes inside a call suffix
private void collectArgNodes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.argumentExpression) {
		cast(void) fp.dynarray.pushBack(output, node);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectArgNodes(state, child, output, depth + 1);
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// `doir::` passthrough, `language "doir"`, foreign `LanguageBlock`, and `unittest` lower cleanly into the shared ECRS store.
	static import creek.syntax.grammar;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek), "grammar loads");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "types initialize");
	auto root = doir.core.builders.createRoot(store);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "state initializes");
	state.includeUnittests = true;

	const source =
		"language \"doir\" { my_val : creek.types.c_int = 7 }\n" ~
		"language \"glsl\" { vec4 main() { return vec4(1.0); } }\n" ~
		"unittest \"basic\" { creek::expect(1); }\n";
	auto parsed = creek.syntax.grammar.parseInto(grammar, store, source);
	assert(parsed.ok, "interop snippet parses");
	state.cstRoot = parsed.root;
	assert(creek.emit_stmt.emitTranslationUnit(state, parsed.root), "interop snippet emits");
	assert(fp.dynarray.size(state.unittests) == 1, "one unittest recorded");
	assert(fp.string.slice(state.unittests[0].displayName) == "basic", "unittest display name preserved");
}
