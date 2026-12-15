/// Statement, block, declaration, function, and translation-unit lowering over `libparse` CSTs (`SYN-Typedef`, `CK-Store`).
module creek.emit_stmt;

static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_expr;
static import creek.emit_init;
static import creek.emit_interop;
static import creek.emit_ns;
static import creek.emit_state;
static import creek.emit_types;
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public entry points -----------------------------------------------------

/// Scans `tuRoot` before lowering and records every non-static function definition and global variable definition in `state.definedAcrossUnits` so forward cross-TU `extern` references resolve cleanly.
///
/// Params:
///   state = Emitter state.
///   tuRoot = `translation_unit` CST root entity in `state.store`.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int shared_fn(void) { return 1; } static int priv(void) { return 2; }");
/// assert(collectUnitDefinedSymbols(state, parsed.root));
/// assert(creek.emit_state.isDefinedAcrossUnits(state, "shared_fn"));
/// assert(!creek.emit_state.isDefinedAcrossUnits(state, "priv"));
/// ---
bool collectUnitDefinedSymbols(ref creek.emit_state.EmitState state, ecrs.registry.EntityId tuRoot) @trusted {
	state.cstRoot = tuRoot;
	return collectDefinedSymbolsInContainer(state, tuRoot, "");
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting cross-TU defined symbols across top-level and nested namespaces
private bool collectDefinedSymbolsInContainer(ref creek.emit_state.EmitState state, ecrs.registry.EntityId containerNode, const(char)[] nsPrefix, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	foreach (extNode; parse.cst.childrenOf(*state.store, containerNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, extNode).ruleId != rules.externalDeclaration) continue;
		foreach (child; parse.cst.childrenOf(*state.store, extNode)) {
			immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (rule == rules.namespaceDeclaration) {
				if (!collectDefinedSymbolsFromNamespace(state, child, nsPrefix, depth + 1)) return false;
			} else if (rule == rules.functionDefinition) {
				immutable specNode = creek.emit_types.findDirectChild(state, child, rules.declarationSpecifiers);
				immutable declNode = creek.emit_types.findDirectChild(state, child, rules.declarator);
				if (specNode != ecrs.registry.invalidEntity && declNode != ecrs.registry.invalidEntity && !specHasStorageWord(state, specNode, "static")) {
					const name = extractDeclaratorNameCst(state, declNode);
					if (name.length > 0 && !registerCrossUnitQualified(state, nsPrefix, name)) return false;
				}
			} else if (rule == rules.declaration) {
				immutable specNode = creek.emit_types.findDirectChild(state, child, rules.declarationSpecifiers);
				if (specNode == ecrs.registry.invalidEntity) continue;
				if (specHasStorageWord(state, specNode, "static") || specHasStorageWord(state, specNode, "extern") || specHasStorageWord(state, specNode, "typedef"))
					continue;
				fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
				scope(exit) fp.dynarray.free(initDecls);
				collectInitDeclarators(state, child, initDecls);
				foreach (initDecl; fp.dynarray.slice(initDecls)) {
					immutable declNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
					if (declNode == ecrs.registry.invalidEntity || declaratorLooksLikeFunctionCst(state, declNode)) continue;
					const name = extractDeclaratorNameCst(state, declNode);
					if (name.length > 0 && !registerCrossUnitQualified(state, nsPrefix, name)) return false;
				}
			}
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, descending into `namespace a::b { ... }` for cross-TU symbol pre-scan
private bool collectDefinedSymbolsFromNamespace(ref creek.emit_state.EmitState state, ecrs.registry.EntityId nsNode, const(char)[] parentPrefix, size_t depth) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, nsNode);
	if (!fp.string.contains(raw, "{")) return true;
	immutable qualNode = creek.emit_types.findDirectChild(state, nsNode, state.grammar.rules.qualifiedIdentifier);
	if (qualNode == ecrs.registry.invalidEntity) return true;
	const pathText = creek.emit_types.extractIdentifierText(state, qualNode);
	fp.string.String joined;
	scope(exit) fp.string.free(joined);
	if (parentPrefix.length > 0 && !fp.string.startsWith(pathText, "::")) {
		if (!fp.string.concatenate(joined, parentPrefix) || !fp.string.concatenate(joined, "."))
			return false;
	}
	size_t pos = fp.string.startsWith(pathText, "::") ? 2 : 0;
	while (pos < pathText.length) {
		size_t colonPos = pos;
		while (colonPos + 1 < pathText.length && !(pathText[colonPos] == ':' && pathText[colonPos + 1] == ':')) ++colonPos;
		immutable end = (colonPos + 1 < pathText.length && pathText[colonPos] == ':' && pathText[colonPos + 1] == ':') ? colonPos : pathText.length;
		if (fp.string.size(joined) > 0 && fp.string.slice(joined)[$ - 1] != '.')
			if (!fp.string.concatenate(joined, ".")) return false;
		if (!fp.string.concatenate(joined, pathText[pos .. end])) return false;
		pos = end < pathText.length ? end + 2 : pathText.length;
	}
	return collectDefinedSymbolsInContainer(state, nsNode, fp.string.slice(joined), depth);
}

private bool registerCrossUnitQualified(ref creek.emit_state.EmitState state, const(char)[] nsPrefix, const(char)[] leaf) {
	if (nsPrefix.length == 0)
		return creek.emit_state.registerCrossUnitDef(state, leaf);
	const joined = fp.string.joined(nsPrefix, ".", leaf);
	if (joined.isNull) return false;
	auto owned = cast(fp.string.String) joined.get;
	scope(exit) fp.string.free(owned);
	return creek.emit_state.registerCrossUnitDef(state, fp.string.slice(owned));
}

/// Lowers every `external_declaration` under `tuRoot` into `state.rootBlock`.
/// In `EmitMode.headerModule`, sets `state.unresolvedType = true` and returns false if any declaration references a type undefined in this header (triggering textual `#include` fallback).
///
/// Params:
///   state = Initialized emitter state with `state.cstRoot` set to `tuRoot`.
///   tuRoot = `translation_unit` CST root entity in `state.store`.
///
/// Returns: True on success, or false on error, allocation refusal, or unresolved header type.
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
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.objectFile));
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int add(int a, int b) { return a + b; }");
/// state.cstRoot = parsed.root;
/// assert(emitTranslationUnit(state, parsed.root));
/// ---
bool emitTranslationUnit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId tuRoot) @trusted {
	assert(creek.emit_state.validateInvariants(state), "emit state valid before translation unit");

	state.cstRoot = tuRoot;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, tuRoot)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.externalDeclaration) continue;
		if (!emitExternalDeclaration(state, child)) return false;
	}
	return true;
}

/// Appends the standalone ELF program entry sequence calling `main` and terminating with `std.os.process.exit`.
///
/// Params:
///   state = Emitter state after lowering the translation unit in `EmitMode.executable`.
///
/// Returns: True on success, or false if `main` was not defined or allocation failed.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int main(void) { return 0; }");
/// state.cstRoot = parsed.root;
/// assert(emitTranslationUnit(state, parsed.root));
/// assert(emitProgramEntry(state));
/// ---
bool emitProgramEntry(ref creek.emit_state.EmitState state) {
	if (!state.sawMain)
		return creek.emit_state.failEmit(state, "executable build requires a `main` function");

	state.activeBlock = state.rootBlock;
	state.inFunction = false;
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable u8Doir = doir.core.strings.intern(*state.strings, "std.numbers.u8");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable mainCallee = doir.core.strings.intern(*state.strings, "main");
	immutable rcName = doir.core.strings.intern(*state.strings, "_creek_main_rc");

	if (state.mainTakesArgs) {
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable argcVal = creek.emit_state.emitRuntimeInteger(state, intId, 0UL, creek.emit_state.SignKind.positive);
		immutable charPtrPtr = creek.types.makePointer(*state.types, creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_)));
		immutable argvType = creek.types.ensureDoirType(*state.types, charPtrPtr, state.typesBlock, *state.strings);
		immutable argvNullComp = creek.emit_state.freshName(state, "_c_argv_c_");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.rootBlock, argvNullComp, argvType, doir.core.strings.intern(*state.strings, "std.pointers.null"), emptyArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting argv null");
		immutable argvVal = creek.emit_state.emitUnaryCall(state, argvType, "std.comptime_to_runtime", argvNullComp);
		immutable doir.core.strings.StringId[2] mainArgs = [argcVal, argvVal];
		if (doir.core.builders.pushCall(state.rootBlock, rcName, intDoir, mainCallee, mainArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting main(argc, argv) call");
	} else {
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.rootBlock, rcName, intDoir, mainCallee, emptyArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting main() call");
	}
	immutable statusName = creek.emit_state.emitUnaryCall(state, u8Doir, "std.numbers.truncate", rcName);
	immutable exitCallee = doir.core.strings.intern(*state.strings, "std.os.process.exit");
	immutable doir.core.strings.StringId[1] exitArgs = [statusName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, voidDoir, exitCallee, exitArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting std.os.process.exit");
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering Creek expression block `{ ... tail }` (`CK-Block`)
/// Lowers a Creek `block_expression` in expression position into DOIR `std.run_block` (or labeled/freestanding early-break form).
///
/// Params:
///   state = Emitter state.
///   blockNode = `block_expression` CST entity.
///   labelName = Optional Creek label (`blk:`), empty when unlabeled.
///   expectedType = Optional destination type hint (`invalidType` if unconstrained).
///   depth = Recursion depth counter.
///
/// Returns: Resulting `EmittedValue` with `valid == true` on success.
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
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// assert(!emitBlockExprValue(state, ecrs.registry.invalidEntity, null, creek.types.invalidType).valid);
/// ---
creek.emit_state.EmittedValue emitBlockExprValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, const(char)[] labelName, creek.types.TypeId expectedType, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || blockNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!requireCreekDialect(state, "expression blocks"))
		return creek.emit_state.EmittedValue.init;

	immutable info = creek.emit_types.analyzeControlBody(state, blockNode, labelName, creek.emit_types.ControlAnalysisMode.blockBody, depth + 1);
	immutable hasEarlyBreak = info.hasValueBreak || (labelName.length > 0 && info.hasBareBreak);
	if (hasEarlyBreak)
		return emitBreakableBlockExpr(state, blockNode, labelName, info, expectedType, depth + 1);
	return emitSimpleBlockExpr(state, blockNode, info.tailNode, expectedType, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering Creek expression `if` (`CK-If`)
/// Lowers a Creek `if_expression` (or trailing value-producing `selection_statement`) directly to DOIR `std.if`.
///
/// Params:
///   state = Emitter state.
///   ifNode = `if_expression` or `selection_statement` CST entity.
///   expectedType = Optional destination type hint (`invalidType` if unconstrained).
///   depth = Recursion depth counter.
///
/// Returns: Resulting `EmittedValue` with `valid == true` on success.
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
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// assert(!emitIfExprValue(state, ecrs.registry.invalidEntity, creek.types.invalidType).valid);
/// ---
creek.emit_state.EmittedValue emitIfExprValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId ifNode, creek.types.TypeId expectedType, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || ifNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!requireCreekDialect(state, "expression `if`"))
		return creek.emit_state.EmittedValue.init;
	const rawIf = creek.emit_types.cstTrimmedText(state, ifNode);
	if (fp.string.startsWith(rawIf, "comptime") || fp.string.startsWith(rawIf, "_Comptime"))
		return creek.emit_comptime.emitComptimeExprValue(state, ifNode, expectedType, depth + 1);

	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, ifNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.branchExpression || rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	if (condNode == ecrs.registry.invalidEntity || thenNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed `if` expression");
		return creek.emit_state.EmittedValue.init;
	}
	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth + 1);
	if (!condVal.valid) return creek.emit_state.EmittedValue.init;
	immutable condFlag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	if (condFlag == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (elseNode == ecrs.registry.invalidEntity)
		return emitVoidIfExpr(state, condFlag, thenNode, depth + 1);
	return emitTwoBranchIfExpr(state, condFlag, thenNode, elseNode, expectedType, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering Creek expression loop (`CK-LoopCollect`, `CK-LoopBreak`, `CK-LoopMix`)
/// Lowers a Creek `loop_expression` (or value-position `iteration_statement`) as either a value-collecting loop (`CK-LoopCollect`), a `break expr;` loop (`CK-LoopBreak`), or a void loop.
///
/// Params:
///   state = Emitter state.
///   loopNode = `loop_expression` or `iteration_statement` CST entity.
///   labelName = Optional Creek loop label (`outer:`), empty when unlabeled.
///   expectedType = Destination type hint (`array(T, N)` for inline fixed array, `pointer(T)` for heap, or `invalidType`).
///   destArraySlot = Stack slot pointer when collecting directly into a fixed `T[N]` local array (`unnamed` otherwise).
///   depth = Recursion depth counter.
///
/// Returns: Resulting `EmittedValue` with `valid == true` on success.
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
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// assert(!emitLoopExprValue(state, ecrs.registry.invalidEntity, null, creek.types.invalidType, doir.core.strings.unnamed).valid);
/// ---
creek.emit_state.EmittedValue emitLoopExprValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId loopNode, const(char)[] labelName, creek.types.TypeId expectedType, doir.core.strings.StringId destArraySlot, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || loopNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!requireCreekDialect(state, "expression loops"))
		return creek.emit_state.EmittedValue.init;

	immutable parts = extractLoopParts(state, loopNode);
	if (parts.bodyNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed loop expression");
		return creek.emit_state.EmittedValue.init;
	}
	immutable info = analyzeLoopWithHeader(state, parts, labelName, depth + 1);
	immutable isCollect = info.hasTailValue || info.hasValueContinue;
	if (isCollect && info.hasValueBreak) {
		cast(void) creek.emit_state.failEmit(state, "loop cannot both collect iteration values and `break` with a value (CK-LoopMix)");
		return creek.emit_state.EmittedValue.init;
	}
	if (isCollect)
		return emitCollectingLoop(state, parts, info, labelName, expectedType, destArraySlot, depth + 1);
	immutable elseType = parts.elseNode != ecrs.registry.invalidEntity
		? inferIfBranchForEmit(state, parts.elseNode, depth + 1)
		: creek.types.invalidType;
	immutable hasValueElse = elseType != creek.types.invalidType
		&& creek.types.typeOf(*state.types, elseType).kind != creek.types.TypeKind.void_;
	if (info.hasValueBreak || hasValueElse)
		return emitBreakValueLoop(state, parts, info, labelName, expectedType, depth + 1);
	if (!emitVoidLoopWithParts(state, parts, labelName, depth + 1))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering Creek `labeled_expression` (`blk: { ... }` / `outer: for (...)`)
/// Lowers a Creek `labeled_expression` (`label: loop_expression` or `label: block_expression`) in expression position.
///
/// Params:
///   state = Emitter state.
///   labeledNode = `labeled_expression` CST entity.
///   expectedType = Optional destination type hint.
///   destArraySlot = Optional stack array slot for fixed-array loop collection (`unnamed` otherwise).
///   depth = Recursion depth counter.
///
/// Returns: Resulting `EmittedValue` with `valid == true` on success.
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
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// assert(!emitLabeledExprValue(state, ecrs.registry.invalidEntity, creek.types.invalidType, doir.core.strings.unnamed).valid);
/// ---
creek.emit_state.EmittedValue emitLabeledExprValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId labeledNode, creek.types.TypeId expectedType, doir.core.strings.StringId destArraySlot, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || labeledNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!requireCreekDialect(state, "labeled expressions"))
		return creek.emit_state.EmittedValue.init;

	const rules = &state.grammar.rules;
	const labelName = creek.emit_types.extractLabeledExprName(state, labeledNode);
	foreach (child; parse.cst.childrenOf(*state.store, labeledNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockExpression) return emitBlockExprValue(state, child, labelName, expectedType, depth + 1);
		if (rule == rules.loopExpression) return emitLoopExprValue(state, child, labelName, expectedType, destArraySlot, depth + 1);
	}
	cast(void) creek.emit_state.failEmit(state, "malformed labeled expression");
	return creek.emit_state.EmittedValue.init;
}

/// Lowers one `external_declaration` CST node into `state.rootBlock` (entry point for `creek.emit_comptime` splicing).
///
/// Params:
///   state = Emitter state.
///   extNode = `external_declaration` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitExternalDeclarationNode(state, ecrs.registry.invalidEntity));
/// ---
bool emitExternalDeclarationNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId extNode) @trusted {
	if (extNode == ecrs.registry.invalidEntity) return true;
	return emitExternalDeclaration(state, extNode);
}

// bounded: `creek.emit_state.maxEmitDepth`, statement entry point for `creek.emit_comptime` splicing
/// Lowers one `statement` CST node into `state.activeBlock` (entry point for `creek.emit_comptime` splicing).
///
/// Params:
///   state = Emitter state.
///   node = `statement` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitStatementNode(state, ecrs.registry.invalidEntity));
/// ---
bool emitStatementNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity) return true;
	return emitStatement(state, node, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a deferred `comptime if` inside a parameterized function directly to DOIR `std.if`
/// Lowers a `comptime if` inside a parameterized function body onto DOIR `std.if` with a pure-comptime `u1` condition (`C-Splice`).
///
/// Params:
///   state = Emitter state.
///   ifNode = `if_expression` or `selection_statement` CST entity.
///   expectedType = Optional destination type hint.
///   depth = Recursion depth counter.
///
/// Returns: Resulting `EmittedValue` with `valid == true` on success.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitComptimeDoirIfExpr(state, ecrs.registry.invalidEntity, creek.types.invalidType).valid);
/// ---
creek.emit_state.EmittedValue emitComptimeDoirIfExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId ifNode, creek.types.TypeId expectedType, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || ifNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, ifNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.branchExpression || rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	if (condNode == ecrs.registry.invalidEntity || thenNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	immutable savedPure = state.emitPureComptime;
	state.emitPureComptime = true;
	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth + 1);
	if (!condVal.valid) {
		state.emitPureComptime = savedPure;
		return creek.emit_state.EmittedValue.init;
	}
	immutable condFlag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	state.emitPureComptime = savedPure;
	if (condFlag == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (elseNode == ecrs.registry.invalidEntity)
		return emitVoidIfExpr(state, condFlag, thenNode, depth + 1);
	return emitTwoBranchIfExpr(state, condFlag, thenNode, elseNode, expectedType, depth + 1);
}


// --- top-level declarations --------------------------------------------------

private bool emitExternalDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId extNode) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, extNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.namespaceDeclaration)
			return creek.emit_ns.emitNamespaceDeclaration(state, child, 0);
		if (childRule == rules.usingDeclaration)
			return creek.emit_ns.emitUsingDeclaration(state, child, 0);
		if (childRule == rules.importDeclaration)
			return creek.emit_interop.emitImportDeclaration(state, child);
		if (childRule == rules.languageBlock)
			return creek.emit_interop.emitLanguageBlock(state, child, 0);
		if (childRule == rules.unittestDeclaration)
			return creek.emit_interop.emitUnittestDeclaration(state, child);
		if (childRule == rules.comptimeTopItem)
			return creek.emit_comptime.emitComptimeTopItem(state, child, 0);
		if (childRule == rules.staticAssertDeclaration)
			return creek.emit_types.evaluateStaticAssert(state, child);
		if (childRule == rules.functionDefinition)
			return emitFunctionDefinition(state, child);
		if (childRule == rules.declaration)
			return emitFileDeclaration(state, child);
		if (childRule == rules.standaloneTypeDefinition)
			return creek.emit_types.resolveStandaloneTypeDef(state, child, 0) != creek.types.invalidType;
	}
	return true;
}

private bool emitFileDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode) @trusted {
	const rules = &state.grammar.rules;
	immutable saNode = creek.emit_types.findDirectChild(state, declNode, rules.staticAssertDeclaration);
	if (saNode != ecrs.registry.invalidEntity)
		return creek.emit_types.evaluateStaticAssert(state, saNode);
	immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return true;
	creek.emit_ns.DeclAttrInfo attrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(attrs);
	creek.emit_ns.extractDeclAttrs(state, declNode, attrs);
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, declNode, rawAttrs);
	creek.emit_attr.stripSpecTypeTransformers(state, specNode, rawAttrs);
	immutable layoutHints = creek.emit_attr.extractLayoutHints(state, fp.dynarray.slice(rawAttrs));

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
	scope(exit) fp.dynarray.free(initDecls);
	collectInitDeclarators(state, declNode, initDecls);

	bool pushedPrebind = false;
	if (fp.dynarray.size(initDecls) == 1) {
		immutable firstDecl = creek.emit_types.findDirectChild(state, initDecls[0], rules.declarator);
		if (declaratorLooksLikeFunctionCst(state, firstDecl)) {
			if (!creek.emit_state.pushScope(state)) return false;
			pushedPrebind = true;
			if (!creek.emit_comptime.prebindFunctionTypeParams(state, firstDecl)) {
				creek.emit_state.popScope(state);
				return false;
			}
		}
	}
	immutable enumHint = (fp.dynarray.size(initDecls) == 0 && fp.dynarray.size(rawAttrs) > 0)
		? creek.emit_types.EnumAttrHint.attributed
		: creek.emit_types.EnumAttrHint.plain;
	auto spec = creek.emit_types.resolveDeclSpecifiers(state, specNode, 0, enumHint);
	if (!spec.ok) {
		if (pushedPrebind) creek.emit_state.popScope(state);
		if (state.unresolvedType) return false;
		return creek.emit_state.failEmit(state, "invalid file-scope declaration specifiers");
	}
	if (layoutHints.alignBytes > spec.alignBytes) spec.alignBytes = layoutHints.alignBytes;
	if (attrs.isCxxClass && spec.baseType != creek.types.invalidType
		&& creek.types.typeOf(*state.types, spec.baseType).kind == creek.types.TypeKind.record)
		creek.types.markCxxClass(*state.types, spec.baseType);
	if (fp.dynarray.size(initDecls) == 0 && spec.baseType != creek.types.invalidType)
		return applyTagOnlyDeclAttrs(state, spec.baseType, fp.dynarray.slice(rawAttrs), layoutHints);
	if (pushedPrebind)
		return emitPreboundFilePrototype(state, spec, initDecls[0], attrs, fp.dynarray.slice(rawAttrs));

	foreach (initDecl; fp.dynarray.slice(initDecls)) {
		if (!emitFileInitDeclarator(state, spec, initDecl, attrs, fp.dynarray.slice(rawAttrs))) return false;
	}
	return true;
}

private bool applyTagOnlyDeclAttrs(ref creek.emit_state.EmitState state, creek.types.TypeId baseType, const(creek.emit_attr.RawAttribute)[] rawAttrs, creek.emit_attr.LayoutHints layoutHints) {
	if (creek.types.typeOf(*state.types, baseType).kind == creek.types.TypeKind.record) {
		if (layoutHints.isPacked || layoutHints.alignBytes > 0) {
			immutable packMode = layoutHints.isPacked ? creek.types.RecordPackMode.packed : creek.types.RecordPackMode.natural;
			if (!creek.types.applyRecordLayoutModifiers(*state.types, baseType, state.typesBlock, *state.strings, packMode, layoutHints.alignBytes))
				return creek.emit_state.failEmit(state, "out of memory applying record layout modifiers");
		}
		if (rawAttrs.length == 0) return true;
		if (!creek.emit_attr.registerRecordAttrSpec(state, rawAttrs, baseType)) return false;
		immutable recDoir = creek.types.ensureDoirType(*state.types, baseType, state.typesBlock, *state.strings);
		return creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.type_, recDoir);
	}
	if (rawAttrs.length == 0) return true;
	immutable enumDoir = creek.types.ensureDoirType(*state.types, baseType, state.typesBlock, *state.strings);
	return creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.type_, enumDoir);
}

private bool emitPreboundFilePrototype(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ecrs.registry.EntityId initDecl, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs) @trusted {
	immutable declNode = creek.emit_types.findDirectChild(state, initDecl, state.grammar.rules.declarator);
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType, 0, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	creek.emit_state.popScope(state);
	if (!resolved.ok) return state.unresolvedType ? false : creek.emit_state.failEmit(state, "invalid file-scope declarator");
	const nameSlice = fp.string.slice(resolved.name);
	if (nameSlice.length == 0) return true;
	if (spec.isTypedef)
		return emitAttributedTypedef(state, nameSlice, resolved.fullType, resolved.topQuals, initDecl, declNode, rawAttrs);
	creek.types.TypeId fullType = resolved.fullType;
	if (spec.isComptime && creek.types.typeOf(*state.types, fullType).kind == creek.types.TypeKind.function_
		&& creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, fullType).inner).kind != creek.types.TypeKind.type_)
		fullType = creek.types.withFunctionStage(*state.types, fullType, creek.types.FunctionStage.alwaysComptime);
	return registerFunctionPrototype(state, spec, nameSlice, fullType, initDecl, attrs);
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting init_declarator list
private void collectInitDeclarators(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.initDeclarator)
			cast(void) fp.dynarray.pushBack(output, child);
		else if (rule != rules.declarationSpecifiers && rule != rules.initializer)
			collectInitDeclarators(state, child, output, depth + 1);
	}
}

private bool emitFileInitDeclarator(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ecrs.registry.EntityId initDecl, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs) @trusted {
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
	if (declNode == ecrs.registry.invalidEntity) return true;
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType, 0, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok) {
		if (state.unresolvedType) return false;
		return creek.emit_state.failEmit(state, "invalid file-scope declarator");
	}
	const nameSlice = fp.string.slice(resolved.name);
	if (nameSlice.length == 0) return true;
	if (spec.isTypedef)
		return emitAttributedTypedef(state, nameSlice, resolved.fullType, resolved.topQuals, initDecl, declNode, rawAttrs);

	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) combinedAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(combinedAttrs);
	collectDeclaratorAttrs(state, initDecl, declNode, rawAttrs, combinedAttrs);
	immutable declHints = creek.emit_attr.extractLayoutHints(state, fp.dynarray.slice(combinedAttrs));
	creek.emit_types.DeclSpecResult effectiveSpec = spec;
	if (declHints.alignBytes > effectiveSpec.alignBytes) effectiveSpec.alignBytes = declHints.alignBytes;

	immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
	creek.types.TypeId fullType = resolved.fullType;
	immutable isTypeVar = fullType != creek.types.invalidType && creek.types.typeOf(*state.types, fullType).kind == creek.types.TypeKind.type_;
	if ((effectiveSpec.isComptime && creek.types.typeOf(*state.types, fullType).kind != creek.types.TypeKind.function_) || isTypeVar)
		return creek.emit_comptime.emitComptimeDecl(state, effectiveSpec, nameSlice, fullType, initNode, creek.emit_comptime.ComptimeDeclScope.file_);
	if (effectiveSpec.isAuto && !effectiveSpec.hasTypeSpec) {
		if (initNode == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "`auto` declaration requires an initializer");
		fullType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode));
		if (fullType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "cannot deduce type for `auto` declaration");
	}
	immutable typeKind = creek.types.typeOf(*state.types, fullType).kind;
	if (typeKind == creek.types.TypeKind.function_) {
		if (effectiveSpec.isComptime && creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, fullType).inner).kind != creek.types.TypeKind.type_)
			fullType = creek.types.withFunctionStage(*state.types, fullType, creek.types.FunctionStage.alwaysComptime);
		return registerFunctionPrototype(state, effectiveSpec, nameSlice, fullType, initDecl, attrs);
	}
	if (effectiveSpec.isExtern && initNode == ecrs.registry.invalidEntity)
		return registerExternGlobal(state, effectiveSpec, nameSlice, fullType, resolved.topQuals, initDecl, attrs);
	return emitGlobalVariable(state, effectiveSpec, nameSlice, fullType, resolved.topQuals, initNode, attrs, fp.dynarray.slice(combinedAttrs));
}

private bool emitAttributedTypedef(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId targetType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initDecl, ecrs.registry.EntityId declNode, const(creek.emit_attr.RawAttribute)[] baseAttrs) @trusted {
	if (!creek.emit_state.registerTypedef(state, nameSlice, targetType, topQuals))
		return false;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) combined;
	scope(exit) creek.emit_attr.freeRawAttributes(combined);
	collectDeclaratorAttrs(state, initDecl, declNode, baseAttrs, combined);
	if (fp.dynarray.size(combined) == 0) return true;
	immutable targetDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	immutable aliasId = creek.emit_state.freshName(state, "_c_ta_");
	immutable typeKeyword = doir.core.strings.intern(*state.strings, "type");
	immutable doir.core.strings.StringId[1] copyArgs = [targetDoir];
	if (doir.core.builders.pushCall(state.rootBlock, aliasId, typeKeyword, doir.core.strings.intern(*state.strings, "std.types.distinct_copy"), copyArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting attributed typedef");
	return creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(combined), creek.types.AttrTarget.typeAlias, aliasId);
}

private void collectDeclaratorAttrs(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId initDecl, ecrs.registry.EntityId declNode, const(creek.emit_attr.RawAttribute)[] baseAttrs, ref fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) output) @trusted {
	foreach (ref item; baseAttrs) {
		creek.emit_attr.RawAttribute cloned;
		cloned.token = fp.string.clone(fp.string.slice(item.token)).get(fp.string.String.init);
		cloned.argsText = fp.string.clone(fp.string.slice(item.argsText)).get(fp.string.String.init);
		cloned.hasArgs = item.hasArgs;
		cloned.isGnu = item.isGnu;
		if (!fp.dynarray.pushBack(output, cloned)) {
			fp.string.free(cloned.token);
			fp.string.free(cloned.argsText);
		}
	}
	if (initDecl != ecrs.registry.invalidEntity)
		creek.emit_attr.collectAttributes(state, initDecl, output, creek.emit_attr.AttrScanMode.directOnly, 0);
	appendDirectDeclAttrs(state, declNode, output);
}

private void appendDirectDeclAttrs(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, ref fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) output) @trusted {
	if (declNode == ecrs.registry.invalidEntity) return;
	immutable direct = creek.emit_types.findDirectChild(state, declNode, state.grammar.rules.directDeclarator);
	if (direct != ecrs.registry.invalidEntity)
		creek.emit_attr.collectAttributes(state, direct, output, creek.emit_attr.AttrScanMode.directOnly, 0);
}

private bool registerFunctionPrototype(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType, ecrs.registry.EntityId initDecl, ref const creek.emit_ns.DeclAttrInfo attrs) {
	creek.types.TypeId methodRecord = creek.types.invalidType;
	auto methodQuals = creek.types.PointerQualifiers.none;
	if (attrs.hasMethod && !creek.emit_ns.validateMethodAttr(state, fnType, fp.string.slice(attrs.methodTypeName), methodRecord, methodQuals))
		return false;

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning function name");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = fnType;
	entry.kind = creek.emit_state.SymbolKind.functionDecl;
	entry.isStatic = spec.isStatic;
	entry.ownerNamespace = state.currentNamespace;
	entry.methodRecordType = methodRecord;
	entry.methodQuals = methodQuals;
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	if (state.mode == creek.emit_state.EmitMode.headerModule) {
		entry.moduleBlock = state.rootBlock.block;
		const qualified = fp.string.size(state.modulePrefix) > 0
			? fp.string.joined(fp.string.slice(state.modulePrefix), ".", nameSlice)
			: fp.string.clone(nameSlice);
		if (qualified.isNull) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory building qualified header symbol name");
		}
		entry.doirName = cast(fp.string.String) qualified.get;
	} else if (state.currentNamespace != 0 && !spec.isStatic) {
		entry.doirName = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, nameSlice);
		if (fp.string.size(entry.doirName) == 0) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory building namespaced function DOIR name");
		}
	} else {
		auto mangled = makeUnitDoirName(state, nameSlice, spec.isStatic);
		if (fp.string.size(mangled) == 0) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory cloning function DOIR name");
		}
		entry.doirName = mangled;
	}
	if (attrs.hasLinkName && fp.string.size(attrs.linkName) > 0) {
		const linkCopy = fp.string.clone(fp.string.slice(attrs.linkName));
		if (!linkCopy.isNull) entry.linkName = cast(fp.string.String) linkCopy.get;
	} else {
		cast(void) creek.emit_types.extractAsmRename(state, initDecl, entry.linkName);
	}
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool registerExternGlobal(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initDecl, ref const creek.emit_ns.DeclAttrInfo attrs) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning extern global name");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.externGlobal;
	entry.ownerNamespace = state.currentNamespace;
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	entry.isThreadLocal = spec.isThreadLocal;
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	if (state.mode == creek.emit_state.EmitMode.headerModule) {
		entry.moduleBlock = state.rootBlock.block;
		const qualified = fp.string.size(state.modulePrefix) > 0
			? fp.string.joined(fp.string.slice(state.modulePrefix), ".", nameSlice)
			: fp.string.clone(nameSlice);
		if (qualified.isNull) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory building qualified extern global name");
		}
		entry.doirName = cast(fp.string.String) qualified.get;
	} else if (state.currentNamespace != 0) {
		entry.doirName = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, nameSlice);
		if (fp.string.size(entry.doirName) == 0) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory building namespaced extern global DOIR name");
		}
	} else {
		const doirCopy = fp.string.clone(nameSlice);
		if (doirCopy.isNull) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory cloning extern global DOIR name");
		}
		entry.doirName = cast(fp.string.String) doirCopy.get;
	}
	if (attrs.hasLinkName && fp.string.size(attrs.linkName) > 0) {
		const linkCopy = fp.string.clone(fp.string.slice(attrs.linkName));
		if (!linkCopy.isNull) entry.linkName = cast(fp.string.String) linkCopy.get;
	} else {
		cast(void) creek.emit_types.extractAsmRename(state, initDecl, entry.linkName);
	}
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private ecrs.registry.EntityId emitStaticAllocation(ref creek.emit_state.EmitState state, doir.core.strings.StringId symId, doir.core.strings.StringId valDoirType, doir.core.strings.StringId ptrDoirType, bool isThreadLocal, size_t alignBytes) {
	if (alignBytes > 0) {
		immutable alignConst = creek.emit_state.freshName(state, "_c_sal_");
		immutable ptrSizeId = doir.core.strings.intern(*state.strings, "std.pointer_sized");
		if (doir.core.builders.pushConstant(state.rootBlock, alignConst, ptrSizeId, doir.core.components.ast.integerConstant(cast(ulong) alignBytes)) == ecrs.registry.invalidEntity)
			return ecrs.registry.invalidEntity;
		const calleeName = isThreadLocal ? "std.static.allocate_thread_local_aligned" : "std.static.allocate_aligned";
		immutable callee = doir.core.strings.intern(*state.strings, calleeName);
		immutable doir.core.strings.StringId[2] allocArgs = [valDoirType, alignConst];
		return doir.core.builders.pushCall(state.rootBlock, symId, ptrDoirType, callee, allocArgs[]);
	}
	const calleeName = isThreadLocal ? "std.static.allocate_thread_local" : "std.static.allocate";
	immutable callee = doir.core.strings.intern(*state.strings, calleeName);
	immutable doir.core.strings.StringId[1] allocArgs = [valDoirType];
	return doir.core.builders.pushCall(state.rootBlock, symId, ptrDoirType, callee, allocArgs[]);
}

private bool registerGlobalSymbolEntry(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, ref fp.string.String entryDoirName, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initNode, ref const creek.emit_ns.DeclAttrInfo attrs) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) {
		fp.string.free(entryDoirName);
		return creek.emit_state.failEmit(state, "out of memory registering global variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = entryDoirName;
	entryDoirName = fp.string.String.init;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.globalSlot;
	entry.isStatic = spec.isStatic;
	entry.ownerNamespace = state.currentNamespace;
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	entry.isThreadLocal = spec.isThreadLocal;
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	attachConstexprValue(state, entry, spec.isConstexpr, initNode, varType, 0);
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool emitGlobalVariable(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initNode, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs) {
	if (state.mode == creek.emit_state.EmitMode.headerModule)
		return registerExternGlobal(state, spec, nameSlice, varType, topQuals, initNode, attrs);

	varType = creek.emit_init.inferArrayTypeFromInitializer(state, varType, initNode);
	immutable valDoirType = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoirType = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (valDoirType == doir.core.strings.refused || ptrDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting global variable type");

	immutable inPublicNs = state.currentNamespace != 0 && !spec.isStatic;
	doir.core.strings.StringId symId = doir.core.strings.refused;
	fp.string.String entryDoirName;
	if (inPublicNs) {
		symId = creek.emit_state.freshName(state, "_c_nsg_");
		entryDoirName = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, nameSlice);
	} else {
		entryDoirName = makeUnitDoirName(state, nameSlice, spec.isStatic);
		if (fp.string.size(entryDoirName) > 0)
			symId = doir.core.strings.intern(*state.strings, fp.string.slice(entryDoirName));
	}
	if (symId == doir.core.strings.refused || fp.string.size(entryDoirName) == 0) {
		fp.string.free(entryDoirName);
		return creek.emit_state.failEmit(state, "out of memory building global DOIR name");
	}
	immutable entity = emitStaticAllocation(state, symId, valDoirType, ptrDoirType, spec.isThreadLocal, spec.alignBytes);
	if (entity == ecrs.registry.invalidEntity) {
		fp.string.free(entryDoirName);
		return creek.emit_state.failEmit(state, "out of memory emitting static allocation");
	}
	if (!spec.isStatic && state.mode == creek.emit_state.EmitMode.objectFile
		&& !doir.core.builders.addFlags(*state.store, entity, doir.core.components.ast.Flags.Export)) {
		fp.string.free(entryDoirName);
		return creek.emit_state.failEmit(state, "out of memory exporting global symbol");
	}
	if (inPublicNs) {
		auto nsBlock = creek.emit_state.targetDeclBlock(state);
		immutable leafId = doir.core.strings.intern(*state.strings, nameSlice);
		immutable aliasEnt = doir.core.builders.pushAlias(nsBlock, leafId, symId);
		if (aliasEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, aliasEnt, doir.core.components.ast.Flags.Export)) {
			fp.string.free(entryDoirName);
			return creek.emit_state.failEmit(state, "out of memory exposing namespaced global alias");
		}
	}
	// Register before initializing so self-referential static initializers (`&g`) resolve `g`.
	if (!registerGlobalSymbolEntry(state, spec, nameSlice, entryDoirName, varType, topQuals, initNode, attrs))
		return false;

	immutable isReadOnly = spec.isConst && !spec.isVolatile && !spec.isThreadLocal;
	immutable freeze = isReadOnly ? creek.emit_init.FreezeKind.readOnly : creek.emit_init.FreezeKind.mutable_;
	if (!creek.emit_init.emitGlobalInitializer(state, symId, varType, initNode, freeze)) return false;
	if (rawAttrs.length > 0 && !creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.variable, symId))
		return false;
	if (!spec.isStatic && (inPublicNs || attrs.hasLinkName))
		return creek.emit_ns.applyCxxSymbolMangling(state, symId, ptrDoirType, nameSlice, varType, state.currentNamespace, creek.types.invalidType, creek.types.PointerQualifiers.none, attrs, creek.emit_ns.MangleEntityKind.variable_);
	return true;
}


// --- function definitions ----------------------------------------------------

private bool emitFunctionDefinition(ref creek.emit_state.EmitState state, ecrs.registry.EntityId fnDefNode) @trusted {
	const rules = &state.grammar.rules;
	immutable specNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarationSpecifiers);
	immutable declNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarator);
	immutable bodyNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.blockExpression);
	if (specNode == ecrs.registry.invalidEntity || declNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed function definition");

	creek.emit_ns.DeclAttrInfo attrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(attrs);
	creek.emit_ns.extractDeclAttrs(state, fnDefNode, attrs);
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, fnDefNode, rawAttrs);
	appendDirectDeclAttrs(state, declNode, rawAttrs);
	creek.emit_attr.stripSpecTypeTransformers(state, specNode, rawAttrs);

	if (!creek.emit_state.pushScope(state)) return false;
	if (!creek.emit_comptime.prebindFunctionTypeParams(state, declNode)) {
		creek.emit_state.popScope(state);
		return false;
	}
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode);
	if (!spec.ok) {
		creek.emit_state.popScope(state);
		return state.unresolvedType ? false : creek.emit_state.failEmit(state, "invalid function return specifiers");
	}
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType);
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	creek.emit_state.popScope(state);
	if (!resolved.ok || creek.types.typeOf(*state.types, resolved.fullType).kind != creek.types.TypeKind.function_)
		return state.unresolvedType ? false : creek.emit_state.failEmit(state, "invalid function declarator");

	const nameSlice = fp.string.slice(resolved.name);
	creek.types.TypeId fnType = resolved.fullType;
	immutable retKind = creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, fnType).inner).kind;
	if (spec.isComptime && retKind == creek.types.TypeKind.type_)
		return registerTypeConstructorSymbol(state, nameSlice, fnType, fnDefNode, fp.dynarray.slice(rawAttrs));
	if (spec.isComptime)
		fnType = creek.types.withFunctionStage(*state.types, fnType, creek.types.FunctionStage.alwaysComptime);
	if (hasAnyParameterAttributes(state, declNode)) {
		immutable dedicatedFn = creek.types.cloneFunctionType(*state.types, fnType);
		if (dedicatedFn != creek.types.invalidType) fnType = dedicatedFn;
	}
	if (state.mode == creek.emit_state.EmitMode.headerModule && fp.string.size(state.modulePrefix) > 0)
		return registerFunctionPrototype(state, spec, nameSlice, fnType, fnDefNode, attrs);

	creek.types.TypeId methodRecord = creek.types.invalidType;
	auto methodQuals = creek.types.PointerQualifiers.none;
	if (attrs.hasMethod && !creek.emit_ns.validateMethodAttr(state, fnType, fp.string.slice(attrs.methodTypeName), methodRecord, methodQuals))
		return false;

	return emitDefinedFunctionBlock(state, spec, nameSlice, fnType, fp.dynarray.slice(resolved.parameterNames), declNode, bodyNode, methodRecord, methodQuals, attrs, fp.dynarray.slice(rawAttrs));
}

private bool emitDefinedFunctionBlock(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, ecrs.registry.EntityId declNode, ecrs.registry.EntityId bodyNode, creek.types.TypeId methodRecord, creek.types.PointerQualifiers methodQuals, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs) {
	immutable fnDoirType = creek.types.ensureDoirType(*state.types, fnType, state.typesBlock, *state.strings);
	if (fnDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting function type");

	immutable inPublicNs = state.currentNamespace != 0 && !spec.isStatic;
	auto qualifiedDoir = inPublicNs
		? creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, nameSlice)
		: makeUnitDoirName(state, nameSlice, spec.isStatic);
	scope(exit) fp.string.free(qualifiedDoir);
	if (fp.string.size(qualifiedDoir) == 0)
		return creek.emit_state.failEmit(state, "out of memory building function DOIR name");

	immutable rootFnId = inPublicNs
		? creek.emit_state.freshName(state, "_c_nsf_")
		: doir.core.strings.intern(*state.strings, fp.string.slice(qualifiedDoir));
	if (rootFnId == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory naming function block");
	if (inPublicNs && !exposeNamespacedFunctionAlias(state, nameSlice, rootFnId))
		return false;

	auto sym = registerDefinedFunctionSymbol(state, spec, nameSlice, fp.string.slice(qualifiedDoir), fnType, methodRecord, methodQuals, attrs);
	if (sym is null) return false;

	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, rootFnId, fnDoirType);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting function body block");
	immutable isParamFn = creek.types.isParameterizedFunction(*state.types, fnType);
	if (!markFunctionExportFlag(state, spec, fnBlock.block, isParamFn)) return false;

	immutable isProgramMain = nameSlice == "main" && state.currentNamespace == 0;
	if (isProgramMain) {
		state.sawMain = true;
		state.mainTakesArgs = fp.dynarray.size(creek.types.typeOf(*state.types, fnType).parameters) >= 2;
	}
	immutable savedFnEnt = state.activeFunctionEntity;
	state.activeFunctionEntity = fnBlock.block;
	scope(exit) state.activeFunctionEntity = savedFnEnt;
	if (!emitFunctionBody(state, fnBlock, fnType, paramNames, isProgramMain, bodyNode))
		return false;

	if (rawAttrs.length > 0) {
		if (!creek.emit_attr.registerFunctionAttrSpec(state, rawAttrs, *sym, rootFnId)) return false;
		if (!creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.function_, rootFnId))
			return false;
	}
	if (!applyParameterAttributes(state, declNode, rootFnId)) return false;

	if (!spec.isStatic && !isParamFn && !spec.isComptime) {
		if (!creek.emit_ns.applyCxxSymbolMangling(state, rootFnId, fnDoirType, nameSlice, fnType, state.currentNamespace, methodRecord, methodQuals, attrs, creek.emit_ns.MangleEntityKind.function_))
			return false;
	}
	if (isParamFn && fp.dynarray.size(attrs.specializationClauses) > 0)
		return creek.emit_ns.emitSpecializationExports(state, rootFnId, nameSlice, fnType, state.currentNamespace, methodRecord, methodQuals, attrs);
	return true;
}

private bool exposeNamespacedFunctionAlias(ref creek.emit_state.EmitState state, const(char)[] nameSlice, doir.core.strings.StringId rootFnId) {
	auto nsBlock = creek.emit_state.targetDeclBlock(state);
	immutable leafId = doir.core.strings.intern(*state.strings, nameSlice);
	immutable aliasEnt = doir.core.builders.pushAlias(nsBlock, leafId, rootFnId);
	if (aliasEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, aliasEnt, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory exposing namespaced function alias");
	return true;
}

private bool markFunctionExportFlag(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ecrs.registry.EntityId blockEnt, bool isParamFn) {
	immutable isStandaloneMod = state.mode == creek.emit_state.EmitMode.headerModule && fp.string.size(state.modulePrefix) == 0;
	if ((!spec.isStatic && !isParamFn && !spec.isComptime && (state.mode == creek.emit_state.EmitMode.objectFile || isStandaloneMod))
		|| (isStandaloneMod && !isParamFn && (spec.isComptime || spec.isInline))) {
		if (!doir.core.builders.addFlags(*state.store, blockEnt, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory marking function Export");
	}
	return true;
}

private bool registerTypeConstructorSymbol(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId fnType, ecrs.registry.EntityId fnDefNode, const(creek.emit_attr.RawAttribute)[] rawAttrs) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory registering `comptime type` constructor");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = fnType;
	entry.kind = creek.emit_state.SymbolKind.typeConstructor;
	entry.ownerNamespace = state.currentNamespace;
	entry.templateNode = fnDefNode;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	auto sym = creek.emit_state.registerSymbol(state, entry);
	if (sym is null) return false;
	if (rawAttrs.length > 0 && !creek.emit_attr.registerFunctionAttrSpec(state, rawAttrs, *sym, doir.core.strings.unnamed))
		return false;
	return true;
}

private creek.emit_state.SymbolEntry* registerDefinedFunctionSymbol(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, const(char)[] doirNameSlice, creek.types.TypeId fnType, creek.types.TypeId methodRecord, creek.types.PointerQualifiers methodQuals, ref const creek.emit_ns.DeclAttrInfo attrs) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	const doirCopy = fp.string.clone(doirNameSlice);
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		cast(void) creek.emit_state.failEmit(state, "out of memory registering function symbol");
		return null;
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) doirCopy.get;
	entry.typeId = fnType;
	entry.kind = creek.emit_state.SymbolKind.functionDecl;
	entry.isStatic = spec.isStatic;
	entry.ownerNamespace = state.currentNamespace;
	entry.methodRecordType = methodRecord;
	entry.methodQuals = methodQuals;
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry);
}

private bool hasAnyParameterAttributes(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode) @trusted {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) paramNodes;
	scope(exit) fp.dynarray.free(paramNodes);
	collectFunctionParamDecls(state, declNode, paramNodes);
	foreach (paramNode; fp.dynarray.slice(paramNodes)) {
		fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) found;
		scope(exit) creek.emit_attr.freeRawAttributes(found);
		collectOneParamAttrs(state, paramNode, found);
		if (fp.dynarray.size(found) > 0) return true;
	}
	return false;
}

private bool applyParameterAttributes(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, doir.core.strings.StringId rootFnId) @trusted {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) paramNodes;
	scope(exit) fp.dynarray.free(paramNodes);
	collectFunctionParamDecls(state, declNode, paramNodes);
	const slice = fp.dynarray.slice(paramNodes);
	if (slice.length == 0) return true;
	if (slice.length == 1 && creek.emit_types.cstTrimmedText(state, slice[0]) == "void") return true;

	doir.core.strings.StringId fnEntId = doir.core.strings.unnamed;
	immutable entType = doir.core.strings.intern(*state.strings, "std.meta.entity");
	immutable ptrSizeType = doir.core.strings.intern(*state.strings, "std.pointer_sized");
	foreach (index, paramNode; slice) {
		fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) paramAttrs;
		scope(exit) creek.emit_attr.freeRawAttributes(paramAttrs);
		collectOneParamAttrs(state, paramNode, paramAttrs);
		if (fp.dynarray.size(paramAttrs) == 0) continue;

		if (fnEntId == doir.core.strings.unnamed) {
			fnEntId = creek.emit_state.freshName(state, "_c_fne_");
			immutable doir.core.strings.StringId[1] ofArgs = [rootFnId];
			if (doir.core.builders.pushCall(state.rootBlock, fnEntId, entType, doir.core.strings.intern(*state.strings, "std.meta.entity_of"), ofArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory resolving function entity for parameter attributes");
		}
		immutable idxConst = creek.emit_state.freshName(state, "_c_pi_");
		immutable paramEnt = creek.emit_state.freshName(state, "_c_pe_");
		immutable doir.core.strings.StringId[2] getArgs = [fnEntId, idxConst];
		if (doir.core.builders.pushConstant(state.rootBlock, idxConst, ptrSizeType, doir.core.components.ast.integerConstant(cast(ulong) index)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(state.rootBlock, paramEnt, entType, doir.core.strings.intern(*state.strings, "std.meta.parameter"), getArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory resolving parameter entity for attributes");
		if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(paramAttrs), creek.types.AttrTarget.param, paramEnt, creek.emit_attr.AttrTargetForm.entityValue))
			return false;
	}
	return true;
}

private void collectOneParamAttrs(ref creek.emit_state.EmitState state, ecrs.registry.EntityId paramNode, ref fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) output) @trusted {
	const rules = &state.grammar.rules;
	creek.emit_attr.collectAttributes(state, paramNode, output, creek.emit_attr.AttrScanMode.declaration, 0);
	immutable pDecl = creek.emit_types.findDirectChild(state, paramNode, rules.declarator);
	appendDirectDeclAttrs(state, pDecl, output);
	immutable pSpec = creek.emit_types.findDirectChild(state, paramNode, rules.declarationSpecifiers);
	creek.emit_attr.stripSpecTypeTransformers(state, pSpec, output);
}

private void collectFunctionParamDecls(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output) @trusted {
	if (declNode == ecrs.registry.invalidEntity) return;
	const rules = &state.grammar.rules;
	immutable direct = creek.emit_types.findDirectChild(state, declNode, rules.directDeclarator);
	if (direct == ecrs.registry.invalidEntity) return;
	foreach (child; parse.cst.childrenOf(*state.store, direct)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		ecrs.registry.EntityId fnSuffix = ecrs.registry.invalidEntity;
		if (rule == rules.functionDeclaratorSuffix) fnSuffix = child;
		else if (rule == rules.declaratorSuffix) fnSuffix = creek.emit_types.findDirectChild(state, child, rules.functionDeclaratorSuffix);
		if (fnSuffix != ecrs.registry.invalidEntity) {
			collectDirectRuleNodes(state, fnSuffix, rules.parameterDeclaration, output, 0);
			return;
		}
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting direct parameter_declaration nodes inside one function_declarator_suffix
private void collectDirectRuleNodes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, parse.grammar.RuleId targetRule, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == targetRule)
			cast(void) fp.dynarray.pushBack(output, child);
		else if (childRule != state.grammar.rules.declarator && childRule != state.grammar.rules.declarationSpecifiers)
			collectDirectRuleNodes(state, child, targetRule, output, depth + 1);
	}
}

private bool isPureMetaComptimeFn(ref const creek.emit_state.EmitState state, creek.types.TypeId fnType) {
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	if (fnInfo.fnStage != creek.types.FunctionStage.alwaysComptime) return false;
	if (fp.dynarray.size(fnInfo.parameters) == 0) return false;
	return creek.types.typeOf(*state.types, fnInfo.parameters[0]).kind == creek.types.TypeKind.doirType;
}

private bool emitFunctionBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder fnBlock, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, bool isMain, ecrs.registry.EntityId bodyNode) {
	immutable savedBlock = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedInParam = state.inParameterizedFn;
	immutable savedInCt = state.inComptimeExpr;
	immutable savedPure = state.emitPureComptime;
	immutable savedCtFloor = state.comptimeScopeFloor;
	immutable savedRet = state.currentReturnType;
	immutable savedTerm = state.blockTerminated;
	scope(exit) {
		creek.emit_state.clearGotoLabels(state);
		state.activeBlock.block = savedBlock;
		state.inFunction = savedInFn;
		state.inParameterizedFn = savedInParam;
		state.inComptimeExpr = savedInCt;
		state.emitPureComptime = savedPure;
		state.comptimeScopeFloor = savedCtFloor;
		state.currentReturnType = savedRet;
		state.blockTerminated = savedTerm;
	}

	creek.emit_state.clearGotoLabels(state);
	state.activeBlock = fnBlock;
	state.inFunction = true;
	immutable isParamFn = creek.types.isParameterizedFunction(*state.types, fnType);
	state.inParameterizedFn = isParamFn;
	if (creek.types.typeOf(*state.types, fnType).fnStage == creek.types.FunctionStage.alwaysComptime) {
		state.inComptimeExpr = true;
		state.comptimeScopeFloor = fp.dynarray.size(state.scopes);
		if (isPureMetaComptimeFn(state, fnType))
			state.emitPureComptime = true;
	}
	state.currentReturnType = creek.types.typeOf(*state.types, fnType).inner;
	state.blockTerminated = false;

	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	if (isParamFn && !creek.emit_comptime.emitParameterizedFnPrelude(state, fnType, paramNames))
		return false;

	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnType).parameters);
	foreach (index; 0 .. paramCount) {
		immutable stage = index < fp.dynarray.size(creek.types.typeOf(*state.types, fnType).paramStages)
			? creek.types.typeOf(*state.types, fnType).paramStages[index]
			: creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		immutable paramType = creek.types.typeOf(*state.types, fnType).parameters[index];
		const cName = index < paramNames.length ? fp.string.slice(paramNames[index]) : "";
		if (!spillParameterToSlot(state, index, cName, paramType)) return false;
	}
	if (!emitBlockBody(state, bodyNode, true, 0)) return false;
	if (!creek.emit_state.validateFunctionGotos(state)) return false;

	if (!state.blockTerminated)
		return emitImplicitFunctionReturn(state, isMain);
	return true;
}

private bool emitImplicitFunctionReturn(ref creek.emit_state.EmitState state, bool isMain) {
	immutable retKind = creek.types.typeOf(*state.types, state.currentReturnType).kind;
	if (retKind == creek.types.TypeKind.void_) return emitVoidReturn(state);
	if (state.grammar.dialect == creek.driver.Dialect.creek && !isMain)
		return creek.emit_state.failEmit(state, "non-void function in Creek mode must return a value or end with a tail expression (CK-TailReturn)");
	if (creek.types.isFloatKind(retKind)) {
		immutable zeroF = creek.emit_state.emitRuntimeFloat(state, state.currentReturnType, 0.0);
		return emitValueReturn(state, zeroF);
	}
	if (creek.types.isIntegerKind(retKind) || isMain) {
		immutable zero = creek.emit_state.emitRuntimeInteger(state, state.currentReturnType, 0UL, creek.emit_state.SignKind.positive);
		return emitValueReturn(state, zero);
	}
	immutable retDoir = creek.types.ensureDoirType(*state.types, state.currentReturnType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, state.currentReturnType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable tmpSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", retDoir);
	immutable zeroLoaded = creek.emit_state.emitUnaryCall(state, retDoir, "std.pointers.load", tmpSlot);
	return emitValueReturn(state, zeroLoaded);
}

private bool spillParameterToSlot(ref creek.emit_state.EmitState state, size_t index, const(char)[] cName, creek.types.TypeId paramType) {
	if (cName.length == 0) return true;
	fp.string.String doirParamName;
	scope(exit) fp.string.free(doirParamName);
	if (!fp.string.concatenate(doirParamName, "_p") || !fp.string.numbers.appendUnsigned(doirParamName, index))
		return creek.emit_state.failEmit(state, "out of memory naming parameter");
	if (state.emitPureComptime || creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.doirType) {
		creek.emit_state.SymbolEntry directEntry;
		const nameCopy = fp.string.clone(cName);
		const refCopy = fp.string.clone(fp.string.slice(doirParamName));
		if (nameCopy.isNull || refCopy.isNull) {
			if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
			if (!refCopy.isNull) { auto owned = cast(fp.string.String) refCopy.get; fp.string.free(owned); }
			return creek.emit_state.failEmit(state, "out of memory registering DOIR-typed parameter");
		}
		directEntry.name = cast(fp.string.String) nameCopy.get;
		directEntry.doirName = cast(fp.string.String) refCopy.get;
		directEntry.typeId = paramType;
		directEntry.kind = creek.emit_state.SymbolKind.comptimeParam;
		directEntry.doirMaterialized = true;
		return creek.emit_state.registerSymbol(state, directEntry) !is null;
	}
	immutable valDoir = creek.emit_state.emitTypeName(state, paramType);
	immutable ptrType = creek.types.makePointer(*state.types, paramType);
	immutable ptrDoir = creek.emit_state.emitTypeName(state, ptrType);
	immutable slotId = creek.emit_state.freshName(state, "_p_slot_");
	immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
	immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
	if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating parameter slot");

	immutable paramRef = doir.core.strings.intern(*state.strings, fp.string.slice(doirParamName));
	if (creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotId, paramRef) == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory storing parameter");

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering parameter symbol");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = paramType;
	entry.kind = creek.emit_state.SymbolKind.localSlot;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}


// --- statements & blocks -----------------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, nested compound block lowering
private bool emitBlockBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, bool isFunctionBody, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "statement nesting limit exceeded");
	if (!isFunctionBody && directBlockContainsDefer(state, blockNode))
		return emitScopedDeferRunBlock(state, blockNode, depth + 1);

	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	const rules = &state.grammar.rules;
	immutable isCreek = state.grammar.dialect == creek.driver.Dialect.creek;
	immutable valueTail = (isFunctionBody && isCreek)
		? creek.emit_types.findBlockValueTail(state, blockNode)
		: ecrs.registry.invalidEntity;

	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (shouldSkipDeadItem(state, child)) continue;
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.tailExpression && !isCreek)
			return requireCreekDialect(state, "implicit tail expressions");
		if (child == valueTail && isFunctionBody && !state.blockTerminated) {
			if (!emitFunctionTailReturn(state, child, depth + 1)) return false;
			continue;
		}
		if (rule == rules.blockItem) {
			if (!emitBlockItem(state, child, depth + 1)) return false;
		} else if (rule == rules.tailExpression && !state.blockTerminated) {
			if (!creek.emit_expr.emitExpression(state, child, depth + 1).valid) return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, wrapping a compound block containing `defer` in `std.run_block` (`B-Defer`)
private bool emitScopedDeferRunBlock(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth) @trusted {
	immutable blkName = creek.emit_state.freshName(state, "_blk_");
	immutable blkType = doir.core.strings.intern(*state.strings, "block");
	immutable innerBlockId = doir.core.builders.pushBlock(state.activeBlock, blkName, blkType).block;
	if (innerBlockId == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting scoped defer block");

	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = innerBlockId;
	state.blockTerminated = false;

	bool ok = true;
	if (!creek.emit_state.pushScope(state)) {
		ok = false;
	} else {
		scope(exit) creek.emit_state.popScope(state);
		const rules = &state.grammar.rules;
		foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
			if (shouldSkipDeadItem(state, child)) continue;
			immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (rule == rules.blockItem) {
				if (!emitBlockItem(state, child, depth + 1)) { ok = false; break; }
			} else if (rule == rules.tailExpression && !state.blockTerminated) {
				if (!requireCreekDialect(state, "implicit tail expressions") || !creek.emit_expr.emitExpression(state, child, depth + 1).valid) {
					ok = false;
					break;
				}
			}
		}
		if (ok && !state.blockTerminated)
			ok = emitNothingBlockResult(state);
	}
	immutable innerTerminated = state.blockTerminated;
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	if (!ok) return false;

	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable runCallee = doir.core.strings.intern(*state.strings, "std.run_block");
	immutable doir.core.strings.StringId[1] runArgs = [blkName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, runCallee, runArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting std.run_block");
	if (innerTerminated) return emitHaltTerminator(state);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting a Creek function's implicit tail return (`CK-TailReturn`)
private bool emitFunctionTailReturn(ref creek.emit_state.EmitState state, ecrs.registry.EntityId tailNode, size_t depth) @trusted {
	immutable tailVal = emitTailNodeValue(state, tailNode, state.currentReturnType, depth);
	if (!tailVal.valid) return false;
	if (state.blockTerminated) return true;
	immutable retKind = creek.types.typeOf(*state.types, state.currentReturnType).kind;
	if (retKind == creek.types.TypeKind.void_) return emitVoidReturn(state);
	if (tailVal.isVoid) return true;
	immutable converted = creek.emit_state.emitConvert(state, tailVal.doirName, tailVal.typeId, state.currentReturnType);
	return emitValueReturn(state, converted);
}

// bounded: `creek.emit_state.maxEmitDepth`, block item lowering
private bool emitBlockItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, itemNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.usingDeclaration) return creek.emit_ns.emitUsingDeclaration(state, child, depth + 1);
		if (rule == rules.namespaceDeclaration) return creek.emit_ns.emitNamespaceDeclaration(state, child, depth + 1);
		if (rule == rules.importDeclaration) return creek.emit_interop.emitImportDeclaration(state, child);
		if (rule == rules.languageBlock) return creek.emit_interop.emitLanguageBlock(state, child, depth + 1);
		if (rule == rules.declaration) return emitLocalDeclaration(state, child, depth + 1);
		if (rule == rules.standaloneTypeDefinition)
			return creek.emit_types.resolveStandaloneTypeDef(state, child, depth + 1) != creek.types.invalidType;
		return emitStatement(state, child, depth + 1);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, statement lowering
private bool emitStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "statement nesting limit exceeded");
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.labeledItem) return emitLabeledItem(state, node, depth + 1);
	if (state.blockTerminated && !subtreeContainsLabel(state, node)) return true;

	if (rule == rules.usingDeclaration) return creek.emit_ns.emitUsingDeclaration(state, node, depth + 1);
	if (rule == rules.namespaceDeclaration) return creek.emit_ns.emitNamespaceDeclaration(state, node, depth + 1);
	if (rule == rules.importDeclaration) return creek.emit_interop.emitImportDeclaration(state, node);
	if (rule == rules.languageBlock) return creek.emit_interop.emitLanguageBlock(state, node, depth + 1);
	if (rule == rules.comptimeStatement) return creek.emit_comptime.emitComptimeStatement(state, node, depth + 1);
	if (rule == rules.deferStatement) return emitDeferStatement(state, node, depth + 1);
	if (rule == rules.blockExpression) return emitBlockBody(state, node, false, depth + 1);
	if (rule == rules.expressionStatement) return emitExpressionStatement(state, node, depth + 1);
	if (rule == rules.selectionStatement) return emitSelectionStatement(state, node, depth + 1);
	if (rule == rules.iterationStatement) return emitIterationStatement(state, node, depth + 1);
	if (rule == rules.jumpStatement) return emitJumpStatement(state, node, depth + 1);

	if (rule == rules.unlabeledStatement) {
		fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) stmtAttrs;
		scope(exit) creek.emit_attr.freeRawAttributes(stmtAttrs);
		creek.emit_attr.collectAttributes(state, node, stmtAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
		if (fp.dynarray.size(stmtAttrs) > 0) {
			immutable innerStmt = creek.emit_types.unwrapControlStatement(state, node);
			immutable isBlock = innerStmt != ecrs.registry.invalidEntity && parse.cst.syntaxNodeOf(*state.store, innerStmt).ruleId == rules.blockExpression;
			immutable targetKind = isBlock ? creek.types.AttrTarget.block : creek.types.AttrTarget.statement;
			if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(stmtAttrs), targetKind, doir.core.strings.unnamed))
				return false;
		}
	}

	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (state.blockTerminated && !subtreeContainsLabel(state, child)) continue;
		if (!emitStatement(state, child, depth + 1)) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `defer stmt;` / `defer { ... }` onto `std.defer` (`CK-Defer`)
private bool emitDeferStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId deferNode, size_t depth) @trusted {
	assert(fp.dynarray.size(state.scopes) > 0, "defer requires active scope");
	++state.scopes[fp.dynarray.size(state.scopes) - 1].deferCount;

	immutable defName = creek.emit_state.freshName(state, "_def_");
	immutable blkType = doir.core.strings.intern(*state.strings, "block");
	immutable defBlockId = doir.core.builders.pushBlock(state.activeBlock, defName, blkType).block;
	if (defBlockId == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting defer cleanup block");

	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	immutable savedDeferId = state.activeDeferId;
	immutable savedLoopFloor = state.deferLoopFloor;
	state.activeBlock.block = defBlockId;
	state.blockTerminated = false;
	state.activeDeferId = state.nextDeferId++;
	state.deferLoopFloor = fp.dynarray.size(state.loopStack);

	bool ok = true;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, deferNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockExpression) {
			ok = emitDeferBlockItems(state, child, depth + 1);
		} else {
			ok = emitStatement(state, child, depth + 1);
		}
		if (!ok) break;
	}
	if (ok && !state.blockTerminated)
		ok = emitNothingBlockResult(state);

	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	state.activeDeferId = savedDeferId;
	state.deferLoopFloor = savedLoopFloor;
	if (!ok) return false;

	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable deferCallee = doir.core.strings.intern(*state.strings, "std.defer");
	immutable doir.core.strings.StringId[1] deferArgs = [defName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, deferCallee, deferArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting std.defer");
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting items directly inside a `defer { ... }` block
private bool emitDeferBlockItems(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (shouldSkipDeadItem(state, child)) continue;
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockItem) {
			if (!emitBlockItem(state, child, depth + 1)) return false;
		} else if (rule == rules.tailExpression && !state.blockTerminated) {
			if (!requireCreekDialect(state, "implicit tail expressions") || !creek.emit_expr.emitExpression(state, child, depth + 1).valid)
				return false;
		}
	}
	return true;
}

private bool shouldSkipDeadItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId child) @trusted {
	if (!state.blockTerminated || subtreeContainsLabel(state, child)) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
	if (rule == rules.deferStatement
		|| (rule == rules.blockItem && creek.emit_types.findDirectChild(state, child, rules.deferStatement) != ecrs.registry.invalidEntity)) {
		if (fp.dynarray.size(state.scopes) > 0)
			++state.scopes[fp.dynarray.size(state.scopes) - 1].deferCount;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a dead subtree contains a reachable `label`
private bool subtreeContainsLabel(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return false;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == state.grammar.rules.label || rule == state.grammar.rules.labeledItem) return true;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (subtreeContainsLabel(state, child, depth + 1)) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, `case`, `default`, `goto`, and Creek labeled loop/block statements
private bool emitLabeledItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const(char)[] placedLabelName;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.label) {
			if (!placeCstLabel(state, child, placedLabelName)) return false;
		} else if (rule == rules.declaration) {
			if (!emitLocalDeclaration(state, child, depth + 1)) return false;
		} else if (placedLabelName.length > 0 && state.grammar.dialect == creek.driver.Dialect.creek) {
			immutable inner = creek.emit_types.unwrapControlStatement(state, child);
			immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
			if (innerRule == rules.iterationStatement) {
				immutable parts = extractLoopParts(state, inner);
				if (!emitVoidLoopWithParts(state, parts, placedLabelName, depth + 1)) return false;
			} else if (innerRule == rules.blockExpression) {
				immutable info = creek.emit_types.analyzeControlBody(state, inner, placedLabelName, creek.emit_types.ControlAnalysisMode.blockBody, depth + 1);
				if (info.hasBareBreak || info.hasValueBreak) {
					if (!emitBlockExprValue(state, inner, placedLabelName, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), depth + 1).valid)
						return false;
				} else if (!emitStatement(state, child, depth + 1)) {
					return false;
				}
			} else if (!emitStatement(state, child, depth + 1)) {
				return false;
			}
		} else {
			if (!emitStatement(state, child, depth + 1)) return false;
		}
	}
	return true;
}

private bool placeCstLabel(ref creek.emit_state.EmitState state, ecrs.registry.EntityId labelNode, ref const(char)[] placedNameOut) @trusted {
	placedNameOut = null;
	const raw = creek.emit_types.cstTrimmedText(state, labelNode);
	if (fp.string.startsWith(raw, "case") || fp.string.startsWith(raw, "default")) {
		if (creek.emit_state.switchHasActiveDefer(state))
			return creek.emit_state.failEmit(state, "`case`/`default` cannot jump past a `defer` registration (CK-DeferJump)");
		immutable swLabel = creek.emit_state.lookupSwitchLabel(state, labelNode);
		if (swLabel == doir.core.strings.refused)
			return creek.emit_state.failEmit(state, "`case`/`default` label outside switch statement");
		emitPlaceLabel(state, swLabel);
		state.blockTerminated = false;
		return true;
	}
	immutable identNode = creek.emit_types.findDirectChild(state, labelNode, state.grammar.rules.identifier);
	const labelName = creek.emit_types.extractIdentifierText(state, identNode);
	if (labelName.length == 0) return creek.emit_state.failEmit(state, "malformed statement label");
	immutable doirLabel = creek.emit_state.getOrCreateGotoLabel(state, labelName);
	if (doirLabel == doir.core.strings.refused) return creek.emit_state.failEmit(state, "out of memory registering goto label");
	if (!creek.emit_state.markGotoLabelPlaced(state, labelName)) return false;
	emitPlaceLabel(state, doirLabel);
	state.blockTerminated = false;
	placedNameOut = labelName;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, local declaration & SYN-Typedef disambiguation
private bool emitExpressionStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId stmtNode, size_t depth) @trusted {
	immutable exprNode = creek.emit_types.findDirectChild(state, stmtNode, state.grammar.rules.expression);
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) stmtAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(stmtAttrs);
	creek.emit_attr.collectAttributes(state, stmtNode, stmtAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	if (fp.dynarray.size(stmtAttrs) > 0) {
		immutable stmtForm = exprNode == ecrs.registry.invalidEntity
			? creek.emit_attr.AttrStatementForm.nullStatement
			: creek.emit_attr.AttrStatementForm.regular;
		if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(stmtAttrs), creek.types.AttrTarget.statement, doir.core.strings.unnamed, creek.emit_attr.AttrTargetForm.declarationRef, stmtForm))
			return false;
	}
	if (exprNode == ecrs.registry.invalidEntity) return true;

	// `SYN-Typedef` point 1 & 2: `T * x;` or `T (x);` inside a block parses as expression_statement in context-free PEG.
	if (tryEmitDisambiguatedLocalDecl(state, exprNode)) return !state.failed;

	immutable evaluated = creek.emit_expr.emitExpression(state, exprNode, depth);
	return evaluated.valid;
}

private bool tryEmitDisambiguatedLocalDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode) @trusted {
	const text = creek.emit_types.cstTrimmedText(state, exprNode);
	size_t identEnd = 0;
	while (identEnd < text.length && isIdentByte(text[identEnd])) ++identEnd;
	if (identEnd == 0) return false;
	const leadName = text[0 .. identEnd];
	immutable typedefId = creek.emit_state.lookupTypedef(state, leadName);
	if (typedefId == creek.types.invalidType) return false;

	size_t cursor = identEnd;
	while (cursor < text.length && (text[cursor] == ' ' || text[cursor] == '\t')) ++cursor;
	if (cursor >= text.length) return false;

	// Case 1: `T * x` (with optional extra `*` levels).
	if (text[cursor] == '*') {
		creek.types.TypeId ptrType = typedefId;
		while (cursor < text.length && text[cursor] == '*') {
			ptrType = creek.types.makePointer(*state.types, ptrType);
			++cursor;
			while (cursor < text.length && (text[cursor] == ' ' || text[cursor] == '\t')) ++cursor;
		}
		immutable varStart = cursor;
		while (cursor < text.length && isIdentByte(text[cursor])) ++cursor;
		if (cursor == text.length && cursor > varStart) {
			doir.core.strings.StringId slotId = doir.core.strings.unnamed;
			cast(void) allocateLocalVariable(state, text[varStart .. cursor], ptrType, creek.types.PointerQualifiers.none, 0, false, ecrs.registry.invalidEntity, 0, slotId);
			return true;
		}
	}
	// Case 2: `T (x)`.
	if (text[cursor] == '(' && text.length > 0 && text[$ - 1] == ')') {
		const trimmed = text[0 .. $ - 1];
		++cursor;
		while (cursor < trimmed.length && (trimmed[cursor] == ' ' || trimmed[cursor] == '\t')) ++cursor;
		immutable varStart = cursor;
		while (cursor < trimmed.length && isIdentByte(trimmed[cursor])) ++cursor;
		size_t tail = cursor;
		while (tail < trimmed.length && (trimmed[tail] == ' ' || trimmed[tail] == '\t')) ++tail;
		if (tail == trimmed.length && cursor > varStart) {
			doir.core.strings.StringId slotId = doir.core.strings.unnamed;
			cast(void) allocateLocalVariable(state, trimmed[varStart .. cursor], typedefId, creek.types.PointerQualifiers.none, 0, false, ecrs.registry.invalidEntity, 0, slotId);
			return true;
		}
	}
	return false;
}

private bool isIdentByte(char byteChar) @safe {
	return (byteChar >= 'a' && byteChar <= 'z') || (byteChar >= 'A' && byteChar <= 'Z')
		|| (byteChar >= '0' && byteChar <= '9') || byteChar == '_';
}

// bounded: `creek.emit_state.maxEmitDepth`, local declaration lowering
private bool emitLocalDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable saNode = creek.emit_types.findDirectChild(state, declNode, rules.staticAssertDeclaration);
	if (saNode != ecrs.registry.invalidEntity)
		return creek.emit_types.evaluateStaticAssert(state, saNode, depth);
	immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return true;

	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, declNode, rawAttrs);
	creek.emit_attr.stripSpecTypeTransformers(state, specNode, rawAttrs);
	immutable layoutHints = creek.emit_attr.extractLayoutHints(state, fp.dynarray.slice(rawAttrs));

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
	scope(exit) fp.dynarray.free(initDecls);
	collectInitDeclarators(state, declNode, initDecls);

	immutable enumHint = (fp.dynarray.size(initDecls) == 0 && fp.dynarray.size(rawAttrs) > 0)
		? creek.emit_types.EnumAttrHint.attributed
		: creek.emit_types.EnumAttrHint.plain;
	auto spec = creek.emit_types.resolveDeclSpecifiers(state, specNode, depth, enumHint);
	if (!spec.ok) return creek.emit_state.failEmit(state, "invalid local declaration specifiers");
	if (layoutHints.alignBytes > spec.alignBytes) spec.alignBytes = layoutHints.alignBytes;
	if (fp.dynarray.size(initDecls) == 0 && spec.baseType != creek.types.invalidType)
		return applyTagOnlyDeclAttrs(state, spec.baseType, fp.dynarray.slice(rawAttrs), layoutHints);

	foreach (initDecl; fp.dynarray.slice(initDecls)) {
		if (!emitOneLocalInitDecl(state, spec, initDecl, fp.dynarray.slice(rawAttrs), depth))
			return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering one local init_declarator with attributes
private bool emitOneLocalInitDecl(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ecrs.registry.EntityId initDecl, const(creek.emit_attr.RawAttribute)[] rawAttrs, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable declaratorNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
	if (declaratorNode == ecrs.registry.invalidEntity) return true;
	auto resolved = creek.emit_types.resolveDeclarator(state, declaratorNode, spec.baseType, depth, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok) return creek.emit_state.failEmit(state, "invalid local declarator");
	const nameSlice = fp.string.slice(resolved.name);
	if (nameSlice.length == 0) return true;
	if (spec.isTypedef)
		return emitAttributedTypedef(state, nameSlice, resolved.fullType, resolved.topQuals, initDecl, declaratorNode, rawAttrs);

	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) combinedAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(combinedAttrs);
	collectDeclaratorAttrs(state, initDecl, declaratorNode, rawAttrs, combinedAttrs);
	immutable localHints = creek.emit_attr.extractLayoutHints(state, fp.dynarray.slice(combinedAttrs));
	creek.emit_types.DeclSpecResult effectiveSpec = spec;
	if (localHints.alignBytes > effectiveSpec.alignBytes) effectiveSpec.alignBytes = localHints.alignBytes;

	immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
	creek.types.TypeId fullType = resolved.fullType;
	if (effectiveSpec.isComptime || (fullType != creek.types.invalidType && creek.types.typeOf(*state.types, fullType).kind == creek.types.TypeKind.type_))
		return creek.emit_comptime.emitComptimeDecl(state, effectiveSpec, nameSlice, fullType, initNode, creek.emit_comptime.ComptimeDeclScope.local_, depth + 1);
	if (effectiveSpec.isAuto && !effectiveSpec.hasTypeSpec) {
		if (initNode == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "`auto` declaration requires an initializer");
		fullType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode, depth + 1));
		if (fullType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "cannot deduce type for `auto` declaration");
	}
	doir.core.strings.StringId slotId = doir.core.strings.unnamed;
	if (resolved.vlaLengthExpr != ecrs.registry.invalidEntity) {
		if (!allocateVlaVariable(state, effectiveSpec, nameSlice, fullType, resolved.topQuals, resolved.vlaLengthExpr, depth)) return false;
	} else if (effectiveSpec.isStatic || effectiveSpec.isThreadLocal) {
		if (!allocateStaticLocalVariable(state, effectiveSpec, nameSlice, fullType, resolved.topQuals, initNode, depth, slotId)) return false;
	} else if (state.emitPureComptime) {
		if (!bindPureComptimeLocal(state, nameSlice, fullType, initNode, depth, slotId)) return false;
	} else {
		if (!allocateLocalVariable(state, nameSlice, fullType, resolved.topQuals, effectiveSpec.alignBytes, effectiveSpec.isConstexpr, initNode, depth, slotId)) return false;
	}
	if (fp.dynarray.size(combinedAttrs) > 0)
		return creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(combinedAttrs), creek.types.AttrTarget.variable, slotId);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, function-scoped static or thread_local variable allocation & comptime init
private bool allocateStaticLocalVariable(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] cName, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initNode, size_t depth, ref doir.core.strings.StringId slotIdOut) {
	varType = creek.emit_init.inferArrayTypeFromInitializer(state, varType, initNode, depth + 1);
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable mangledId = creek.emit_state.freshName(state, "_c_sloc_");
	slotIdOut = mangledId;
	if (emitStaticAllocation(state, mangledId, valDoir, ptrDoir, spec.isThreadLocal, spec.alignBytes) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating static local variable");

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, mangledId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering static local variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.globalSlot;
	entry.isStatic = true;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	entry.isThreadLocal = spec.isThreadLocal;
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	attachConstexprValue(state, entry, spec.isConstexpr, initNode, varType, depth);
	if (creek.emit_state.registerSymbol(state, entry) is null) return false;

	immutable isReadOnly = spec.isConst && !spec.isVolatile && !spec.isThreadLocal;
	immutable freeze = isReadOnly
		? creek.emit_init.FreezeKind.readOnly
		: creek.emit_init.FreezeKind.mutable_;
	return creek.emit_init.emitGlobalInitializer(state, mangledId, varType, initNode, freeze, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, local variable-length array (VLA) allocation with deferred cleanup
private bool allocateVlaVariable(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] cName, creek.types.TypeId arrayType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId lengthExpr, size_t depth) {
	immutable elemType = creek.types.typeOf(*state.types, arrayType).inner;
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	immutable lenVal = creek.emit_expr.emitRvalue(state, lengthExpr, depth + 1);
	if (!lenVal.valid) return false;
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable u64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	immutable lenU64 = creek.emit_state.emitConvert(state, lenVal.doirName, lenVal.typeId, u64Id);
	immutable elemSizeComp = creek.emit_state.emitUnaryCall(state, u64Doir, "creek.ops.sizeof_bytes", elemDoir);
	immutable elemSizeRt = creek.emit_state.emitUnaryCall(state, u64Doir, "std.comptime_to_runtime", elemSizeComp);
	immutable byteCount = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", lenU64, elemSizeRt);

	size_t vlaAlign = creek.types.typeAlignBytes(*state.types, elemType);
	if (spec.alignBytes > vlaAlign) vlaAlign = spec.alignBytes;
	if (vlaAlign < 8) vlaAlign = 8;
	immutable alignRt = creek.emit_state.emitRuntimeInteger(state, u64Id, cast(ulong) vlaAlign, creek.emit_state.SignKind.positive);
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable rawPtr = creek.emit_state.emitBinaryCall(state, bpDoir, "std.os.heap.allocate", byteCount, alignRt);
	if (rawPtr == doir.core.strings.refused) return creek.emit_state.failEmit(state, "out of memory emitting VLA allocation");

	immutable deferBlockName = creek.emit_state.freshName(state, "_vla_free_");
	immutable blockType = doir.core.strings.intern(*state.strings, "block");
	auto cleanupBlock = doir.core.builders.pushBlock(state.activeBlock, deferBlockName, blockType);
	if (cleanupBlock.block == ecrs.registry.invalidEntity) return creek.emit_state.failEmit(state, "out of memory emitting VLA cleanup block");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[1] freeArgs = [rawPtr];
	immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
	if (doir.core.builders.pushCall(cleanupBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.os.heap.free"), freeArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(cleanupBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.block_result"), nothingArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting VLA defer cleanup");
	immutable doir.core.strings.StringId[1] deferArgs = [deferBlockName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.defer"), deferArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory registering VLA defer");

	immutable ptrType = creek.types.makePointer(*state.types, elemType, topQuals);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable ptrPtrType = creek.types.makePointer(*state.types, ptrType);
	immutable ptrPtrDoir = creek.types.ensureDoirType(*state.types, ptrPtrType, state.typesBlock, *state.strings);
	immutable typedPtr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.reinterpret_bits", rawPtr);
	immutable slotId = creek.emit_state.emitUnaryCall(state, ptrPtrDoir, "std.stack.allocate", ptrDoir);
	if (creek.emit_state.emitBinaryCall(state, ptrDoir, "std.pointers.store", slotId, typedPtr) == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory storing VLA slot");

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering VLA variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = ptrType;
	entry.kind = creek.emit_state.SymbolKind.localSlot;
	entry.vlaSizeName = byteCount;
	entry.isVla = true;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

// bounded: `creek.emit_state.maxEmitDepth`, pure-SSA comptime local binding without stack allocation
private bool bindPureComptimeLocal(ref creek.emit_state.EmitState state, const(char)[] cName, creek.types.TypeId varType, ecrs.registry.EntityId initNode, size_t depth, ref doir.core.strings.StringId bindingIdOut) {
	immutable ssaId = creek.emit_init.emitPureComptimeLocalValue(state, varType, initNode, depth + 1);
	if (ssaId == doir.core.strings.refused) return false;
	bindingIdOut = ssaId;
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const refCopy = fp.string.clone(doir.core.strings.text(*state.strings, ssaId));
	if (nameCopy.isNull || refCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!refCopy.isNull) { auto owned = cast(fp.string.String) refCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering pure comptime local");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) refCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.comptimeParam;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

// bounded: `creek.emit_state.maxEmitDepth`, local stack allocation and initializer
private bool allocateLocalVariable(ref creek.emit_state.EmitState state, const(char)[] cName, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, size_t alignBytes, bool isConstexpr, ecrs.registry.EntityId initNode, size_t depth, ref doir.core.strings.StringId slotIdOut) {
	varType = creek.emit_init.inferArrayTypeFromInitializer(state, varType, initNode, depth + 1);
	immutable valDoir = creek.emit_state.emitTypeName(state, varType);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoir = creek.emit_state.emitTypeName(state, ptrType);
	immutable slotId = creek.emit_state.freshName(state, "_loc_");
	slotIdOut = slotId;
	if (alignBytes > 0) {
		immutable alignConst = creek.emit_state.freshName(state, "_c_lal_");
		immutable ptrSizeId = doir.core.strings.intern(*state.strings, "std.pointer_sized");
		if (doir.core.builders.pushConstant(state.activeBlock, alignConst, ptrSizeId, doir.core.components.ast.integerConstant(cast(ulong) alignBytes)) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting stack alignment constant");
		immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate_aligned");
		immutable doir.core.strings.StringId[2] allocArgs = [valDoir, alignConst];
		if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory allocating aligned local stack slot");
	} else {
		immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
		immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
		if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory allocating local stack slot");
	}

	if (initNode != ecrs.registry.invalidEntity && !creek.emit_init.emitLocalInitializer(state, slotId, varType, initNode, depth + 1))
		return false;
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering local variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.localSlot;
	entry.doirMaterialized = true;
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	attachConstexprValue(state, entry, isConstexpr, initNode, varType, depth);
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private void attachConstexprValue(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry entry, bool isConstexpr, ecrs.registry.EntityId initNode, creek.types.TypeId varType, size_t depth) {
	if (!isConstexpr || initNode == ecrs.registry.invalidEntity) return;
	auto folded = creek.emit_types.evaluateConstantExpr(state, initNode, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		entry.hasConstexprValue = true;
		entry.constantValue = folded.signedValue;
		entry.isUnsignedConstant = !creek.types.isSignedKind(creek.types.typeOf(*state.types, varType).kind);
	}
}

private fp.string.String makeUnitDoirName(ref const creek.emit_state.EmitState state, const(char)[] nameSlice, bool isStatic) {
	if (isStatic && (state.tuCount > 1 || state.currentNamespace != 0)) {
		fp.string.String mangled;
		if (!fp.string.concatenate(mangled, "_c_tu") || !fp.string.numbers.appendUnsigned(mangled, cast(ulong) state.tuIndex)
			|| !fp.string.concatenate(mangled, "_ns") || !fp.string.numbers.appendUnsigned(mangled, cast(ulong) state.currentNamespace)
			|| !fp.string.concatenate(mangled, "_") || !fp.string.concatenate(mangled, nameSlice)) {
			fp.string.free(mangled);
			return fp.string.String.init;
		}
		return mangled;
	}
	const copy = fp.string.clone(nameSlice);
	return copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get;
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning declaration_specifiers for one storage class keyword
private bool specHasStorageWord(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(char)[] targetWord, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return false;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.storageClassSpecifier)
		return creek.emit_types.extractIdentifierText(state, node) == targetWord;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (specHasStorageWord(state, child, targetWord, depth + 1)) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, extracting the declared identifier name directly from a declarator CST
private const(char)[] extractDeclaratorNameCst(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return null;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.qualifiedIdentifier) return creek.emit_types.extractIdentifierText(state, node);
	if (rule == rules.declaratorSuffix || rule == rules.arrayDeclaratorSuffix || rule == rules.functionDeclaratorSuffix)
		return null;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		const found = extractDeclaratorNameCst(state, child, depth + 1);
		if (found.length > 0) return found;
	}
	return null;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a top-level declarator is a function prototype
private bool declaratorLooksLikeFunctionCst(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || declNode == ecrs.registry.invalidEntity) return false;
	const rules = &state.grammar.rules;
	immutable direct = creek.emit_types.findDirectChild(state, declNode, rules.directDeclarator);
	if (direct == ecrs.registry.invalidEntity) return false;
	foreach (child; parse.cst.childrenOf(*state.store, direct)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.functionDeclaratorSuffix) return true;
		if (rule == rules.declaratorSuffix && creek.emit_types.findDirectChild(state, child, rules.functionDeclaratorSuffix) != ecrs.registry.invalidEntity)
			return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, `if`/`else` and `switch` lowering
private bool emitSelectionStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (fp.string.startsWith(creek.emit_types.cstTrimmedText(state, node), "switch"))
		return emitSwitchStatement(state, node, depth);
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	if (condNode == ecrs.registry.invalidEntity || thenNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "unsupported selection statement");

	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth);
	if (!condVal.valid) return false;
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	if (!subtreeContainsLabel(state, thenNode) && !subtreeContainsLabel(state, elseNode))
		return emitStructuredSelection(state, flag, thenNode, elseNode, depth);
	immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", flag);
	immutable falseLabel = creek.emit_state.freshName(state, "_if_else_");
	immutable endLabel = elseNode != ecrs.registry.invalidEntity ? creek.emit_state.freshName(state, "_if_end_") : falseLabel;

	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", notFlag, falseLabel);
	if (!emitSingleStatementBranch(state, thenNode, depth + 1)) return false;
	immutable thenTerminated = state.blockTerminated;

	if (elseNode != ecrs.registry.invalidEntity) {
		if (!thenTerminated) emitJumpTo(state, endLabel);
		emitPlaceLabel(state, falseLabel);
		state.blockTerminated = false;
		if (!emitSingleStatementBranch(state, elseNode, depth + 1)) return false;
		immutable elseTerminated = state.blockTerminated;
		if (!thenTerminated || !elseTerminated) {
			emitPlaceLabel(state, endLabel);
			state.blockTerminated = false;
		} else {
			state.blockTerminated = true;
		}
	} else {
		emitPlaceLabel(state, falseLabel);
		state.blockTerminated = false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, structured DOIR `std.if` lowering for label-free `if`/`else` statements
private bool emitStructuredSelection(ref creek.emit_state.EmitState state, doir.core.strings.StringId condFlag, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, size_t depth) @trusted {
	immutable thenName = creek.emit_state.freshName(state, "_sift_");
	immutable elseName = creek.emit_state.freshName(state, "_sife_");
	immutable thenOutcome = emitStmtIfBranchBlock(state, thenName, thenNode, depth + 1);
	if (!thenOutcome.ok) return false;
	immutable elseOutcome = emitStmtIfBranchBlock(state, elseName, elseNode, depth + 1);
	if (!elseOutcome.ok) return false;

	immutable doir.core.strings.StringId[3] ifArgs = [condFlag, thenName, elseName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting structured `std.if`");
	if (thenOutcome.terminated && elseOutcome.terminated)
		return emitHaltTerminator(state);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting one statement branch block for `emitStructuredSelection`
private BranchEmitOutcome emitStmtIfBranchBlock(ref creek.emit_state.EmitState state, doir.core.strings.StringId blkName, ecrs.registry.EntityId branchNode, size_t depth) @trusted {
	BranchEmitOutcome outcome;
	immutable branchBlkId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (branchBlkId == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating `if` branch block");
		return outcome;
	}
	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = branchBlkId;
	state.blockTerminated = false;

	bool ok = true;
	if (branchNode != ecrs.registry.invalidEntity)
		ok = emitSingleStatementBranch(state, branchNode, depth + 1);
	if (ok && !state.blockTerminated)
		ok = emitNothingBlockResult(state);

	outcome.ok = ok;
	outcome.terminated = state.blockTerminated;
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	return outcome;
}

private struct SwitchDispatchArm {
	long caseValue = 0;
	bool isUnsigned = false;
	doir.core.strings.StringId labelName = doir.core.strings.unnamed;
}

// bounded: `creek.emit_state.maxEmitDepth`, `switch` pre-scan, dispatch, and body lowering
private bool emitSwitchStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.statement);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed switch statement");

	immutable rawVal = creek.emit_expr.emitRvalue(state, exprNode, depth + 1);
	if (!rawVal.valid) return false;
	immutable promotedType = creek.types.integerPromote(*state.types, rawVal.typeId);
	immutable switchVal = creek.emit_state.emitConvert(state, rawVal.doirName, rawVal.typeId, promotedType);

	creek.emit_state.SwitchFrame frame;
	frame.entryScopeDepth = fp.dynarray.size(state.scopes);
	fp.dynarray.DynamicArray!SwitchDispatchArm arms;
	scope(exit) fp.dynarray.free(arms);
	doir.core.strings.StringId defaultLabel = doir.core.strings.refused;
	if (!collectSwitchLabels(state, bodyNode, frame, arms, defaultLabel, depth + 1)) {
		fp.dynarray.free(frame.bindings);
		return false;
	}

	immutable endLabel = creek.emit_state.freshName(state, "_sw_end_");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.numbers.u1");
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	foreach (ref arm; fp.dynarray.slice(arms)) {
		immutable isNeg = !arm.isUnsigned && arm.caseValue < 0 && creek.types.isSignedKind(creek.types.typeOf(*state.types, promotedType).kind);
		immutable magnitude = isNeg ? (0UL - cast(ulong) arm.caseValue) : cast(ulong) arm.caseValue;
		immutable armConst = creek.emit_state.emitRuntimeInteger(state, promotedType, magnitude, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
		immutable matched = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_equal", switchVal, armConst);
		cast(void) creek.emit_state.emitBinaryCall(state, bpDoir, "std.jump_to_if", matched, arm.labelName);
	}
	emitJumpTo(state, defaultLabel != doir.core.strings.refused ? defaultLabel : endLabel);

	if (!fp.dynarray.pushBack(state.switchStack, frame)) {
		fp.dynarray.free(frame.bindings);
		return creek.emit_state.failEmit(state, "out of memory pushing switch frame");
	}
	scope(exit) {
		immutable lastIdx = fp.dynarray.size(state.switchStack) - 1;
		fp.dynarray.free(state.switchStack[lastIdx].bindings);
		fp.dynarray.removeAt(state.switchStack, lastIdx);
	}
	creek.emit_state.LoopTargets swTarget;
	swTarget.breakLabel = endLabel;
	swTarget.continueLabel = doir.core.strings.refused;
	swTarget.kind = creek.emit_state.LoopKind.switchStmt;
	if (!creek.emit_state.pushLoopTarget(state, swTarget)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	immutable unwrappedBody = creek.emit_types.unwrapControlStatement(state, bodyNode);
	if (parse.cst.syntaxNodeOf(*state.store, unwrappedBody).ruleId == rules.blockExpression) {
		if (!emitBlockItemsFlat(state, unwrappedBody, depth + 1)) return false;
	} else {
		if (!emitStatement(state, bodyNode, depth + 1)) return false;
	}
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting direct `case`/`default` labels for one switch
private bool collectSwitchLabels(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref creek.emit_state.SwitchFrame frame, ref fp.dynarray.DynamicArray!SwitchDispatchArm arms, ref doir.core.strings.StringId defaultLabel, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return true;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.selectionStatement && fp.string.startsWith(creek.emit_types.cstTrimmedText(state, node), "switch"))
		return true;
	if (rule == rules.label) {
		const raw = creek.emit_types.cstTrimmedText(state, node);
		if (fp.string.startsWith(raw, "case")) {
			immutable constExpr = creek.emit_types.findDirectChild(state, node, rules.constantExpression);
			auto folded = creek.emit_types.evaluateConstantExpr(state, constExpr, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer)
				return creek.emit_state.failEmit(state, "`case` label requires an integer constant expression");
			immutable lbl = creek.emit_state.freshName(state, "_sw_case_");
			if (!fp.dynarray.pushBack(frame.bindings, creek.emit_state.SwitchCaseBinding(node, lbl))
				|| !fp.dynarray.pushBack(arms, SwitchDispatchArm(folded.signedValue, folded.isUnsigned, lbl)))
				return creek.emit_state.failEmit(state, "out of memory recording switch case");
		} else if (fp.string.startsWith(raw, "default")) {
			if (defaultLabel != doir.core.strings.refused)
				return creek.emit_state.failEmit(state, "duplicate `default:` label in switch statement");
			defaultLabel = creek.emit_state.freshName(state, "_sw_def_");
			if (!fp.dynarray.pushBack(frame.bindings, creek.emit_state.SwitchCaseBinding(node, defaultLabel)))
				return creek.emit_state.failEmit(state, "out of memory recording switch default");
		}
		return true;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (!collectSwitchLabels(state, child, frame, arms, defaultLabel, depth + 1)) return false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `while`, `for`, `do ... while` lowering
private bool emitIterationStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	immutable parts = extractLoopParts(state, node);
	if (parts.bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "unsupported iteration statement");
	if (parts.elseNode != ecrs.registry.invalidEntity && !requireCreekDialect(state, "loop `else` clause"))
		return false;
	return emitVoidLoopWithParts(state, parts, null, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, statement-position `while`/`for`/`do` loop with optional label and `else`
private bool emitVoidLoopWithParts(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, size_t depth) @trusted {
	if (parts.kind == LoopForm.forLoop)
		return emitForLoopCore(state, parts, labelName, doir.core.strings.unnamed, creek.types.invalidType, false, depth);
	if (parts.kind == LoopForm.whileLoop)
		return emitWhileLoopCore(state, parts, labelName, doir.core.strings.unnamed, creek.types.invalidType, false, depth);
	return emitDoWhileLoopCore(state, parts, labelName, doir.core.strings.unnamed, creek.types.invalidType, false, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, `while` loop lowering (void or `break expr;` value form)
private bool emitWhileLoopCore(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, doir.core.strings.StringId resultSlot, creek.types.TypeId resultType, bool yieldsValue, size_t depth) @trusted {
	immutable condLabel = creek.emit_state.freshName(state, "_wh_cond_");
	immutable elseLabel = parts.elseNode != ecrs.registry.invalidEntity ? creek.emit_state.freshName(state, "_wh_else_") : doir.core.strings.refused;
	immutable endLabel = creek.emit_state.freshName(state, "_wh_end_");
	immutable naturalExit = elseLabel != doir.core.strings.refused ? elseLabel : endLabel;

	emitPlaceLabel(state, condLabel);
	immutable condVal = creek.emit_expr.emitRvalue(state, parts.condNode, depth);
	if (!condVal.valid) return false;
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", flag);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", notFlag, naturalExit);

	creek.emit_state.LoopTargets target;
	target.breakLabel = endLabel;
	target.continueLabel = condLabel;
	target.resultSlot = resultSlot;
	target.resultType = resultType;
	target.kind = yieldsValue ? creek.emit_state.LoopKind.breakValueLoop : creek.emit_state.LoopKind.statementLoop;
	target.hasValueResult = yieldsValue;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	if (!emitSingleStatementBranch(state, parts.bodyNode, depth + 1)) return false;
	if (!state.blockTerminated) emitJumpTo(state, condLabel);
	if (elseLabel != doir.core.strings.refused) {
		emitPlaceLabel(state, elseLabel);
		state.blockTerminated = false;
		if (!emitLoopElseClause(state, parts.elseNode, resultSlot, resultType, yieldsValue, depth + 1)) return false;
	}
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `for` loop lowering (void or `break expr;` value form)
private bool emitForLoopCore(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, doir.core.strings.StringId resultSlot, creek.types.TypeId resultType, bool yieldsValue, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	if (parts.initNode != ecrs.registry.invalidEntity && !emitForInit(state, parts.initNode, depth + 1))
		return false;
	immutable condLabel = creek.emit_state.freshName(state, "_for_cond_");
	immutable stepLabel = creek.emit_state.freshName(state, "_for_step_");
	immutable elseLabel = parts.elseNode != ecrs.registry.invalidEntity ? creek.emit_state.freshName(state, "_for_else_") : doir.core.strings.refused;
	immutable endLabel = creek.emit_state.freshName(state, "_for_end_");
	immutable naturalExit = elseLabel != doir.core.strings.refused ? elseLabel : endLabel;

	emitPlaceLabel(state, condLabel);
	if (parts.condNode != ecrs.registry.invalidEntity) {
		immutable condVal = creek.emit_expr.emitRvalue(state, parts.condNode, depth + 1);
		if (!condVal.valid) return false;
		immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
		immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", flag);
		cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", notFlag, naturalExit);
	}

	creek.emit_state.LoopTargets target;
	target.breakLabel = endLabel;
	target.continueLabel = stepLabel;
	target.resultSlot = resultSlot;
	target.resultType = resultType;
	target.kind = yieldsValue ? creek.emit_state.LoopKind.breakValueLoop : creek.emit_state.LoopKind.statementLoop;
	target.hasValueResult = yieldsValue;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	if (!emitSingleStatementBranch(state, parts.bodyNode, depth + 1)) return false;
	emitPlaceLabel(state, stepLabel);
	state.blockTerminated = false;
	if (parts.stepNode != ecrs.registry.invalidEntity && !creek.emit_expr.emitExpression(state, parts.stepNode, depth + 1).valid)
		return false;
	emitJumpTo(state, condLabel);
	if (elseLabel != doir.core.strings.refused) {
		emitPlaceLabel(state, elseLabel);
		state.blockTerminated = false;
		if (!emitLoopElseClause(state, parts.elseNode, resultSlot, resultType, yieldsValue, depth + 1)) return false;
	}
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

private void splitForHeader(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId headerNode, ref ecrs.registry.EntityId initNode, ref ecrs.registry.EntityId condNode, ref ecrs.registry.EntityId stepNode) @trusted {
	const rules = &state.grammar.rules;
	const headerText = creek.emit_types.cstTrimmedText(state, headerNode);
	size_t firstSemi = fp.pointer.notFound;
	size_t secondSemi = fp.pointer.notFound;
	immutable headerStart = parse.cst.spanOf(*state.store, headerNode).startByte;
	foreach (offset, byteChar; headerText) {
		if (byteChar == ';') {
			if (firstSemi == fp.pointer.notFound) firstSemi = offset;
			else if (secondSemi == fp.pointer.notFound) secondSemi = offset;
		}
	}
	foreach (child; parse.cst.childrenOf(*state.store, headerNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.forInit) {
			initNode = child;
		} else if (rule == rules.expression) {
			immutable relPos = parse.cst.spanOf(*state.store, child).startByte - headerStart;
			if (secondSemi != fp.pointer.notFound && relPos > secondSemi) stepNode = child;
			else condNode = child;
		}
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, `for` initializer
private bool emitForInit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId forInitNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, forInitNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.declaration) return emitLocalDeclaration(state, child, depth);
		if (rule == rules.expression) return creek.emit_expr.emitExpression(state, child, depth).valid;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `do ... while` loop lowering (void or `break expr;` value form)
private bool emitDoWhileLoopCore(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, doir.core.strings.StringId resultSlot, creek.types.TypeId resultType, bool yieldsValue, size_t depth) @trusted {
	immutable topLabel = creek.emit_state.freshName(state, "_do_top_");
	immutable condLabel = creek.emit_state.freshName(state, "_do_cond_");
	immutable endLabel = creek.emit_state.freshName(state, "_do_end_");

	emitPlaceLabel(state, topLabel);
	creek.emit_state.LoopTargets target;
	target.breakLabel = endLabel;
	target.continueLabel = condLabel;
	target.resultSlot = resultSlot;
	target.resultType = resultType;
	target.kind = yieldsValue ? creek.emit_state.LoopKind.breakValueLoop : creek.emit_state.LoopKind.statementLoop;
	target.hasValueResult = yieldsValue;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	if (!emitSingleStatementBranch(state, parts.bodyNode, depth + 1)) return false;
	emitPlaceLabel(state, condLabel);
	state.blockTerminated = false;
	immutable condVal = creek.emit_expr.emitRvalue(state, parts.condNode, depth + 1);
	if (!condVal.valid) return false;
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", flag, topLabel);
	if (parts.elseNode != ecrs.registry.invalidEntity) {
		if (!emitLoopElseClause(state, parts.elseNode, resultSlot, resultType, yieldsValue, depth + 1)) return false;
	}
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `return`, `break`, `continue`, `goto`
private bool emitJumpStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	if (fp.string.startsWith(raw, "goto"))
		return emitGotoJump(state, node);
	if (fp.string.startsWith(raw, "break"))
		return emitBreakJump(state, node, depth);
	if (fp.string.startsWith(raw, "continue"))
		return emitContinueJump(state, node, depth);
	if (fp.string.startsWith(raw, "return"))
		return emitReturnJump(state, node, depth);
	return creek.emit_state.failEmit(state, "unsupported jump statement");
}

private bool emitGotoJump(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	immutable identNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.identifier);
	const targetName = creek.emit_types.extractIdentifierText(state, identNode);
	if (targetName.length == 0) return creek.emit_state.failEmit(state, "malformed `goto` target");
	immutable doirLabel = creek.emit_state.getOrCreateGotoLabel(state, targetName);
	if (doirLabel == doir.core.strings.refused) return creek.emit_state.failEmit(state, "out of memory registering goto target");
	if (!creek.emit_state.recordGotoJump(state, targetName)) return false;
	emitJumpTo(state, doirLabel);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `break [label:] [expr];`
private bool emitBreakJump(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const(char)[] jumpLabel;
	ecrs.registry.EntityId jumpExpr = ecrs.registry.invalidEntity;
	creek.emit_types.extractJumpLabelAndExpr(state, node, jumpLabel, jumpExpr);
	if ((jumpLabel.length > 0 || jumpExpr != ecrs.registry.invalidEntity) && !requireCreekDialect(state, "labeled or value-bearing `break`"))
		return false;

	immutable targetIdx = resolveJumpTarget(state, jumpLabel, jumpExpr != ecrs.registry.invalidEntity, true);
	if (targetIdx == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, jumpLabel.length > 0 ? "unknown `break` target label" : "`break` outside loop, switch, or breakable block");
	if (state.activeDeferId != 0 && targetIdx < state.deferLoopFloor)
		return creek.emit_state.failEmit(state, "`break` cannot escape a `defer` body (CK-DeferEscape)");
	if (crossesDynamicCollectingLoop(state, targetIdx))
		return creek.emit_state.failEmit(state, "cannot `break` across a dynamic-size value-collecting loop (CK-LoopEscape)");

	const target = &state.loopStack[targetIdx];
	if (target.kind == creek.emit_state.LoopKind.collectDynamicLoop || target.kind == creek.emit_state.LoopKind.collectFixedLoop)
		return creek.emit_state.failEmit(state, "cannot `break` out of a value-collecting loop (CK-LoopCollect)");
	if (jumpExpr != ecrs.registry.invalidEntity) {
		if (!target.hasValueResult)
			return creek.emit_state.failEmit(state, "`break` with a value targets a non-value loop or block");
		if (!storeYieldIntoSlot(state, jumpExpr, target.resultSlot, target.resultType, depth + 1))
			return false;
	} else if (target.hasValueResult) {
		return creek.emit_state.failEmit(state, "value-yielding loop or block requires `break` with a value");
	}
	emitJumpTo(state, target.breakLabel);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `continue [label:] [expr];`
private bool emitContinueJump(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const(char)[] jumpLabel;
	ecrs.registry.EntityId jumpExpr = ecrs.registry.invalidEntity;
	creek.emit_types.extractJumpLabelAndExpr(state, node, jumpLabel, jumpExpr);
	if ((jumpLabel.length > 0 || jumpExpr != ecrs.registry.invalidEntity) && !requireCreekDialect(state, "labeled or value-bearing `continue`"))
		return false;

	immutable targetIdx = resolveJumpTarget(state, jumpLabel, jumpExpr != ecrs.registry.invalidEntity, false);
	if (targetIdx == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, jumpLabel.length > 0 ? "unknown `continue` target label" : "`continue` outside loop");
	if (state.activeDeferId != 0 && targetIdx < state.deferLoopFloor)
		return creek.emit_state.failEmit(state, "`continue` cannot escape a `defer` body (CK-DeferEscape)");
	if (crossesDynamicCollectingLoop(state, targetIdx))
		return creek.emit_state.failEmit(state, "cannot `continue` across a dynamic-size value-collecting loop (CK-LoopEscape)");

	const target = &state.loopStack[targetIdx];
	if (target.kind == creek.emit_state.LoopKind.switchStmt || target.kind == creek.emit_state.LoopKind.valueBlock)
		return creek.emit_state.failEmit(state, "`continue` cannot target a `switch` or block");
	immutable isCollect = target.kind == creek.emit_state.LoopKind.collectFixedLoop || target.kind == creek.emit_state.LoopKind.collectDynamicLoop;
	if (isCollect) {
		if (jumpExpr == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "`continue` in a value-collecting loop must provide a value (CK-LoopCollect)");
		if (!storeYieldIntoSlot(state, jumpExpr, target.resultSlot, target.resultType, depth + 1))
			return false;
	} else if (jumpExpr != ecrs.registry.invalidEntity) {
		return creek.emit_state.failEmit(state, "`continue` with a value is only valid in a value-collecting loop");
	}
	emitJumpTo(state, target.continueLabel);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `return [expr];`
private bool emitReturnJump(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (state.activeDeferId != 0)
		return creek.emit_state.failEmit(state, "`return` cannot escape a `defer` body (CK-DeferEscape)");
	immutable exprNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.expression);
	if (exprNode == ecrs.registry.invalidEntity || creek.types.typeOf(*state.types, state.currentReturnType).kind == creek.types.TypeKind.void_) {
		if (exprNode != ecrs.registry.invalidEntity && !creek.emit_expr.emitExpression(state, exprNode, depth).valid)
			return false;
		return emitVoidReturn(state);
	}
	immutable returnValue = creek.emit_expr.emitRvalue(state, exprNode, depth);
	if (!returnValue.valid) return false;
	immutable converted = creek.emit_state.emitConvert(state, returnValue.doirName, returnValue.typeId, state.currentReturnType);
	return emitValueReturn(state, converted);
}

private void emitPlaceLabel(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelName) {
	immutable labelType = doir.core.strings.intern(*state.strings, "std.label");
	immutable placeCallee = doir.core.strings.intern(*state.strings, "std.place_label");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) doir.core.builders.pushCall(state.activeBlock, labelName, labelType, placeCallee, emptyArgs[]);
}

private void emitJumpTo(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelName) {
	cast(void) creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to", labelName);
	state.blockTerminated = true;
}

private bool emitVoidReturn(ref creek.emit_state.EmitState state) {
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable nothingArg = doir.core.strings.intern(*state.strings, "std.nothing");
	immutable doir.core.strings.StringId[1] arguments = [nothingArg];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, retCallee, arguments[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting void return");
	state.blockTerminated = true;
	return true;
}

private bool emitValueReturn(ref creek.emit_state.EmitState state, doir.core.strings.StringId valueName) {
	if (valueName == doir.core.strings.refused) return false;
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable doir.core.strings.StringId[1] arguments = [valueName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, retCallee, arguments[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting return");
	state.blockTerminated = true;
	return true;
}


// --- Creek expression blocks, expression `if`, expression loops, and `defer` -

private enum LoopForm : ubyte {
	forLoop,
	whileLoop,
	doWhileLoop,
}

private struct LoopParts {
	LoopForm kind = LoopForm.forLoop;
	ecrs.registry.EntityId initNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId stepNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
}

private struct DeferredLocalInit {
	doir.core.strings.StringId slotId = doir.core.strings.unnamed;
	creek.types.TypeId varType = creek.types.invalidType;
	ecrs.registry.EntityId initNode = ecrs.registry.invalidEntity;
}

private bool requireCreekDialect(ref creek.emit_state.EmitState state, const(char)[] feature) {
	if (state.grammar.dialect == creek.driver.Dialect.creek) return true;
	fp.string.String message;
	scope(exit) fp.string.free(message);
	cast(void) fp.string.append(message, feature, " requires Creek dialect mode (--std=creek or .ck)");
	return creek.emit_state.failEmit(state, fp.string.slice(message));
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a `block_expression` has a direct `defer` item (without crossing nested blocks)
private bool directBlockContainsDefer(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.blockItem) continue;
		if (creek.emit_types.findDirectChild(state, child, rules.deferStatement) != ecrs.registry.invalidEntity)
			return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting a `switch` block's items flat so `case` labels stay in the switch block
private bool emitBlockItemsFlat(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (shouldSkipDeadItem(state, child)) continue;
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
			if (!emitBlockItem(state, child, depth + 1)) return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, wrapping an unbraced `defer` branch/body in `std.run_block`
private bool emitSingleStatementBranch(ref creek.emit_state.EmitState state, ecrs.registry.EntityId stmtNode, size_t depth) @trusted {
	immutable unwrapped = creek.emit_types.unwrapControlStatement(state, stmtNode);
	if (parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId != state.grammar.rules.deferStatement)
		return emitStatement(state, stmtNode, depth);

	immutable blkName = creek.emit_state.freshName(state, "_defwrap_");
	immutable wrapBlockId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (wrapBlockId == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unbraced defer wrapper");
	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = wrapBlockId;
	state.blockTerminated = false;
	bool ok = creek.emit_state.pushScope(state);
	if (ok) {
		scope(exit) creek.emit_state.popScope(state);
		ok = emitDeferStatement(state, unwrapped, depth + 1) && emitNothingBlockResult(state);
	}
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	if (!ok) return false;
	immutable doir.core.strings.StringId[1] runArgs = [blkName];
	return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.run_block"), runArgs[]) != ecrs.registry.invalidEntity;
}

private bool emitNothingBlockResult(ref creek.emit_state.EmitState state) {
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable brCallee = doir.core.strings.intern(*state.strings, "std.block_result");
	immutable doir.core.strings.StringId[1] resultArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, brCallee, resultArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting void block_result");
	return true;
}

private bool emitValueBlockResult(ref creek.emit_state.EmitState state, doir.core.strings.StringId valueName) {
	if (valueName == doir.core.strings.refused) return false;
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable brCallee = doir.core.strings.intern(*state.strings, "std.block_result");
	immutable doir.core.strings.StringId[1] resultArgs = [valueName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, brCallee, resultArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting value block_result");
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting a block's trailing value node (`tail_expression` or trailing braced item)
private creek.emit_state.EmittedValue emitTailNodeValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId tailNode, creek.types.TypeId expectedType, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, tailNode).ruleId;
	if (rule == rules.tailExpression)
		return creek.emit_expr.emitRvalue(state, tailNode, depth + 1);
	if (rule == rules.blockItem) {
		foreach (child; parse.cst.childrenOf(*state.store, tailNode)) {
			immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (childRule == rules.comptimeStatement)
				return creek.emit_comptime.emitComptimeExprValue(state, child, expectedType, depth + 1);
			if (childRule == rules.labeledItem)
				return emitLabeledItemAsValue(state, child, expectedType, depth + 1);
			if (childRule == rules.unlabeledStatement) {
				immutable inner = creek.emit_types.unwrapControlStatement(state, child);
				immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
				if (innerRule == rules.blockExpression)
					return emitBlockExprValue(state, inner, null, expectedType, depth + 1);
				if (innerRule == rules.selectionStatement)
					return emitIfExprValue(state, inner, expectedType, depth + 1);
				if (innerRule == rules.iterationStatement)
					return emitLoopExprValue(state, inner, null, expectedType, doir.core.strings.unnamed, depth + 1);
			}
		}
	}
	return creek.emit_expr.emitRvalue(state, tailNode, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting a trailing labeled loop or block as a value expression
private creek.emit_state.EmittedValue emitLabeledItemAsValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, creek.types.TypeId expectedType, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const(char)[] labelName;
	foreach (child; parse.cst.childrenOf(*state.store, itemNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.label) {
			if (!placeCstLabel(state, child, labelName)) return creek.emit_state.EmittedValue.init;
		} else if (rule == rules.unlabeledStatement) {
			immutable inner = creek.emit_types.unwrapControlStatement(state, child);
			immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
			if (innerRule == rules.blockExpression)
				return emitBlockExprValue(state, inner, labelName, expectedType, depth + 1);
			if (innerRule == rules.iterationStatement)
				return emitLoopExprValue(state, inner, labelName, expectedType, doir.core.strings.unnamed, depth + 1);
			if (innerRule == rules.selectionStatement)
				return emitIfExprValue(state, inner, expectedType, depth + 1);
		}
	}
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, straight-line expression block lowering directly to `std.run_block` (`CK-Block`)
private creek.emit_state.EmittedValue emitSimpleBlockExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, ecrs.registry.EntityId tailNode, creek.types.TypeId expectedType, size_t depth) @trusted {
	immutable blkName = creek.emit_state.freshName(state, "_eblk_");
	immutable innerBlockId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (innerBlockId == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating expression block");
		return creek.emit_state.EmittedValue.init;
	}
	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = innerBlockId;
	state.blockTerminated = false;

	creek.types.TypeId resultType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	bool isVoid = true;
	bool ok = creek.emit_state.pushScope(state);
	if (ok) {
		scope(exit) creek.emit_state.popScope(state);
		const rules = &state.grammar.rules;
		foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
			if (child == tailNode) continue;
			if (shouldSkipDeadItem(state, child)) continue;
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
				if (!emitBlockItem(state, child, depth + 1)) { ok = false; break; }
			}
		}
		if (ok && tailNode != ecrs.registry.invalidEntity && !state.blockTerminated) {
			immutable tailVal = emitTailNodeValue(state, tailNode, expectedType, depth + 1);
			if (!tailVal.valid) {
				ok = false;
			} else if (!state.blockTerminated && !tailVal.isVoid) {
				immutable destType = (expectedType != creek.types.invalidType && creek.types.typeOf(*state.types, expectedType).kind != creek.types.TypeKind.void_)
					? expectedType
					: tailVal.typeId;
				immutable conv = creek.emit_state.emitConvert(state, tailVal.doirName, tailVal.typeId, destType);
				resultType = destType;
				isVoid = false;
				ok = emitValueBlockResult(state, conv);
			} else if (!state.blockTerminated) {
				ok = emitNothingBlockResult(state);
			}
		} else if (ok && !state.blockTerminated) {
			ok = emitNothingBlockResult(state);
		}
	}
	immutable innerTerminated = state.blockTerminated;
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	if (!ok) return creek.emit_state.EmittedValue.init;

	immutable resDoir = isVoid
		? doir.core.strings.intern(*state.strings, "void")
		: creek.emit_state.emitTypeName(state, resultType);
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ebres_");
	immutable doir.core.strings.StringId[1] runArgs = [blkName];
	if (doir.core.builders.pushCall(state.activeBlock, resName, resDoir, doir.core.strings.intern(*state.strings, "std.run_block"), runArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (innerTerminated && !emitHaltTerminator(state))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, resultType, false, isVoid, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, labeled or freestanding early-break expression block (`blk: { if (c) break blk: -1; val }`)
private creek.emit_state.EmittedValue emitBreakableBlockExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, const(char)[] labelName, ref const creek.emit_types.ControlBodyAnalysis info, creek.types.TypeId expectedType, size_t depth) @trusted {
	creek.types.TypeId resType = creek.emit_types.unifyBranchTypes(*state.types, info.tailType, info.breakType);
	if (resType == creek.types.invalidType && expectedType != creek.types.invalidType)
		resType = expectedType;
	immutable isVoid = resType == creek.types.invalidType || creek.types.typeOf(*state.types, resType).kind == creek.types.TypeKind.void_;
	if (isVoid) resType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);

	doir.core.strings.StringId resSlot = doir.core.strings.unnamed;
	doir.core.strings.StringId resDoir = doir.core.strings.intern(*state.strings, "void");
	if (!isVoid) {
		resDoir = creek.emit_state.emitTypeName(state, resType);
		immutable ptrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, resType));
		resSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", resDoir);
		if (resSlot == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	}

	immutable endLabel = creek.emit_state.freshName(state, "_blk_end_");
	immutable blkName = creek.emit_state.freshName(state, "_bblk_");
	immutable innerBlockId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (innerBlockId == ecrs.registry.invalidEntity) return creek.emit_state.EmittedValue.init;

	creek.emit_state.LoopTargets target;
	target.breakLabel = endLabel;
	target.continueLabel = doir.core.strings.refused;
	target.resultSlot = resSlot;
	target.resultType = resType;
	target.kind = creek.emit_state.LoopKind.valueBlock;
	target.hasValueResult = !isVoid;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return creek.emit_state.EmittedValue.init;

	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = innerBlockId;
	state.blockTerminated = false;

	bool ok = creek.emit_state.pushScope(state);
	if (ok) {
		scope(exit) creek.emit_state.popScope(state);
		const rules = &state.grammar.rules;
		foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
			if (child == info.tailNode) continue;
			if (shouldSkipDeadItem(state, child)) continue;
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
				if (!emitBlockItem(state, child, depth + 1)) { ok = false; break; }
			}
		}
		if (ok && info.tailNode != ecrs.registry.invalidEntity && !state.blockTerminated) {
			immutable tailVal = emitTailNodeValue(state, info.tailNode, isVoid ? creek.types.invalidType : resType, depth + 1);
			if (!tailVal.valid) {
				ok = false;
			} else if (!isVoid && !state.blockTerminated && !tailVal.isVoid) {
				immutable conv = creek.emit_state.emitConvert(state, tailVal.doirName, tailVal.typeId, resType);
				ok = creek.emit_state.emitBinaryCall(state, resDoir, "std.pointers.store", resSlot, conv) != doir.core.strings.refused;
			}
		}
		if (ok && !state.blockTerminated)
			ok = emitNothingBlockResult(state);
	}
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	creek.emit_state.popLoopTarget(state);
	if (!ok) return creek.emit_state.EmittedValue.init;

	immutable doir.core.strings.StringId[1] runArgs = [blkName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.run_block"), runArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	if (isVoid) return creek.emit_state.EmittedValue(doir.core.strings.unnamed, resType, false, true, true);
	immutable loaded = creek.emit_state.emitUnaryCall(state, resDoir, "std.pointers.load", resSlot);
	return creek.emit_state.EmittedValue(loaded, resType, false, false, loaded != doir.core.strings.refused);
}

private struct BranchEmitOutcome {
	bool ok = false;
	bool terminated = false;
}

// bounded: `creek.emit_state.maxEmitDepth`, void single-branch `if` expression (`CK-If`)
private creek.emit_state.EmittedValue emitVoidIfExpr(ref creek.emit_state.EmitState state, doir.core.strings.StringId condFlag, ecrs.registry.EntityId thenNode, size_t depth) @trusted {
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable thenName = creek.emit_state.freshName(state, "_ift_");
	immutable elseName = creek.emit_state.freshName(state, "_ife_");
	if (!emitIfBranchBlock(state, thenName, thenNode, voidType, true, depth + 1).ok)
		return creek.emit_state.EmittedValue.init;

	immutable elseBlkId = doir.core.builders.pushBlock(state.activeBlock, elseName, doir.core.strings.intern(*state.strings, "block")).block;
	if (elseBlkId == ecrs.registry.invalidEntity) return creek.emit_state.EmittedValue.init;
	immutable savedBlock = state.activeBlock.block;
	state.activeBlock.block = elseBlkId;
	immutable elseOk = emitNothingBlockResult(state);
	state.activeBlock.block = savedBlock;
	if (!elseOk) return creek.emit_state.EmittedValue.init;

	immutable doir.core.strings.StringId[3] ifArgs = [condFlag, thenName, elseName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, value-producing two-branch `if`/`else` expression (`CK-If`)
private creek.emit_state.EmittedValue emitTwoBranchIfExpr(ref creek.emit_state.EmitState state, doir.core.strings.StringId condFlag, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, creek.types.TypeId expectedType, size_t depth) @trusted {
	immutable thenRaw = inferIfBranchForEmit(state, thenNode, depth + 1);
	immutable elseRaw = inferIfBranchForEmit(state, elseNode, depth + 1);
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);

	creek.types.TypeId resType = creek.types.invalidType;
	bool isVoid = false;
	if (thenRaw == creek.types.invalidType && elseRaw == creek.types.invalidType) {
		resType = voidType;
		isVoid = true;
	} else {
		resType = creek.emit_types.unifyBranchTypes(*state.types, thenRaw, elseRaw);
		if (resType == creek.types.invalidType) {
			cast(void) creek.emit_state.failEmit(state, "incompatible branch types in `if` expression (CK-If)");
			return creek.emit_state.EmittedValue.init;
		}
		isVoid = creek.types.typeOf(*state.types, resType).kind == creek.types.TypeKind.void_;
	}
	if (!isVoid && expectedType != creek.types.invalidType && creek.types.typeOf(*state.types, expectedType).kind == creek.types.TypeKind.void_)
		isVoid = true;

	immutable thenName = creek.emit_state.freshName(state, "_ift_");
	immutable elseName = creek.emit_state.freshName(state, "_ife_");
	immutable thenOutcome = emitIfBranchBlock(state, thenName, thenNode, resType, isVoid, depth + 1);
	if (!thenOutcome.ok) return creek.emit_state.EmittedValue.init;
	immutable elseOutcome = emitIfBranchBlock(state, elseName, elseNode, resType, isVoid, depth + 1);
	if (!elseOutcome.ok) return creek.emit_state.EmittedValue.init;

	immutable resDoir = isVoid
		? doir.core.strings.intern(*state.strings, "void")
		: creek.emit_state.emitTypeName(state, resType);
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ifres_");
	immutable doir.core.strings.StringId[3] ifArgs = [condFlag, thenName, elseName];
	if (doir.core.builders.pushCall(state.activeBlock, resName, resDoir, doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (thenOutcome.terminated && elseOutcome.terminated && !emitHaltTerminator(state))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, isVoid ? voidType : resType, false, isVoid, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, inferring one `if` branch type while treating diverging branches as `invalidType`
private creek.types.TypeId inferIfBranchForEmit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId branchNode, size_t depth) @trusted {
	immutable unwrapped = creek.emit_types.unwrapControlStatement(state, branchNode);
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId;
	if (rule == rules.jumpStatement) return creek.types.invalidType;
	if (rule == rules.blockExpression) {
		immutable tail = creek.emit_types.findBlockValueTail(state, unwrapped);
		if (tail == ecrs.registry.invalidEntity && blockEndsWithJump(state, unwrapped))
			return creek.types.invalidType;
	}
	return creek.emit_types.inferExpressionType(state, unwrapped, depth + 1);
}

private bool blockEndsWithJump(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId lastItem = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem)
			lastItem = child;
	}
	if (lastItem == ecrs.registry.invalidEntity) return false;
	immutable unwrapped = creek.emit_types.unwrapControlStatement(state, lastItem);
	return parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId == rules.jumpStatement;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting one `std.if` branch block (`then` or `else`)
private BranchEmitOutcome emitIfBranchBlock(ref creek.emit_state.EmitState state, doir.core.strings.StringId blkName, ecrs.registry.EntityId branchNode, creek.types.TypeId resultType, bool isVoid, size_t depth) @trusted {
	BranchEmitOutcome outcome;
	immutable branchBlkId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (branchBlkId == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating `if` branch block");
		return outcome;
	}

	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = branchBlkId;
	state.blockTerminated = false;

	bool ok = true;
	immutable unwrapped = creek.emit_types.unwrapControlStatement(state, branchNode);
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId;
	if (rule == rules.jumpStatement || rule == rules.deferStatement) {
		ok = emitStatement(state, unwrapped, depth + 1);
		if (ok && !state.blockTerminated)
			ok = emitNothingBlockResult(state);
	} else if (rule == rules.blockExpression) {
		ok = emitDirectBranchBlock(state, unwrapped, resultType, isVoid, depth + 1);
	} else {
		immutable branchVal = emitBranchNodeValue(state, unwrapped, isVoid ? creek.types.invalidType : resultType, depth + 1);
		if (!branchVal.valid) {
			ok = false;
		} else if (!state.blockTerminated) {
			if (isVoid || branchVal.isVoid) {
				ok = emitNothingBlockResult(state);
			} else {
				immutable conv = creek.emit_state.emitConvert(state, branchVal.doirName, branchVal.typeId, resultType);
				ok = emitValueBlockResult(state, conv);
			}
		}
	}
	outcome.ok = ok;
	outcome.terminated = state.blockTerminated;
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	return outcome;
}

private bool emitHaltTerminator(ref creek.emit_state.EmitState state) {
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable haltCallee = doir.core.strings.intern(*state.strings, "std.halt");
	immutable doir.core.strings.StringId[0] emptyArgs;
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, haltCallee, emptyArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting std.halt");
	state.blockTerminated = true;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting a `block_expression` directly into an `if` branch block so `return` terminates cleanly (`WF-Term`)
private bool emitDirectBranchBlock(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, creek.types.TypeId resultType, bool isVoid, size_t depth) @trusted {
	immutable info = creek.emit_types.analyzeControlBody(state, blockNode, null, creek.emit_types.ControlAnalysisMode.blockBody, depth + 1);
	if (info.hasValueBreak) {
		immutable blockVal = emitBreakableBlockExpr(state, blockNode, null, info, isVoid ? creek.types.invalidType : resultType, depth + 1);
		if (!blockVal.valid) return false;
		if (state.blockTerminated) return true;
		if (isVoid || blockVal.isVoid) return emitNothingBlockResult(state);
		immutable conv = creek.emit_state.emitConvert(state, blockVal.doirName, blockVal.typeId, resultType);
		return emitValueBlockResult(state, conv);
	}
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (child == info.tailNode) continue;
		if (shouldSkipDeadItem(state, child)) continue;
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
			if (!emitBlockItem(state, child, depth + 1)) return false;
		}
	}
	if (info.tailNode != ecrs.registry.invalidEntity && !state.blockTerminated) {
		immutable tailVal = emitTailNodeValue(state, info.tailNode, isVoid ? creek.types.invalidType : resultType, depth + 1);
		if (!tailVal.valid) return false;
		if (state.blockTerminated) return true;
		if (isVoid || tailVal.isVoid) return emitNothingBlockResult(state);
		immutable conv = creek.emit_state.emitConvert(state, tailVal.doirName, tailVal.typeId, resultType);
		return emitValueBlockResult(state, conv);
	}
	return state.blockTerminated ? true : emitNothingBlockResult(state);
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting an `if` branch expression or block without redundant nesting
private creek.emit_state.EmittedValue emitBranchNodeValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.blockExpression)
		return emitBlockExprValue(state, node, null, expectedType, depth + 1);
	if (rule == rules.ifExpression || rule == rules.selectionStatement)
		return emitIfExprValue(state, node, expectedType, depth + 1);
	if (rule == rules.loopExpression || rule == rules.iterationStatement)
		return emitLoopExprValue(state, node, null, expectedType, doir.core.strings.unnamed, depth + 1);
	if (rule == rules.labeledExpression)
		return emitLabeledExprValue(state, node, expectedType, doir.core.strings.unnamed, depth + 1);
	if (rule == rules.expressionStatement) {
		if (!emitExpressionStatement(state, node, depth + 1)) return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	}
	return creek.emit_expr.emitRvalue(state, node, depth + 1);
}

private LoopParts extractLoopParts(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId loopNode) @trusted {
	LoopParts parts;
	const rules = &state.grammar.rules;
	const raw = creek.emit_types.cstTrimmedText(state, loopNode);
	if (fp.string.startsWith(raw, "while")) parts.kind = LoopForm.whileLoop;
	else if (fp.string.startsWith(raw, "do")) parts.kind = LoopForm.doWhileLoop;
	else parts.kind = LoopForm.forLoop;

	foreach (child; parse.cst.childrenOf(*state.store, loopNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.forHeader) {
			splitForHeader(state, child, parts.initNode, parts.condNode, parts.stepNode);
		} else if (rule == rules.expression && parts.condNode == ecrs.registry.invalidEntity) {
			parts.condNode = child;
		} else if (rule == rules.blockExpression || rule == rules.statement || rule == rules.branchExpression) {
			if (parts.bodyNode == ecrs.registry.invalidEntity) parts.bodyNode = child;
			else parts.elseNode = child;
		}
	}
	return parts;
}

// bounded: `creek.emit_state.maxEmitDepth`, analyzing a loop body with any `for_init` declarations visible in scope
private creek.emit_types.ControlBodyAnalysis analyzeLoopWithHeader(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return creek.emit_types.ControlBodyAnalysis.init;
	scope(exit) creek.emit_state.popScope(state);

	if (parts.initNode != ecrs.registry.invalidEntity) {
		immutable declNode = creek.emit_types.findDirectChild(state, parts.initNode, state.grammar.rules.declaration);
		if (declNode != ecrs.registry.invalidEntity)
			registerSpeculativeForInit(state, declNode, depth + 1);
	}
	return creek.emit_types.analyzeControlBody(state, parts.bodyNode, labelName, creek.emit_types.ControlAnalysisMode.loopBody, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, registering `for (int i = 0; ...)` types temporarily during loop analysis
private void registerSpeculativeForInit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return;
	immutable savedFailed = state.failed;
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode, depth + 1);
	state.failed = savedFailed;
	if (!spec.ok) return;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
	scope(exit) fp.dynarray.free(initDecls);
	collectInitDeclarators(state, declNode, initDecls);
	foreach (initDecl; fp.dynarray.slice(initDecls)) {
		immutable declaratorNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
		if (declaratorNode == ecrs.registry.invalidEntity) continue;
		auto resolved = creek.emit_types.resolveDeclarator(state, declaratorNode, spec.baseType, depth + 1, creek.emit_types.specQualifiers(spec));
		scope(exit) creek.emit_types.freeDeclarator(resolved);
		if (!resolved.ok || fp.string.size(resolved.name) == 0) continue;
		creek.types.TypeId varType = resolved.fullType;
		if (spec.isAuto && !spec.hasTypeSpec) {
			immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
			if (initNode != ecrs.registry.invalidEntity)
				varType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode, depth + 1));
		}
		if (varType == creek.types.invalidType) continue;
		creek.emit_state.SymbolEntry entry;
		const copy = fp.string.clone(fp.string.slice(resolved.name));
		if (!copy.isNull) {
			entry.name = cast(fp.string.String) copy.get;
			entry.typeId = varType;
			entry.kind = creek.emit_state.SymbolKind.localSlot;
			cast(void) creek.emit_state.registerSymbol(state, entry);
		}
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a value-collecting loop (`CK-LoopCollect`) onto `creek.control.collect_*`
private creek.emit_state.EmittedValue emitCollectingLoop(ref creek.emit_state.EmitState state, ref const LoopParts parts, ref const creek.emit_types.ControlBodyAnalysis info, const(char)[] labelName, creek.types.TypeId expectedType, doir.core.strings.StringId destArraySlot, size_t depth) @trusted {
	if (parts.elseNode != ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "value-collecting loop cannot have an `else` clause");
		return creek.emit_state.EmittedValue.init;
	}
	if (info.hasBareBreak) {
		cast(void) creek.emit_state.failEmit(state, "cannot `break` out of a value-collecting loop (CK-LoopCollect)");
		return creek.emit_state.EmittedValue.init;
	}
	if (info.hasBareContinue) {
		cast(void) creek.emit_state.failEmit(state, "`continue` in a value-collecting loop must provide a value (CK-LoopCollect)");
		return creek.emit_state.EmittedValue.init;
	}

	immutable isFixedArray = destArraySlot != doir.core.strings.unnamed
		&& expectedType != creek.types.invalidType
		&& creek.types.typeOf(*state.types, expectedType).kind == creek.types.TypeKind.array;
	creek.types.TypeId elemType = creek.emit_types.unifyBranchTypes(*state.types, info.tailType, info.continueType);
	if (isFixedArray) {
		elemType = creek.types.typeOf(*state.types, expectedType).inner;
	} else if (expectedType != creek.types.invalidType && creek.types.typeOf(*state.types, expectedType).kind == creek.types.TypeKind.pointer) {
		elemType = creek.types.typeOf(*state.types, expectedType).inner;
	}
	if (elemType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "cannot deduce element type for value-collecting loop");
		return creek.emit_state.EmittedValue.init;
	}
	if (isFixedArray && !validateFixedLoopTripCount(state, parts, creek.types.typeOf(*state.types, expectedType).arraySize, depth + 1))
		return creek.emit_state.EmittedValue.init;

	if (parts.kind == LoopForm.forLoop)
		return emitCollectingForLoop(state, parts, info, labelName, elemType, expectedType, destArraySlot, isFixedArray, depth + 1);
	return emitCollectingWhileOrDoLoop(state, parts, info, labelName, elemType, expectedType, destArraySlot, isFixedArray, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a value-collecting `for` loop (`creek.control.collect_for_{array,heap}`)
private creek.emit_state.EmittedValue emitCollectingForLoop(ref creek.emit_state.EmitState state, ref const LoopParts parts, ref const creek.emit_types.ControlBodyAnalysis info, const(char)[] labelName, creek.types.TypeId elemType, creek.types.TypeId expectedType, doir.core.strings.StringId destArraySlot, bool isFixedArray, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return creek.emit_state.EmittedValue.init;
	scope(exit) creek.emit_state.popScope(state);

	fp.dynarray.DynamicArray!DeferredLocalInit deferredInits;
	scope(exit) fp.dynarray.free(deferredInits);
	ecrs.registry.EntityId initExprNode = ecrs.registry.invalidEntity;
	if (parts.initNode != ecrs.registry.invalidEntity) {
		immutable declNode = creek.emit_types.findDirectChild(state, parts.initNode, state.grammar.rules.declaration);
		if (declNode != ecrs.registry.invalidEntity) {
			if (!allocateForInitSlots(state, declNode, deferredInits, depth + 1))
				return creek.emit_state.EmittedValue.init;
		} else {
			initExprNode = creek.emit_types.findDirectChild(state, parts.initNode, state.grammar.rules.expression);
		}
	}

	immutable initBlkName = creek.emit_state.freshName(state, "_linit_");
	immutable condBlkName = creek.emit_state.freshName(state, "_lcond_");
	immutable stepBlkName = creek.emit_state.freshName(state, "_lstep_");
	immutable bodyBlkName = creek.emit_state.freshName(state, "_lbody_");

	if (!emitCollectingInitBlock(state, initBlkName, fp.dynarray.slice(deferredInits), initExprNode, depth + 1))
		return creek.emit_state.EmittedValue.init;
	if (!emitCollectingCondBlock(state, condBlkName, parts.condNode, doir.core.strings.unnamed, depth + 1))
		return creek.emit_state.EmittedValue.init;
	if (!emitCollectingStepBlock(state, stepBlkName, parts.stepNode, depth + 1))
		return creek.emit_state.EmittedValue.init;
	if (!emitCollectingBodyBlock(state, bodyBlkName, parts.bodyNode, info, labelName, elemType, isFixedArray, depth + 1))
		return creek.emit_state.EmittedValue.init;

	if (isFixedArray) {
		immutable doir.core.strings.StringId[5] collectArgs = [destArraySlot, initBlkName, condBlkName, stepBlkName, bodyBlkName];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "creek.control.collect_for_array"), collectArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(destArraySlot, expectedType, true, false, true);
	}
	immutable ptrType = creek.types.makePointer(*state.types, elemType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable resName = creek.emit_state.freshName(state, "_lvals_");
	immutable doir.core.strings.StringId[4] heapArgs = [initBlkName, condBlkName, stepBlkName, bodyBlkName];
	if (doir.core.builders.pushCall(state.activeBlock, resName, ptrDoir, doir.core.strings.intern(*state.strings, "creek.control.collect_for_heap"), heapArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, ptrType, false, false, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a value-collecting `while` or `do ... while` loop
private creek.emit_state.EmittedValue emitCollectingWhileOrDoLoop(ref creek.emit_state.EmitState state, ref const LoopParts parts, ref const creek.emit_types.ControlBodyAnalysis info, const(char)[] labelName, creek.types.TypeId elemType, creek.types.TypeId expectedType, doir.core.strings.StringId destArraySlot, bool isFixedArray, size_t depth) @trusted {
	doir.core.strings.StringId doFirstSlot = doir.core.strings.unnamed;
	if (parts.kind == LoopForm.doWhileLoop) {
		immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
		immutable boolDoir = creek.types.ensureDoirType(*state.types, boolType, state.typesBlock, *state.strings);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, boolType), state.typesBlock, *state.strings);
		doFirstSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", boolDoir);
		immutable oneVal = creek.emit_state.emitRuntimeInteger(state, boolType, 1UL, creek.emit_state.SignKind.positive);
		if (doFirstSlot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", doFirstSlot, oneVal) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
	}

	immutable condBlkName = creek.emit_state.freshName(state, "_lcond_");
	immutable bodyBlkName = creek.emit_state.freshName(state, "_lbody_");
	if (!emitCollectingCondBlock(state, condBlkName, parts.condNode, doFirstSlot, depth + 1))
		return creek.emit_state.EmittedValue.init;
	if (!emitCollectingBodyBlock(state, bodyBlkName, parts.bodyNode, info, labelName, elemType, isFixedArray, depth + 1))
		return creek.emit_state.EmittedValue.init;

	if (isFixedArray) {
		immutable doir.core.strings.StringId[3] collectArgs = [destArraySlot, condBlkName, bodyBlkName];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "creek.control.collect_while_array"), collectArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(destArraySlot, expectedType, true, false, true);
	}
	immutable ptrType = creek.types.makePointer(*state.types, elemType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable resName = creek.emit_state.freshName(state, "_lvals_");
	immutable doir.core.strings.StringId[2] heapArgs = [condBlkName, bodyBlkName];
	if (doir.core.builders.pushCall(state.activeBlock, resName, ptrDoir, doir.core.strings.intern(*state.strings, "creek.control.collect_while_heap"), heapArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, ptrType, false, false, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, allocating `for (int i = 0; ...)` stack slots outside `init` block (`B-Scope`)
private bool allocateForInitSlots(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, ref fp.dynarray.DynamicArray!DeferredLocalInit deferredInits, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return true;
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!spec.ok) return creek.emit_state.failEmit(state, "invalid `for`-init declaration specifiers");

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
	scope(exit) fp.dynarray.free(initDecls);
	collectInitDeclarators(state, declNode, initDecls);
	foreach (initDecl; fp.dynarray.slice(initDecls)) {
		immutable declaratorNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
		if (declaratorNode == ecrs.registry.invalidEntity) continue;
		auto resolved = creek.emit_types.resolveDeclarator(state, declaratorNode, spec.baseType, depth + 1, creek.emit_types.specQualifiers(spec));
		scope(exit) creek.emit_types.freeDeclarator(resolved);
		if (!resolved.ok) return creek.emit_state.failEmit(state, "invalid `for`-init declarator");
		const nameSlice = fp.string.slice(resolved.name);
		if (nameSlice.length == 0) continue;
		immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
		creek.types.TypeId fullType = resolved.fullType;
		if (spec.isComptime || (fullType != creek.types.invalidType && creek.types.typeOf(*state.types, fullType).kind == creek.types.TypeKind.type_)) {
			if (!creek.emit_comptime.emitComptimeDecl(state, spec, nameSlice, fullType, initNode, creek.emit_comptime.ComptimeDeclScope.local_, depth + 1)) return false;
			continue;
		}
		if (spec.isAuto && !spec.hasTypeSpec) {
			if (initNode == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "`auto` declaration requires an initializer");
			fullType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode, depth + 1));
		}
		immutable valDoir = creek.types.ensureDoirType(*state.types, fullType, state.typesBlock, *state.strings);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, fullType), state.typesBlock, *state.strings);
		immutable slotId = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", valDoir);
		if (slotId == doir.core.strings.refused) return creek.emit_state.failEmit(state, "out of memory allocating `for`-init slot");
		creek.emit_state.SymbolEntry entry;
		const nameCopy = fp.string.clone(nameSlice);
		const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
		if (nameCopy.isNull || slotCopy.isNull) {
			if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
			if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
			return creek.emit_state.failEmit(state, "out of memory registering `for`-init symbol");
		}
		entry.name = cast(fp.string.String) nameCopy.get;
		entry.doirName = cast(fp.string.String) slotCopy.get;
		entry.typeId = fullType;
		entry.kind = creek.emit_state.SymbolKind.localSlot;
		entry.doirMaterialized = true;
		if (creek.emit_state.registerSymbol(state, entry) is null) return false;
		if (initNode != ecrs.registry.invalidEntity && !fp.dynarray.pushBack(deferredInits, DeferredLocalInit(slotId, fullType, initNode)))
			return creek.emit_state.failEmit(state, "out of memory recording deferred `for` init");
	}
	return true;
}

private bool emitCollectingInitBlock(ref creek.emit_state.EmitState state, doir.core.strings.StringId blkName, const(DeferredLocalInit)[] deferredInits, ecrs.registry.EntityId initExprNode, size_t depth) {
	immutable blkId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (blkId == ecrs.registry.invalidEntity) return creek.emit_state.failEmit(state, "out of memory emitting loop init block");
	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = blkId;
	state.blockTerminated = false;
	bool ok = true;
	foreach (ref item; deferredInits) {
		if (!creek.emit_init.emitLocalInitializer(state, item.slotId, item.varType, item.initNode, depth + 1)) {
			ok = false;
			break;
		}
	}
	if (ok && initExprNode != ecrs.registry.invalidEntity && !creek.emit_expr.emitExpression(state, initExprNode, depth + 1).valid)
		ok = false;
	if (ok) ok = emitNothingBlockResult(state);
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	return ok;
}

private bool emitCollectingCondBlock(ref creek.emit_state.EmitState state, doir.core.strings.StringId blkName, ecrs.registry.EntityId condNode, doir.core.strings.StringId doFirstSlot, size_t depth) {
	immutable blkId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (blkId == ecrs.registry.invalidEntity) return creek.emit_state.failEmit(state, "out of memory emitting loop condition block");
	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = blkId;
	state.blockTerminated = false;
	bool ok = true;
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.numbers.u1");
	if (doFirstSlot != doir.core.strings.unnamed) {
		ok = emitDoWhileFirstFlagCond(state, doFirstSlot, condNode, depth + 1);
	} else if (condNode != ecrs.registry.invalidEntity) {
		immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth + 1);
		ok = condVal.valid;
		if (ok) {
			immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
			ok = emitValueBlockResult(state, flag);
		}
	} else {
		immutable trueComp = creek.emit_state.freshName(state, "_ltrue_");
		ok = doir.core.builders.pushConstant(state.activeBlock, trueComp, u1Doir, doir.core.components.ast.integerConstant(1UL)) != ecrs.registry.invalidEntity;
		if (ok) {
			immutable trueRt = creek.emit_state.emitUnaryCall(state, u1Doir, "std.comptime_to_runtime", trueComp);
			ok = emitValueBlockResult(state, trueRt);
		}
	}
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	return ok;
}

private bool emitDoWhileFirstFlagCond(ref creek.emit_state.EmitState state, doir.core.strings.StringId doFirstSlot, ecrs.registry.EntityId condNode, size_t depth) {
	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable boolDoir = creek.types.ensureDoirType(*state.types, boolType, state.typesBlock, *state.strings);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.numbers.u1");
	immutable loaded = creek.emit_state.emitUnaryCall(state, boolDoir, "std.pointers.load", doFirstSlot);
	immutable isFirst = creek.emit_state.emitToU1(state, loaded, boolType);

	immutable firstName = creek.emit_state.freshName(state, "_dof_");
	immutable nextName = creek.emit_state.freshName(state, "_don_");
	immutable firstBlkId = doir.core.builders.pushBlock(state.activeBlock, firstName, doir.core.strings.intern(*state.strings, "block")).block;
	immutable nextBlkId = doir.core.builders.pushBlock(state.activeBlock, nextName, doir.core.strings.intern(*state.strings, "block")).block;
	if (firstBlkId == ecrs.registry.invalidEntity || nextBlkId == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting do-while condition blocks");

	immutable savedBlock = state.activeBlock.block;
	state.activeBlock.block = firstBlkId;
	immutable zeroVal = creek.emit_state.emitRuntimeInteger(state, boolType, 0UL, creek.emit_state.SignKind.positive);
	bool ok = creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", doFirstSlot, zeroVal) != doir.core.strings.refused;
	immutable trueComp = creek.emit_state.freshName(state, "_dotr_");
	ok = ok && doir.core.builders.pushConstant(state.activeBlock, trueComp, u1Doir, doir.core.components.ast.integerConstant(1UL)) != ecrs.registry.invalidEntity;
	if (ok) ok = emitValueBlockResult(state, creek.emit_state.emitUnaryCall(state, u1Doir, "std.comptime_to_runtime", trueComp));

	state.activeBlock.block = nextBlkId;
	if (ok) {
		immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth + 1);
		ok = condVal.valid && emitValueBlockResult(state, creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId));
	}
	state.activeBlock.block = savedBlock;
	if (!ok) return false;
	immutable goName = creek.emit_state.freshName(state, "_dogo_");
	immutable doir.core.strings.StringId[3] ifArgs = [isFirst, firstName, nextName];
	if (doir.core.builders.pushCall(state.activeBlock, goName, u1Doir, doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
		return false;
	return emitValueBlockResult(state, goName);
}

private bool emitCollectingStepBlock(ref creek.emit_state.EmitState state, doir.core.strings.StringId blkName, ecrs.registry.EntityId stepNode, size_t depth) {
	immutable blkId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (blkId == ecrs.registry.invalidEntity) return creek.emit_state.failEmit(state, "out of memory emitting loop step block");
	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = blkId;
	state.blockTerminated = false;
	bool ok = true;
	if (stepNode != ecrs.registry.invalidEntity && !creek.emit_expr.emitExpression(state, stepNode, depth + 1).valid)
		ok = false;
	if (ok) ok = emitNothingBlockResult(state);
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	return ok;
}

// bounded: `creek.emit_state.maxEmitDepth`, straight-line body block for a value-collecting loop without `continue expr;`
private bool emitCollectingStraightBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bodyNode, ref const creek.emit_types.ControlBodyAnalysis info, const(char)[] labelName, creek.types.TypeId elemType, creek.emit_state.LoopKind loopKind, size_t depth) @trusted {
	creek.emit_state.LoopTargets target;
	target.breakLabel = doir.core.strings.refused;
	target.continueLabel = doir.core.strings.refused;
	target.resultType = elemType;
	target.kind = loopKind;
	target.hasValueResult = true;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, bodyNode)) {
		if (child == info.tailNode) continue;
		if (shouldSkipDeadItem(state, child)) continue;
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
			if (!emitBlockItem(state, child, depth + 1)) return false;
		}
	}
	if (!state.blockTerminated) {
		immutable tailVal = emitTailNodeValue(state, info.tailNode, elemType, depth + 1);
		if (!tailVal.valid) return false;
		if (!state.blockTerminated) {
			immutable conv = creek.emit_state.emitConvert(state, tailVal.doirName, tailVal.typeId, elemType);
			return emitValueBlockResult(state, conv);
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering the body block of a value-collecting loop (supporting both trailing yield and `continue [label:] expr;`)
private bool emitCollectingBodyBlock(ref creek.emit_state.EmitState state, doir.core.strings.StringId blkName, ecrs.registry.EntityId bodyNode, ref const creek.emit_types.ControlBodyAnalysis info, const(char)[] labelName, creek.types.TypeId elemType, bool isFixedArray, size_t depth) @trusted {
	immutable bodyBlkId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (bodyBlkId == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting collecting loop body");

	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	immutable savedDynId = state.activeDynamicLoopId;
	state.activeBlock.block = bodyBlkId;
	state.blockTerminated = false;
	if (!isFixedArray) state.activeDynamicLoopId = state.nextDynamicLoopId++;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.blockTerminated = savedTerm;
		state.activeDynamicLoopId = savedDynId;
	}

	immutable loopKind = isFixedArray ? creek.emit_state.LoopKind.collectFixedLoop : creek.emit_state.LoopKind.collectDynamicLoop;
	immutable unwrappedBody = creek.emit_types.unwrapControlStatement(state, bodyNode);
	if (!info.hasValueContinue)
		return emitCollectingStraightBody(state, unwrappedBody, info, labelName, elemType, loopKind, depth + 1);

	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, elemType), state.typesBlock, *state.strings);
	immutable cvalSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", elemDoir);
	if (cvalSlot == doir.core.strings.refused) return false;
	immutable yieldLabel = creek.emit_state.freshName(state, "_iter_yield_");

	creek.emit_state.LoopTargets target;
	target.breakLabel = doir.core.strings.refused;
	target.continueLabel = yieldLabel;
	target.resultSlot = cvalSlot;
	target.resultType = elemType;
	target.kind = loopKind;
	target.hasValueResult = true;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	if (!emitCollectingInnerContinueBody(state, unwrappedBody, info, cvalSlot, elemType, elemDoir, depth + 1))
		return false;
	emitPlaceLabel(state, yieldLabel);
	state.blockTerminated = false;
	immutable loaded = creek.emit_state.emitUnaryCall(state, elemDoir, "std.pointers.load", cvalSlot);
	return emitValueBlockResult(state, loaded);
}

// bounded: `creek.emit_state.maxEmitDepth`, inner `std.run_block` inside a `continue expr;` collecting loop body so `defer` unwinds before `_iter_yield_`
private bool emitCollectingInnerContinueBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bodyNode, ref const creek.emit_types.ControlBodyAnalysis info, doir.core.strings.StringId cvalSlot, creek.types.TypeId elemType, doir.core.strings.StringId elemDoir, size_t depth) @trusted {
	immutable innerName = creek.emit_state.freshName(state, "_icbody_");
	immutable innerBlkId = doir.core.builders.pushBlock(state.activeBlock, innerName, doir.core.strings.intern(*state.strings, "block")).block;
	if (innerBlkId == ecrs.registry.invalidEntity) return false;

	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = innerBlkId;
	state.blockTerminated = false;

	bool ok = creek.emit_state.pushScope(state);
	if (ok) {
		scope(exit) creek.emit_state.popScope(state);
		const rules = &state.grammar.rules;
		foreach (child; parse.cst.childrenOf(*state.store, bodyNode)) {
			if (child == info.tailNode) continue;
			if (shouldSkipDeadItem(state, child)) continue;
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
				if (!emitBlockItem(state, child, depth + 1)) { ok = false; break; }
			}
		}
		if (ok && !state.blockTerminated) {
			if (!info.hasTailValue || info.tailNode == ecrs.registry.invalidEntity) {
				ok = creek.emit_state.failEmit(state, "value-collecting loop body may exit an iteration without yielding a value or `continue expr;`");
			} else {
				immutable tailVal = emitTailNodeValue(state, info.tailNode, elemType, depth + 1);
				if (!tailVal.valid) {
					ok = false;
				} else if (!state.blockTerminated) {
					immutable conv = creek.emit_state.emitConvert(state, tailVal.doirName, tailVal.typeId, elemType);
					ok = creek.emit_state.emitBinaryCall(state, elemDoir, "std.pointers.store", cvalSlot, conv) != doir.core.strings.refused;
				}
			}
		}
		if (ok && !state.blockTerminated)
			ok = emitNothingBlockResult(state);
	}
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	if (!ok) return false;
	immutable doir.core.strings.StringId[1] runArgs = [innerName];
	return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.run_block"), runArgs[]) != ecrs.registry.invalidEntity;
}

private bool validateFixedLoopTripCount(ref creek.emit_state.EmitState state, ref const LoopParts parts, size_t expectedLen, size_t depth) @trusted {
	if (parts.kind != LoopForm.forLoop) {
		if (expectedLen == 0) return true;
		return creek.emit_state.failEmit(state, "fixed-size array destination requires a `for` loop with matching trip count; use a pointer destination for dynamic `while`/`do` loops");
	}
	if (parts.initNode == ecrs.registry.invalidEntity || parts.condNode == ecrs.registry.invalidEntity || parts.stepNode == ecrs.registry.invalidEntity)
		return true;
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, parts.initNode, rules.declaration);
	if (declNode == ecrs.registry.invalidEntity) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
	scope(exit) fp.dynarray.free(initDecls);
	collectInitDeclarators(state, declNode, initDecls);
	if (fp.dynarray.size(initDecls) != 1) return true;
	immutable declarator = creek.emit_types.findDirectChild(state, initDecls[0], rules.declarator);
	immutable initExpr = creek.emit_types.findDirectChild(state, initDecls[0], rules.initializer);
	if (declarator == ecrs.registry.invalidEntity || initExpr == ecrs.registry.invalidEntity) return true;
	const varName = extractDeclaratorNameCst(state, declarator);
	auto startVal = creek.emit_types.evaluateConstantExpr(state, initExpr, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(startVal);
	if (varName.length == 0 || startVal.kind != creek.emit_types.ConstantKind.integer) return true;

	long stepDelta = 0;
	const stepText = creek.emit_types.cstTrimmedText(state, parts.stepNode);
	if (fp.string.startsWith(stepText, varName) && (fp.string.endsWith(stepText, "++") || fp.string.endsWith(stepText, "--"))) {
		stepDelta = fp.string.endsWith(stepText, "++") ? 1 : -1;
	} else if ((fp.string.startsWith(stepText, "++") || fp.string.startsWith(stepText, "--")) && fp.string.endsWith(stepText, varName)) {
		stepDelta = fp.string.startsWith(stepText, "++") ? 1 : -1;
	} else {
		return true;
	}
	immutable cmpNode = unwrapSingleChildExpr(state, parts.condNode);
	immutable cmpRule = parse.cst.syntaxNodeOf(*state.store, cmpNode).ruleId;
	const cmpChildren = parse.cst.childrenOf(*state.store, cmpNode);
	if (cmpChildren.length != 2 || creek.emit_types.cstTrimmedText(state, cmpChildren[0]) != varName) return true;
	auto limitVal = creek.emit_types.evaluateConstantExpr(state, cmpChildren[1], depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(limitVal);
	if (limitVal.kind != creek.emit_types.ConstantKind.integer) return true;

	long trips = -1;
	if (stepDelta == 1 && cmpRule == rules.opLt) trips = limitVal.signedValue > startVal.signedValue ? (limitVal.signedValue - startVal.signedValue) : 0;
	else if (stepDelta == 1 && cmpRule == rules.opLe) trips = limitVal.signedValue >= startVal.signedValue ? (limitVal.signedValue - startVal.signedValue + 1) : 0;
	else if (stepDelta == -1 && cmpRule == rules.opGt) trips = startVal.signedValue > limitVal.signedValue ? (startVal.signedValue - limitVal.signedValue) : 0;
	else if (stepDelta == -1 && cmpRule == rules.opGe) trips = startVal.signedValue >= limitVal.signedValue ? (startVal.signedValue - limitVal.signedValue + 1) : 0;
	if (trips >= 0 && cast(size_t) trips != expectedLen)
		return creek.emit_state.failEmit(state, "fixed-array `for` loop trip count does not match declared array length (CK-LoopCollect)");
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, unwrapping single-child expression wrappers to inspect a binary comparison
private ecrs.registry.EntityId unwrapSingleChildExpr(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return node;
	const kids = parse.cst.childrenOf(*state.store, node);
	if (kids.length == 1) return unwrapSingleChildExpr(state, kids[0], depth + 1);
	return node;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a single-value `break expr;` loop (`CK-LoopBreak`)
private creek.emit_state.EmittedValue emitBreakValueLoop(ref creek.emit_state.EmitState state, ref const LoopParts parts, ref const creek.emit_types.ControlBodyAnalysis info, const(char)[] labelName, creek.types.TypeId expectedType, size_t depth) @trusted {
	if (info.hasBareBreak) {
		cast(void) creek.emit_state.failEmit(state, "cannot mix bare `break;` and value-bearing `break expr;` for the same loop");
		return creek.emit_state.EmittedValue.init;
	}
	if (parts.elseNode == ecrs.registry.invalidEntity && !isUnconditionalLoop(state, parts, depth + 1)) {
		cast(void) creek.emit_state.failEmit(state, "value-bearing `break` loop requires an `else` clause unless unconditionally non-terminating (CK-LoopBreak)");
		return creek.emit_state.EmittedValue.init;
	}
	creek.types.TypeId resType = info.breakType;
	if (parts.elseNode != ecrs.registry.invalidEntity) {
		immutable elseType = inferIfBranchForEmit(state, parts.elseNode, depth + 1);
		if (elseType != creek.types.invalidType) {
			resType = creek.emit_types.unifyBranchTypes(*state.types, resType, elseType);
			if (resType == creek.types.invalidType) {
				cast(void) creek.emit_state.failEmit(state, "incompatible `break` and `else` types in loop expression (CK-LoopBreak)");
				return creek.emit_state.EmittedValue.init;
			}
		}
	}
	if (resType == creek.types.invalidType) resType = expectedType;
	if (resType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "cannot deduce result type of `break` loop expression");
		return creek.emit_state.EmittedValue.init;
	}

	immutable resDoir = creek.types.ensureDoirType(*state.types, resType, state.typesBlock, *state.strings);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, resType), state.typesBlock, *state.strings);
	immutable resSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", resDoir);
	if (resSlot == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;

	bool ok = false;
	if (parts.kind == LoopForm.forLoop) ok = emitForLoopCore(state, parts, labelName, resSlot, resType, true, depth + 1);
	else if (parts.kind == LoopForm.whileLoop) ok = emitWhileLoopCore(state, parts, labelName, resSlot, resType, true, depth + 1);
	else ok = emitDoWhileLoopCore(state, parts, labelName, resSlot, resType, true, depth + 1);
	if (!ok) return creek.emit_state.EmittedValue.init;

	immutable loaded = creek.emit_state.emitUnaryCall(state, resDoir, "std.pointers.load", resSlot);
	return creek.emit_state.EmittedValue(loaded, resType, false, false, loaded != doir.core.strings.refused);
}

private bool isUnconditionalLoop(ref creek.emit_state.EmitState state, ref const LoopParts parts, size_t depth) {
	if (parts.kind == LoopForm.forLoop && parts.condNode == ecrs.registry.invalidEntity) return true;
	if (parts.condNode == ecrs.registry.invalidEntity) return false;
	auto folded = creek.emit_types.evaluateConstantExpr(state, parts.condNode, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	return folded.kind == creek.emit_types.ConstantKind.integer && folded.signedValue != 0;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting a loop's `else` clause (storing result when `yieldsValue`)
private bool emitLoopElseClause(ref creek.emit_state.EmitState state, ecrs.registry.EntityId elseNode, doir.core.strings.StringId resultSlot, creek.types.TypeId resultType, bool yieldsValue, size_t depth) @trusted {
	if (!yieldsValue) return emitSingleStatementBranch(state, elseNode, depth + 1);
	immutable unwrapped = creek.emit_types.unwrapControlStatement(state, elseNode);
	if (parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId == state.grammar.rules.jumpStatement)
		return emitStatement(state, unwrapped, depth + 1);
	immutable elseVal = emitBranchNodeValue(state, unwrapped, resultType, depth + 1);
	if (!elseVal.valid) return false;
	if (state.blockTerminated || elseVal.isVoid) return true;
	immutable conv = creek.emit_state.emitConvert(state, elseVal.doirName, elseVal.typeId, resultType);
	immutable resDoir = creek.types.ensureDoirType(*state.types, resultType, state.typesBlock, *state.strings);
	return creek.emit_state.emitBinaryCall(state, resDoir, "std.pointers.store", resultSlot, conv) != doir.core.strings.refused;
}

private size_t resolveJumpTarget(ref const creek.emit_state.EmitState state, const(char)[] jumpLabel, bool hasExpr, bool isBreak) {
	const stack = fp.dynarray.slice(state.loopStack);
	if (jumpLabel.length > 0) {
		for (size_t index = stack.length; index > 0; --index) {
			if (fp.string.slice(stack[index - 1].labelName) == jumpLabel)
				return index - 1;
		}
		return fp.pointer.notFound;
	}
	for (size_t index = stack.length; index > 0; --index) {
		immutable kind = stack[index - 1].kind;
		if (isBreak) {
			if (!hasExpr && kind == creek.emit_state.LoopKind.valueBlock) continue;
			return index - 1;
		}
		if (kind != creek.emit_state.LoopKind.switchStmt && kind != creek.emit_state.LoopKind.valueBlock)
			return index - 1;
	}
	return fp.pointer.notFound;
}

private bool crossesDynamicCollectingLoop(ref const creek.emit_state.EmitState state, size_t targetIdx) {
	const stack = fp.dynarray.slice(state.loopStack);
	for (size_t index = stack.length; index > targetIdx + 1; --index) {
		if (stack[index - 1].kind == creek.emit_state.LoopKind.collectDynamicLoop)
			return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating and storing a `break expr;` or `continue expr;` value
private bool storeYieldIntoSlot(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, doir.core.strings.StringId slotId, creek.types.TypeId targetType, size_t depth) {
	immutable yieldedVal = creek.emit_expr.emitRvalue(state, exprNode, depth + 1);
	if (!yieldedVal.valid) return false;
	immutable conv = creek.emit_state.emitConvert(state, yieldedVal.doirName, yieldedVal.typeId, targetType);
	immutable doirType = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	return creek.emit_state.emitBinaryCall(state, doirType, "std.pointers.store", slotId, conv) != doir.core.strings.refused;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Statements, loops, SYN-Typedef local declarations, and program entry lower cleanly into DOIR IR.
	static import creek.driver;
	static import ecrs.context;

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23), "grammar loads");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "types initialize");
	auto root = doir.core.builders.createRoot(store);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "emit state initializes");

	static immutable string program =
		"typedef int my_int;\n" ~
		"int sum_to(int n) {\n" ~
		"	my_int acc = 0;\n" ~
		"	my_int *ptr;\n" ~
		"	ptr = &acc;\n" ~
		"	for (int i = 1; i <= n; i++) {\n" ~
		"		*ptr += i;\n" ~
		"	}\n" ~
		"	return acc;\n" ~
		"}\n" ~
		"int main(void) { return sum_to(5); }\n";
	auto parsed = creek.syntax.grammar.parseInto(grammar, store, program);
	assert(parsed.ok, "program parses");
	assert(emitTranslationUnit(state, parsed.root), "program lowers to DOIR");
	assert(emitProgramEntry(state), "program entry emits");
}
