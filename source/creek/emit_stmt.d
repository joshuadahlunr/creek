/// Statement, block, declaration, function, and translation-unit lowering over `libparse` CSTs (`SYN-Typedef`, `CK-Store`).
module creek.emit_stmt;

static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_init;
static import creek.emit_interop;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_operator;
static import creek.emit_overload;
static import creek.emit_slice;
static import creek.emit_state;
static import creek.emit_switch;
static import creek.emit_types;
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.types;
static import doir.core.strings;
static import ecrs.context;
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

private bool isPrivateCreekTopLevelDef(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId specNode, bool insideExportNs, const(char)[] nsPrefix, const(char)[] name) @trusted {
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek) return false;
	if (insideExportNs || nsPrefix.length > 0 || fp.string.contains(name, "::") || name == "main") return false;
	return !specHasStorageWord(state, specNode, "export") && !specHasStorageWord(state, specNode, "_Export");
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting cross-TU defined symbols across top-level and nested namespaces
private bool collectDefinedSymbolsInContainer(ref creek.emit_state.EmitState state, ecrs.registry.EntityId containerNode, const(char)[] nsPrefix, size_t depth = 0, bool insideExportNs = false) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	immutable isCreek = state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek;
	foreach (extNode; parse.cst.childrenOf(*state.store, containerNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, extNode).ruleId != rules.externalDeclaration) continue;
		foreach (child; parse.cst.childrenOf(*state.store, extNode)) {
			immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (rule == rules.namespaceDeclaration) {
				if (!collectDefinedSymbolsFromNamespace(state, child, nsPrefix, depth + 1, insideExportNs)) return false;
			} else if (rule == rules.functionDefinition) {
				immutable specNode = creek.emit_types.findDirectChild(state, child, rules.declarationSpecifiers);
				immutable declNode = creek.emit_types.findDirectChild(state, child, rules.declarator);
				if (specNode != ecrs.registry.invalidEntity && declNode != ecrs.registry.invalidEntity && !specHasStorageWord(state, specNode, "static")) {
					if (!isCreek && specHasStorageWord(state, specNode, "inline") && !specHasStorageWord(state, specNode, "extern"))
						continue;
					fp.string.String declNameOwned;
					scope(exit) fp.string.free(declNameOwned);
					const name = extractDeclaratorNameOwned(state, declNode, declNameOwned);
					if (isPrivateCreekTopLevelDef(state, specNode, insideExportNs, nsPrefix, name))
						continue;
					if (name.length > 0 && !registerCrossUnitQualified(state, nsPrefix, name)) return false;
				}
			} else if (rule == rules.declaration) {
				immutable specNode = creek.emit_types.findDirectChild(state, child, rules.declarationSpecifiers);
				if (specNode == ecrs.registry.invalidEntity) continue;
				if (specHasStorageWord(state, specNode, "static") || specHasStorageWord(state, specNode, "extern") || specHasStorageWord(state, specNode, "typedef"))
					continue;
				if (isPrivateCreekTopLevelDef(state, specNode, insideExportNs, nsPrefix, ""))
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
private bool collectDefinedSymbolsFromNamespace(ref creek.emit_state.EmitState state, ecrs.registry.EntityId nsNode, const(char)[] parentPrefix, size_t depth, bool insideExportNs) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, nsNode);
	if (!fp.string.contains(raw, "{")) return true;
	immutable isExportNs = insideExportNs || fp.string.startsWith(raw, "export") || fp.string.startsWith(raw, "_Export");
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
	return collectDefinedSymbolsInContainer(state, nsNode, fp.string.slice(joined), depth, isExportNs);
}

private bool registerCrossUnitQualified(ref creek.emit_state.EmitState state, const(char)[] nsPrefix, const(char)[] leaf) {
	if (fp.string.contains(leaf, "::")) {
		const trimmedLeaf = fp.string.startsWith(leaf, "::") ? leaf[2 .. $] : leaf;
		if (nsPrefix.length == 0 || fp.string.startsWith(leaf, "::"))
			return creek.emit_state.registerCrossUnitDef(state, trimmedLeaf);
		fp.string.String fullNs;
		scope(exit) fp.string.free(fullNs);
		foreach (byteChar; nsPrefix) {
			if (byteChar == '.') {
				if (!fp.string.concatenate(fullNs, "::")) return false;
			} else {
				char[1] one = [byteChar];
				if (!fp.string.concatenate(fullNs, one[])) return false;
			}
		}
		if (!fp.string.concatenate(fullNs, "::") || !fp.string.concatenate(fullNs, trimmedLeaf))
			return false;
		return creek.emit_state.registerCrossUnitDef(state, fp.string.slice(fullNs));
	}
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
	immutable u8Doir = doir.core.strings.intern(*state.strings, "std.u8");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable mainCallee = doir.core.strings.intern(*state.strings, "main");
	immutable rcName = doir.core.strings.intern(*state.strings, "_creek_main_rc");

	if (state.mainParamCount >= 2) {
		immutable doir.core.strings.StringId[0] emptyArgs;
		immutable argcVal = creek.emit_state.freshName(state, "_c_argc_");
		if (doir.core.builders.pushCall(state.rootBlock, argcVal, intDoir, doir.core.strings.intern(*state.strings, "creek.ops.get_argc"), emptyArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting argc query");
		immutable charPtrPtr = creek.types.makePointer(*state.types, creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_)));
		immutable argvType = creek.types.ensureDoirType(*state.types, charPtrPtr, state.typesBlock, *state.strings);
		immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
		immutable argvRaw = creek.emit_state.emitUnaryCall(state, bpDoir, "creek.ops.build_argv", argcVal);
		immutable argvVal = creek.emit_state.emitUnaryCall(state, argvType, "std.reinterpret_bits", argvRaw);
		if (state.mainParamCount >= 3) {
			immutable envpRaw = creek.emit_state.freshName(state, "_c_envp_r_");
			if (doir.core.builders.pushCall(state.rootBlock, envpRaw, bpDoir, doir.core.strings.intern(*state.strings, "creek.ops.build_envp"), emptyArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory emitting envp builder");
			immutable envpVal = creek.emit_state.emitUnaryCall(state, argvType, "std.reinterpret_bits", envpRaw);
			immutable doir.core.strings.StringId[3] mainArgs = [argcVal, argvVal, envpVal];
			if (doir.core.builders.pushCall(state.rootBlock, rcName, intDoir, mainCallee, mainArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory emitting main(argc, argv, envp) call");
		} else {
			immutable doir.core.strings.StringId[2] mainArgs = [argcVal, argvVal];
			if (doir.core.builders.pushCall(state.rootBlock, rcName, intDoir, mainCallee, mainArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory emitting main(argc, argv) call");
		}
	} else {
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.rootBlock, rcName, intDoir, mainCallee, emptyArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting main() call");
	}
	if (state.freestanding) {
		immutable deduced = doir.core.strings.intern(*state.strings, "_");
		immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
		immutable doir.core.strings.StringId[1] retArgs = [rcName];
		if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, deduced, retCallee, retArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting freestanding std.return");
		return true;
	}
	immutable statusName = creek.emit_state.emitUnaryCall(state, u8Doir, "std.numbers.truncate", rcName);
	immutable exitCallee = doir.core.strings.intern(*state.strings, "std.os.process.exit");
	immutable doir.core.strings.StringId[1] exitArgs = [statusName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, voidDoir, exitCallee, exitArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting std.os.process.exit");
	return true;
}

/// Lowers a GNU statement expression `({ stmt...; expr; })` in both strict C23 and Creek dialects.
package creek.emit_state.EmittedValue emitGnuStatementExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId stmtExprNode, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || stmtExprNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	const rules = &state.grammar.rules;
	immutable blockNode = creek.emit_types.findDirectChild(state, stmtExprNode, rules.blockExpression);
	if (blockNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) items;
	scope(exit) fp.dynarray.free(items);
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem)
			if (!fp.dynarray.pushBack(items, child)) return creek.emit_state.EmittedValue.init;
	}
	if (!creek.emit_state.pushScope(state)) return creek.emit_state.EmittedValue.init;
	immutable stmtScopeDepth = fp.dynarray.size(state.scopes);
	scope(exit) {
		creek.emit_cxx.popRaiiLocalsAtDepth(state, stmtScopeDepth);
		creek.emit_state.popScope(state);
	}
	const itemSlice = fp.dynarray.slice(items);
	immutable itemCount = itemSlice.length;
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	if (itemCount == 0)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
	foreach (item; itemSlice[0 .. itemCount - 1]) {
		if (shouldSkipDeadItem(state, item)) continue;
		if (!emitBlockItem(state, item, depth + 1)) return creek.emit_state.EmittedValue.init;
	}
	immutable lastItem = itemSlice[itemCount - 1];
	ecrs.registry.EntityId tailExpr = findGnuStmtTailExpr(state, lastItem);
	if (tailExpr != ecrs.registry.invalidEntity && !state.blockTerminated) {
		immutable tailVal = creek.emit_expr.emitRvalue(state, tailExpr, depth + 1);
		if (!tailVal.valid) return creek.emit_state.EmittedValue.init;
		creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, stmtScopeDepth, creek.emit_cxx.RaiiExitKind.normal);
		return tailVal;
	}
	if (!shouldSkipDeadItem(state, lastItem) && !emitBlockItem(state, lastItem, depth + 1))
		return creek.emit_state.EmittedValue.init;
	if (!state.blockTerminated)
		creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, stmtScopeDepth, creek.emit_cxx.RaiiExitKind.normal);
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
}

private ecrs.registry.EntityId findGnuStmtTailExpr(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId blockItemNode) @trusted {
	const rules = &state.grammar.rules;
	immutable exprStmt = creek.emit_types.findDirectChild(state, blockItemNode, rules.expressionStatement);
	if (exprStmt != ecrs.registry.invalidEntity)
		return creek.emit_types.findDirectChild(state, exprStmt, rules.expression);
	immutable unlabeled = creek.emit_types.findDirectChild(state, blockItemNode, rules.unlabeledStatement);
	if (unlabeled != ecrs.registry.invalidEntity) {
		immutable innerExprStmt = creek.emit_types.findDirectChild(state, unlabeled, rules.expressionStatement);
		if (innerExprStmt != ecrs.registry.invalidEntity)
			return creek.emit_types.findDirectChild(state, innerExprStmt, rules.expression);
	}
	return ecrs.registry.invalidEntity;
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

	if (labelName.length == 0 && expectedType != creek.types.invalidType) {
		creek.emit_state.EmittedValue bracedVal;
		if (tryEmitEmptyBlockAsTargetBraced(state, blockNode, expectedType, depth + 1, bracedVal))
			return bracedVal;
		if (state.failed) return creek.emit_state.EmittedValue.init;
	}

	immutable info = creek.emit_types.analyzeControlBody(state, blockNode, labelName, creek.emit_types.ControlAnalysisMode.blockBody, depth + 1);
	immutable hasEarlyBreak = labelName.length > 0 && (info.hasValueBreak || info.hasBareBreak);
	if (hasEarlyBreak)
		return emitBreakableBlockExpr(state, blockNode, labelName, info, expectedType, depth + 1);
	return emitSimpleBlockExpr(state, blockNode, depth + 1);
}

private bool tryEmitEmptyBlockAsTargetBraced(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, creek.types.TypeId expectedType, size_t depth, ref creek.emit_state.EmittedValue outVal) @trusted {
	immutable kind = creek.types.typeOf(*state.types, expectedType).kind;
	if (kind != creek.types.TypeKind.record && kind != creek.types.TypeKind.array && kind != creek.types.TypeKind.slice)
		return false;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) return false;
	}
	outVal = creek.emit_init.emitTargetBracedExprList(state, expectedType, null, depth);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering Creek `labeled_expression` (`blk: { ... break blk expr; }`)
/// Lowers a Creek `labeled_expression` (`label: block_expression`) in expression position.
///
/// Params:
///   state = Emitter state.
///   labeledNode = `labeled_expression` CST entity.
///   expectedType = Optional destination type hint.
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
/// assert(!emitLabeledExprValue(state, ecrs.registry.invalidEntity, creek.types.invalidType).valid);
/// ---
creek.emit_state.EmittedValue emitLabeledExprValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId labeledNode, creek.types.TypeId expectedType, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || labeledNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!requireCreekDialect(state, "labeled expressions"))
		return creek.emit_state.EmittedValue.init;

	const rules = &state.grammar.rules;
	const labelName = creek.emit_types.extractLabeledExprName(state, labeledNode);
	foreach (child; parse.cst.childrenOf(*state.store, labeledNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockExpression)
			return emitBlockExprValue(state, child, labelName, expectedType, depth + 1);
	}
	cast(void) creek.emit_state.failEmit(state, "malformed labeled expression");
	return creek.emit_state.EmittedValue.init;
}

/// Returns true when declaration or member CST `node` contains a direct function declarator (excluding function-pointer fields like `int (*fp)(int)`).
///
/// Params:
///   state = Emitter state.
///   node = `declaration` or `member_declaration` CST entity.
///
/// Returns: True when at least one declarator in `node` is a function prototype.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!declContainsFunctionDeclarator(state, ecrs.registry.invalidEntity));
/// ---
bool declContainsFunctionDeclarator(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity || state.store is null || state.grammar is null) return false;
	return scanHasFunctionDeclarator(state, node, 0);
}

// bounded: `creek.emit_state.maxEmitDepth`, searching init_declarator/member_declarator children for function declarators
private bool scanHasFunctionDeclarator(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.declarator) {
			if (declaratorLooksLikeFunctionCst(state, child)) return true;
		} else if (rule != rules.declarationSpecifiers && rule != rules.specifierQualifierList && rule != rules.initializer && rule != rules.blockExpression) {
			if (scanHasFunctionDeclarator(state, child, depth + 1)) return true;
		}
	}
	return false;
}

/// Phase-2a forward signature registration for a free function definition inside a Creek `struct`/`union` body (`CK-TypeNamespace`).
///
/// Params:
///   state = Emitter state with `state.currentNamespace` set to the owning type-namespace.
///   fnDefNode = `function_definition` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(predeclareTypeMemberFunction(state, ecrs.registry.invalidEntity));
/// ---
bool predeclareTypeMemberFunction(ref creek.emit_state.EmitState state, ecrs.registry.EntityId fnDefNode) @trusted {
	if (fnDefNode == ecrs.registry.invalidEntity) return true;
	const rules = &state.grammar.rules;
	immutable specNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarationSpecifiers);
	immutable declNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarator);
	if (specNode == ecrs.registry.invalidEntity || declNode == ecrs.registry.invalidEntity) return true;

	creek.emit_ns.DeclAttrInfo attrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(attrs);
	creek.emit_ns.extractDeclAttrs(state, fnDefNode, attrs);
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, fnDefNode, rawAttrs);
	appendDirectDeclAttrs(state, declNode, rawAttrs);
	creek.emit_cxx.CxxFunctionAttrs cxxAttrs;
	scope(exit) creek.emit_cxx.freeCxxFunctionAttrs(cxxAttrs);
	if (!creek.emit_cxx.extractCxxFunctionAttrs(state, fp.dynarray.slice(rawAttrs), cxxAttrs))
		return false;
	if (!creek.emit_state.pushScope(state)) return false;
	if (!creek.emit_comptime.prebindFunctionTypeParams(state, declNode)) {
		creek.emit_state.popScope(state);
		return false;
	}
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode);
	if (!spec.ok) {
		creek.emit_state.popScope(state);
		return true;
	}
	if (spec.isAuto && !spec.hasTypeSpec) {
		creek.emit_state.popScope(state);
		return true;
	}
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType, 0, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	creek.emit_state.popScope(state);
	if (!resolved.ok || creek.types.typeOf(*state.types, resolved.fullType).kind != creek.types.TypeKind.function_)
		return true;
	const nameSlice = fp.string.slice(resolved.name);
	if (nameSlice.length == 0 || fp.string.contains(nameSlice, "::")) return true;
	creek.types.TypeId fnType = resolved.fullType;
	if (spec.isComptime && creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, fnType).inner).kind == creek.types.TypeKind.type_)
		return true;
	if (creek.types.hasComptimeStringParam(*state.types, fnType) || creek.types.hasUnboundDeducedTypeParam(*state.types, fnType))
		return true;
	fnType = applyConstexprFnStage(state, fnType, spec.isComptime, attrs, fp.dynarray.slice(rawAttrs));
	immutable ownerRecord = resolveEffectiveMethodRecord(state, creek.types.invalidType);
	if (cxxAttrs.specialKind != creek.types.CxxSpecialKind.none
		&& !creek.emit_cxx.validateCxxSpecialMember(state, cxxAttrs.specialKind, ownerRecord, fnType, nameSlice))
		return false;
	return registerPredeclaredMemberSymbol(state, spec, nameSlice, fnType, attrs, cxxAttrs, fp.dynarray.slice(rawAttrs), fp.dynarray.slice(resolved.paramDefaults));
}

private bool registerPredeclaredMemberSymbol(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType, ref const creek.emit_ns.DeclAttrInfo attrs, ref const creek.emit_cxx.CxxFunctionAttrs cxxAttrs, const(creek.emit_attr.RawAttribute)[] rawAttrs = null, const(creek.types.ParamDefaultInfo)[] paramDefaults = null) {
	creek.emit_overload.OverloadSlotPlan ovPlan;
	scope(exit) creek.emit_overload.freeOverloadSlotPlan(ovPlan);
	immutable linkage = spec.isStatic ? creek.emit_overload.OverloadLinkage.internal_ : creek.emit_overload.OverloadLinkage.external_;
	if (!creek.emit_overload.prepareFunctionOverload(state, nameSlice, fnType, creek.emit_overload.OverloadRegisterKind.predeclare, linkage, attrs, ovPlan))
		return false;
	if (ovPlan.handled) {
		return mergeDefaultsIntoExistingFunction(state, nameSlice, fnType, paramDefaults);
	}
	uint defaultSetIndex = 0;
	if (!validateAndRegisterParamDefaults(state, fnType, paramDefaults, defaultSetIndex))
		return false;

	fp.string.String rootNameOwned;
	scope(exit) fp.string.free(rootNameOwned);
	if (fp.string.size(ovPlan.assignedRootName) > 0) {
		const copy = fp.string.clone(fp.string.slice(ovPlan.assignedRootName));
		if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning predeclared overload name");
		rootNameOwned = cast(fp.string.String) copy.get;
	} else if (!spec.isStatic && state.currentNamespace != 0) {
		immutable freshId = creek.emit_state.freshName(state, "_c_nsf_");
		const copy = fp.string.clone(doir.core.strings.text(*state.strings, freshId));
		if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory allocating predeclared member name");
		rootNameOwned = cast(fp.string.String) copy.get;
	} else {
		rootNameOwned = makeUnitDoirName(state, nameSlice, spec.isStatic);
	}
	const safeLeaf = creek.emit_operator.sanitizeDoirOperatorLeaf(nameSlice);
	auto doirName = (ovPlan.isOverloaded || spec.isStatic || state.currentNamespace == 0)
		? fp.string.clone(fp.string.slice(rootNameOwned)).get(fp.string.String.init)
		: creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, safeLeaf);
	scope(exit) fp.string.free(doirName);
	if (fp.string.size(doirName) == 0) return true;
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	const doirCopy = fp.string.clone(fp.string.slice(doirName));
	const rootCopy = fp.string.clone(fp.string.slice(rootNameOwned));
	if (nameCopy.isNull || doirCopy.isNull || rootCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		if (!rootCopy.isNull) { auto owned = cast(fp.string.String) rootCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory pre-declaring member function");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) doirCopy.get;
	entry.rootDoirName = cast(fp.string.String) rootCopy.get;
	entry.typeId = fnType;
	entry.kind = creek.emit_state.SymbolKind.functionDecl;
	entry.isStatic = spec.isStatic;
	entry.isStaticMethod = attrs.isStaticMethod;
	entry.ownerNamespace = state.currentNamespace;
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	entry.isLvalueReturn = attrs.isLvalueReturn;
	entry.isConversionOp = nameSlice == "operator@conv";
	entry.cxxSpecialKind = cxxAttrs.specialKind;
	entry.isCxxVirtual = cxxAttrs.isVirtual;
	entry.cxxVirtualSlot = cxxAttrs.virtualSlot;
	entry.isCxxNoexcept = cxxAttrs.isNoexcept;
	entry.isNoreturn = spec.isNoreturn || creek.emit_attr.hasNoreturnAttr(rawAttrs);
	entry.isNodiscard = creek.emit_attr.hasNodiscardAttr(rawAttrs);
	entry.isDeprecated = creek.emit_attr.hasDeprecatedAttr(rawAttrs);
	entry.defaultSetIndex = defaultSetIndex;
	entry.methodRefKind = extractFirstParamRefKind(*state.types, fnType);
	entry.doirMaterialized = true;
	if (ovPlan.isOverloaded)
		return creek.emit_overload.finalizeOverloadMember(state, ovPlan, entry) !is null;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

/// Pre-declares a Creek conversion operator (`operator TargetType(...)`) inside a `struct`/`union` type-namespace (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   convNode = `conversion_function_decl` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(predeclareConversionFunction(state, ecrs.registry.invalidEntity));
/// ---
bool predeclareConversionFunction(ref creek.emit_state.EmitState state, ecrs.registry.EntityId convNode) @trusted {
	if (convNode == ecrs.registry.invalidEntity) return true;
	ParsedConversionDecl parsed;
	scope(exit) freeParsedConversionDecl(parsed);
	if (!parseConversionFunctionDecl(state, convNode, parsed)) return false;
	if (parsed.hasScopePrefix || parsed.bodyNode == ecrs.registry.invalidEntity) return true;
	creek.emit_cxx.CxxFunctionAttrs emptyCxx;
	return registerPredeclaredMemberSymbol(state, parsed.spec, "operator@conv", parsed.resolved.fullType, parsed.attrs, emptyCxx);
}

/// Lowers a Creek conversion operator declaration or definition (`operator TargetType(params) { ... }` / `=> expr;` / `;`) (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   convNode = `conversion_function_decl` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitConversionFunctionDecl(state, ecrs.registry.invalidEntity));
/// ---
bool emitConversionFunctionDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId convNode) @trusted {
	if (convNode == ecrs.registry.invalidEntity) return true;
	ParsedConversionDecl parsed;
	scope(exit) freeParsedConversionDecl(parsed);
	if (!parseConversionFunctionDecl(state, convNode, parsed)) return false;

	immutable savedNs = state.currentNamespace;
	immutable savedInType = state.inTypeBody;
	if (parsed.hasScopePrefix) {
		state.currentNamespace = parsed.targetNs;
		state.inTypeBody = parsed.targetNs != 0 && state.namespaces[parsed.targetNs].ownerTypeId != creek.types.invalidType;
	}
	scope(exit) {
		state.currentNamespace = savedNs;
		state.inTypeBody = savedInType;
	}
	if (parsed.bodyNode == ecrs.registry.invalidEntity)
		return registerFunctionPrototype(state, parsed.spec, "operator@conv", parsed.resolved.fullType, convNode, parsed.attrs);
	return emitResolvedFunctionDef(state, parsed.spec, parsed.resolved, "operator@conv", convNode, parsed.fnSuffixNode, parsed.bodyNode, parsed.attrs, fp.dynarray.slice(parsed.rawAttrs));
}

private struct ParsedConversionDecl {
	creek.emit_types.DeclSpecResult spec;
	creek.emit_types.DeclaratorResult resolved;
	creek.emit_ns.DeclAttrInfo attrs;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	size_t targetNs = 0;
	bool hasScopePrefix = false;
	ecrs.registry.EntityId fnSuffixNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
}

private void freeParsedConversionDecl(ref ParsedConversionDecl parsed) {
	creek.emit_types.freeDeclarator(parsed.resolved);
	creek.emit_ns.freeDeclAttrInfo(parsed.attrs);
	creek.emit_attr.freeRawAttributes(parsed.rawAttrs);
}

private bool parseConversionFunctionDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId convNode, ref ParsedConversionDecl outDecl) @trusted {
	const rules = &state.grammar.rules;
	immutable convIdNode = creek.emit_types.findDirectChild(state, convNode, rules.conversionFunctionId);
	immutable fnSuffixNode = creek.emit_types.findDirectChild(state, convNode, rules.functionDeclaratorSuffix);
	if (convIdNode == ecrs.registry.invalidEntity || fnSuffixNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed conversion operator declaration");
	immutable convTypeNode = creek.emit_types.findDirectChild(state, convIdNode, rules.conversionTypeName);
	if (convTypeNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "missing target type in conversion operator");

	outDecl.fnSuffixNode = fnSuffixNode;
	outDecl.bodyNode = creek.emit_types.findDirectChild(state, convNode, rules.blockExpression);

	creek.emit_ns.extractDeclAttrs(state, convNode, outDecl.attrs);
	creek.emit_attr.collectAttributes(state, convNode, outDecl.rawAttrs);

	foreach (child; parse.cst.childrenOf(*state.store, convNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.nonTypeDeclSpecifier) continue;
		const txt = creek.emit_types.cstTrimmedText(state, child);
		if (txt == "static") outDecl.spec.isStatic = true;
		else if (txt == "constexpr") { outDecl.spec.isConstexpr = true; outDecl.spec.isComptime = true; }
		else if (txt == "inline" || txt == "__inline" || txt == "__inline__") outDecl.spec.isInline = true;
		else if (txt == "extern") outDecl.spec.isExtern = true;
	}

	immutable savedNs = state.currentNamespace;
	immutable savedInType = state.inTypeBody;
	immutable prefixNode = creek.emit_types.findDirectChild(state, convIdNode, rules.operatorScopePrefix);
	if (prefixNode != ecrs.registry.invalidEntity) {
		fp.string.String probeName;
		scope(exit) fp.string.free(probeName);
		if (!fp.string.append(probeName, creek.emit_types.cstTrimmedText(state, prefixNode), "operator@conv"))
			return creek.emit_state.failEmit(state, "out of memory parsing conversion operator scope");
		const(char)[] unusedLeaf;
		if (!creek.emit_ns.resolveQualifiedPrefix(state, fp.string.slice(probeName), outDecl.targetNs, unusedLeaf))
			return creek.emit_state.failEmit(state, "unknown namespace or type in conversion operator");
		outDecl.hasScopePrefix = true;
		state.currentNamespace = outDecl.targetNs;
		state.inTypeBody = outDecl.targetNs != 0 && state.namespaces[outDecl.targetNs].ownerTypeId != creek.types.invalidType;
	}
	scope(exit) {
		state.currentNamespace = savedNs;
		state.inTypeBody = savedInType;
	}

	if (!creek.emit_state.pushScope(state)) return false;
	outDecl.resolved = creek.emit_types.resolveConversionDeclarator(state, convTypeNode, fnSuffixNode);
	creek.emit_state.popScope(state);
	if (!outDecl.resolved.ok)
		return creek.emit_state.failEmit(state, "invalid conversion operator signature");
	return true;
}

/// Lowers a free `function_definition` inside a Creek `struct`/`union` body (`CK-TypeNamespace`).
///
/// Params:
///   state = Emitter state with `state.currentNamespace` set to the owning type-namespace.
///   fnDefNode = `function_definition` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitTypeMemberFunctionDef(state, ecrs.registry.invalidEntity));
/// ---
bool emitTypeMemberFunctionDef(ref creek.emit_state.EmitState state, ecrs.registry.EntityId fnDefNode) @trusted {
	if (fnDefNode == ecrs.registry.invalidEntity) return true;
	return emitFunctionDefinition(state, fnDefNode);
}

/// Lowers a storage/type `declaration` (`static`, `extern`, `comptime`, `constexpr`, `typedef`, or prototype) inside a Creek `struct`/`union` body (`CK-TypeNamespace`).
///
/// Params:
///   state = Emitter state with `state.currentNamespace` set to the owning type-namespace.
///   declNode = `declaration` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitTypeMemberDeclaration(state, ecrs.registry.invalidEntity));
/// ---
bool emitTypeMemberDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode) @trusted {
	if (declNode == ecrs.registry.invalidEntity) return true;
	return emitFileDeclaration(state, declNode);
}

/// Lowers a plain `specifier_qualifier_list member_declarator_list ';'` function prototype inside a Creek `struct`/`union` body (`CK-TypeNamespace`).
///
/// Params:
///   state = Emitter state with `state.currentNamespace` set to the owning type-namespace.
///   memberNode = `member_declaration` CST entity containing function prototype declarators.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitTypeMemberPrototype(state, ecrs.registry.invalidEntity));
/// ---
bool emitTypeMemberPrototype(ref creek.emit_state.EmitState state, ecrs.registry.EntityId memberNode) @trusted {
	if (memberNode == ecrs.registry.invalidEntity) return true;
	const rules = &state.grammar.rules;
	immutable specNode = creek.emit_types.findDirectChild(state, memberNode, rules.specifierQualifierList);
	if (specNode == ecrs.registry.invalidEntity) return true;
	creek.emit_ns.DeclAttrInfo attrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(attrs);
	creek.emit_ns.extractDeclAttrs(state, memberNode, attrs);
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, memberNode, rawAttrs);

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) declNodes;
	scope(exit) fp.dynarray.free(declNodes);
	collectDirectRuleNodes(state, memberNode, rules.declarator, declNodes, 0);
	foreach (declNode; fp.dynarray.slice(declNodes)) {
		if (!creek.emit_state.pushScope(state)) return false;
		if (!creek.emit_comptime.prebindFunctionTypeParams(state, declNode)) {
			creek.emit_state.popScope(state);
			return false;
		}
		immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode);
		if (!spec.ok) {
			creek.emit_state.popScope(state);
			return creek.emit_state.failEmit(state, "invalid member function prototype specifiers");
		}
		auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType, 0, creek.emit_types.specQualifiers(spec));
		scope(exit) creek.emit_types.freeDeclarator(resolved);
		creek.emit_state.popScope(state);
		if (!resolved.ok || creek.types.typeOf(*state.types, resolved.fullType).kind != creek.types.TypeKind.function_)
			return creek.emit_state.failEmit(state, "invalid member function prototype declarator");
		const nameSlice = fp.string.slice(resolved.name);
		if (nameSlice.length > 0 && !registerFunctionPrototype(state, spec, nameSlice, resolved.fullType, memberNode, attrs, fp.dynarray.slice(rawAttrs)))
			return false;
	}
	return true;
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

// bounded: `creek.emit_state.maxEmitDepth`, lowering a deferred `constexpr if` statement inside a parameterized function directly to DOIR `std.if`
/// Lowers a `constexpr if` statement inside a parameterized function body onto DOIR `std.if` with a pure-comptime `u1` condition (`C-Splice`).
///
/// Params:
///   state = Emitter state.
///   ifNode = `selection_statement` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitComptimeDoirIfStmt(state, ecrs.registry.invalidEntity));
/// ---
bool emitComptimeDoirIfStmt(ref creek.emit_state.EmitState state, ecrs.registry.EntityId ifNode, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || ifNode == ecrs.registry.invalidEntity)
		return false;
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, ifNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	if (condNode == ecrs.registry.invalidEntity || thenNode == ecrs.registry.invalidEntity)
		return false;
	immutable savedPure = state.emitPureComptime;
	state.emitPureComptime = true;
	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth + 1);
	if (!condVal.valid) {
		state.emitPureComptime = savedPure;
		return false;
	}
	immutable condFlag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	state.emitPureComptime = savedPure;
	if (condFlag == doir.core.strings.refused) return false;
	return emitVoidDoirIf(state, condFlag, thenNode, elseNode, depth + 1);
}


// --- top-level declarations --------------------------------------------------

private size_t activeBlockChildCount(ref const creek.emit_state.EmitState state) @trusted {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, state.activeBlock.block);
	return block is null ? 0 : fp.dynarray.size(block.related);
}

private void attachDebugLocalName(ref creek.emit_state.EmitState state, ecrs.registry.EntityId slotEntity, const(char)[] cName) @trusted {
	if (slotEntity == ecrs.registry.invalidEntity || cName.length == 0) return;
	immutable nameId = doir.core.strings.intern(*state.strings, cName);
	if (nameId != doir.core.strings.refused)
		cast(void) ecrs.context.setComponent!(doir.core.components.types.SymbolName)(*state.store, slotEntity, doir.core.components.types.SymbolName(nameId));
}

private bool emitExternalDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId extNode) @trusted {
	immutable savedCst = state.currentCstNode;
	state.currentCstNode = extNode;
	scope(exit) state.currentCstNode = savedCst;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, extNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.pragmaPackDirective)
			return creek.emit_types.applyPragmaPackDirective(state, child);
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
		if (childRule == rules.conversionFunctionDecl)
			return emitConversionFunctionDecl(state, child);
		if (childRule == rules.functionDefinition)
			return emitFunctionDefinition(state, child);
		if (childRule == rules.declaration)
			return emitFileDeclaration(state, child);
	}
	return true;
}

private bool emitStandaloneAttrDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode) @trusted {
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, declNode, rawAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	if (fp.dynarray.size(rawAttrs) == 0) return true;
	return creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(rawAttrs), creek.types.AttrTarget.statement, doir.core.strings.unnamed);
}

private creek.emit_types.DeclSpecResult resolveDeclSpecsWithCxxAttrs(ref creek.emit_state.EmitState state, ecrs.registry.EntityId specNode, const(creek.emit_attr.RawAttribute)[] rawAttrs, size_t depth, creek.emit_types.EnumAttrHint enumHint) @trusted {
	creek.emit_cxx.CxxRecordAttrs cxxRecAttrs;
	if (!creek.emit_cxx.extractCxxRecordAttrs(state, rawAttrs, cxxRecAttrs))
		return creek.emit_types.DeclSpecResult.init;
	immutable savedPendingRec = state.pendingCxxRecordAttrs;
	state.pendingCxxRecordAttrs = cxxRecAttrs;
	scope(exit) state.pendingCxxRecordAttrs = savedPendingRec;
	return creek.emit_types.resolveDeclSpecifiers(state, specNode, depth, enumHint);
}

private bool emitFileDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode) @trusted {
	const rules = &state.grammar.rules;
	immutable saNode = creek.emit_types.findDirectChild(state, declNode, rules.staticAssertDeclaration);
	if (saNode != ecrs.registry.invalidEntity)
		return creek.emit_types.evaluateStaticAssert(state, saNode);
	immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity)
		return emitStandaloneAttrDecl(state, declNode);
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
	auto spec = resolveDeclSpecsWithCxxAttrs(state, specNode, fp.dynarray.slice(rawAttrs), 0, enumHint);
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
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) combinedAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(combinedAttrs);
	collectDeclaratorAttrs(state, initDecl, declNode, rawAttrs, combinedAttrs);
	creek.types.TypeId fullType = resolved.fullType;
	if (creek.types.typeOf(*state.types, fullType).kind == creek.types.TypeKind.function_
		&& creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, fullType).inner).kind != creek.types.TypeKind.type_)
		fullType = applyConstexprFnStage(state, fullType, spec.isComptime, attrs, fp.dynarray.slice(combinedAttrs));
	return registerFunctionPrototype(state, spec, nameSlice, fullType, initDecl, attrs, fp.dynarray.slice(combinedAttrs), fp.dynarray.slice(resolved.paramDefaults));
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

	immutable savedNs = state.currentNamespace;
	immutable savedInType = state.inTypeBody;
	fp.string.String rawDeclOwned;
	scope(exit) fp.string.free(rawDeclOwned);
	const rawDeclName = extractDeclaratorNameOwned(state, declNode, rawDeclOwned);
	const(char)[] qualLeaf;
	bool hasQualifiedOwner = false;
	if (fp.string.contains(rawDeclName, "::")) {
		size_t targetNs = 0;
		if (!creek.emit_ns.resolveQualifiedPrefix(state, rawDeclName, targetNs, qualLeaf))
			return creek.emit_state.failEmit(state, "unknown namespace or type in qualified declaration");
		state.currentNamespace = targetNs;
		state.inTypeBody = targetNs != 0 && state.namespaces[targetNs].ownerTypeId != creek.types.invalidType;
		hasQualifiedOwner = true;
	}
	scope(exit) {
		state.currentNamespace = savedNs;
		state.inTypeBody = savedInType;
	}

	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType, 0, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok) {
		if (state.unresolvedType) return false;
		return creek.emit_state.failEmit(state, "invalid file-scope declarator");
	}
	const nameSlice = hasQualifiedOwner ? qualLeaf : fp.string.slice(resolved.name);
	if (nameSlice.length == 0) return true;
	immutable savedExportScope = state.inExportedScope;
	if (spec.isExport) state.inExportedScope = true;
	scope(exit) state.inExportedScope = savedExportScope;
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
	if (effectiveSpec.isAuto && !effectiveSpec.hasTypeSpec && initNode != ecrs.registry.invalidEntity) {
		immutable ovOutcome = creek.emit_overload.tryEmitExplicitOverloadDecl(state, nameSlice, initNode, attrs, 0);
		if (ovOutcome == creek.emit_overload.ExplicitOverloadOutcome.failed) return false;
		if (ovOutcome == creek.emit_overload.ExplicitOverloadOutcome.matched) return true;
	}
	immutable isTypeVar = fullType != creek.types.invalidType && creek.types.typeOf(*state.types, fullType).kind == creek.types.TypeKind.type_;
	if (isTypeVar || shouldEmitAsComptimeDecl(state, effectiveSpec, fullType, initNode))
		return emitComptimeOrTypeVarDecl(state, effectiveSpec, nameSlice, fullType, initNode, fp.dynarray.slice(combinedAttrs), creek.emit_comptime.ComptimeDeclScope.file_, 0);

	const savedGlobalVar = state.currentGlobalInitVar;
	immutable savedGlobalInline = state.currentGlobalInitInline;
	immutable savedLamCount = state.currentFnLambdaCount;
	state.currentGlobalInitVar = fp.string.clone(nameSlice).get(fp.string.String.init);
	state.currentGlobalInitInline = !effectiveSpec.isStatic && (effectiveSpec.isInline || state.currentNamespace != 0);
	state.currentFnLambdaCount = 0;
	scope(exit) {
		fp.string.free(state.currentGlobalInitVar);
		state.currentGlobalInitVar = cast(fp.string.String) savedGlobalVar;
		state.currentGlobalInitInline = savedGlobalInline;
		state.currentFnLambdaCount = savedLamCount;
	}
	return emitFileValueOrProtoDecl(state, effectiveSpec, nameSlice, fullType, resolved.topQuals, initDecl, initNode, attrs, fp.dynarray.slice(combinedAttrs), fp.dynarray.slice(resolved.paramDefaults));
}

private bool emitFileValueOrProtoDecl(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult effectiveSpec, const(char)[] nameSlice, creek.types.TypeId fullType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initDecl, ecrs.registry.EntityId initNode, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] combinedAttrs, const(creek.types.ParamDefaultInfo)[] paramDefaults = null) @trusted {
	if (effectiveSpec.isAuto && !effectiveSpec.hasTypeSpec) {
		if (initNode == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "`auto` declaration requires an initializer");
		immutable deduced = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode));
		if (deduced == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "cannot deduce type for `auto` declaration");
		fullType = applyAutoDeclaratorPattern(state, fullType, deduced);
		if (fullType == creek.types.invalidType) return false;
	}
	immutable typeKind = creek.types.typeOf(*state.types, fullType).kind;
	if (typeKind == creek.types.TypeKind.function_) {
		if (creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, fullType).inner).kind != creek.types.TypeKind.type_)
			fullType = applyConstexprFnStage(state, fullType, effectiveSpec.isComptime, attrs, combinedAttrs);
		return registerFunctionPrototype(state, effectiveSpec, nameSlice, fullType, initDecl, attrs, combinedAttrs, paramDefaults);
	}
	if (effectiveSpec.isExtern && initNode == ecrs.registry.invalidEntity)
		return registerExternGlobal(state, effectiveSpec, nameSlice, fullType, topQuals, initDecl, attrs);
	return emitGlobalVariable(state, effectiveSpec, nameSlice, fullType, topQuals, initNode, attrs, combinedAttrs);
}

private bool needsTypeAliasEntityCopy(ref const creek.emit_state.EmitState state, const(creek.emit_attr.RawAttribute)[] attrs) @safe {
	if (attrs.length == 0) return false;
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek) return false;
	foreach (ref item; attrs) {
		if (!item.isGnu) return true;
	}
	return false;
}

private bool emitAttributedTypedef(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId targetType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initDecl, ecrs.registry.EntityId declNode, const(creek.emit_attr.RawAttribute)[] baseAttrs) @trusted {
	if (!creek.emit_state.registerTypedef(state, nameSlice, targetType, topQuals))
		return false;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) combined;
	scope(exit) creek.emit_attr.freeRawAttributes(combined);
	collectDeclaratorAttrs(state, initDecl, declNode, baseAttrs, combined);
	if (!needsTypeAliasEntityCopy(state, fp.dynarray.slice(combined))) return true;
	immutable targetDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	immutable aliasId = creek.emit_state.freshName(state, "_c_ta_");
	immutable typeKeyword = doir.core.strings.intern(*state.strings, "type");
	immutable doir.core.strings.StringId[1] copyArgs = [targetDoir];
	if (doir.core.builders.pushCall(state.rootBlock, aliasId, typeKeyword, doir.core.strings.intern(*state.strings, "std.types.distinct_copy"), copyArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting attributed typedef");
	return creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(combined), creek.types.AttrTarget.typeAlias, aliasId);
}

private bool emitComptimeOrTypeVarDecl(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fullType, ecrs.registry.EntityId initNode, const(creek.emit_attr.RawAttribute)[] combinedAttrs, creek.emit_comptime.ComptimeDeclScope declScope, size_t depth) @trusted {
	if (!creek.emit_comptime.emitComptimeDecl(state, spec, nameSlice, fullType, initNode, declScope, depth))
		return false;
	immutable isTypeVar = fullType != creek.types.invalidType && creek.types.typeOf(*state.types, fullType).kind == creek.types.TypeKind.type_;
	if (isTypeVar && combinedAttrs.length > 0)
		return applyComptimeTypeAliasAttrs(state, nameSlice, combinedAttrs);
	return true;
}

private bool applyComptimeTypeAliasAttrs(ref creek.emit_state.EmitState state, const(char)[] nameSlice, const(creek.emit_attr.RawAttribute)[] attrs) @trusted {
	immutable targetType = creek.emit_state.lookupTypedef(state, nameSlice);
	if (targetType == creek.types.invalidType) return true;
	immutable targetDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	immutable aliasId = creek.emit_state.freshName(state, "_c_ta_");
	immutable typeKeyword = doir.core.strings.intern(*state.strings, "type");
	immutable doir.core.strings.StringId[1] copyArgs = [targetDoir];
	if (doir.core.builders.pushCall(state.rootBlock, aliasId, typeKeyword, doir.core.strings.intern(*state.strings, "std.types.distinct_copy"), copyArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting attributed `constexpr type` alias");
	return creek.emit_attr.applyEntityAttributes(state, attrs, creek.types.AttrTarget.typeAlias, aliasId);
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
	const rules = &state.grammar.rules;
	immutable direct = creek.emit_types.findDirectChild(state, declNode, rules.directDeclarator);
	if (direct == ecrs.registry.invalidEntity) return;
	creek.emit_attr.collectAttributes(state, direct, output, creek.emit_attr.AttrScanMode.directOnly, 0);
	foreach (child; parse.cst.childrenOf(*state.store, direct)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.declaratorSuffix)
			creek.emit_attr.collectAttributes(state, child, output, creek.emit_attr.AttrScanMode.directOnly, 0);
	}
}

private bool registerFunctionPrototype(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType, ecrs.registry.EntityId initDecl, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs = null, const(creek.types.ParamDefaultInfo)[] paramDefaults = null) {
	creek.types.TypeId methodRecord = creek.types.invalidType;
	auto methodQuals = creek.types.PointerQualifiers.none;
	if (attrs.hasMethod && !creek.emit_ns.validateMethodAttr(state, fnType, fp.string.slice(attrs.methodTypeName), methodRecord, methodQuals))
		return false;

	if (!validateOperatorFunctionAttrs(state, fnType, attrs)) return false;

	creek.emit_cxx.CxxFunctionAttrs cxxAttrs;
	scope(exit) creek.emit_cxx.freeCxxFunctionAttrs(cxxAttrs);
	if (rawAttrs.length > 0 && !creek.emit_cxx.extractCxxFunctionAttrs(state, rawAttrs, cxxAttrs))
		return false;
	immutable ownerRecord = resolveEffectiveMethodRecord(state, methodRecord);
	if (cxxAttrs.specialKind != creek.types.CxxSpecialKind.none
		&& !creek.emit_cxx.validateCxxSpecialMember(state, cxxAttrs.specialKind, ownerRecord, fnType, nameSlice))
		return false;

	creek.emit_overload.OverloadSlotPlan ovPlan;
	scope(exit) creek.emit_overload.freeOverloadSlotPlan(ovPlan);
	immutable linkage = spec.isStatic ? creek.emit_overload.OverloadLinkage.internal_ : creek.emit_overload.OverloadLinkage.external_;
	if (!creek.emit_overload.prepareFunctionOverload(state, nameSlice, fnType, creek.emit_overload.OverloadRegisterKind.prototype, linkage, attrs, ovPlan))
		return false;
	immutable providesExternalDecl = !spec.isStatic && (!spec.isInline || spec.isExtern);
	if (providesExternalDecl && !promoteInlineOnlyFunctionToExternal(state, nameSlice, fnType))
		return false;
	if (ovPlan.handled)
		return mergeDefaultsIntoExistingFunction(state, nameSlice, fnType, paramDefaults);
	uint defaultSetIndex;
	defaultSetIndex = 0;
	if (!validateAndRegisterParamDefaults(state, fnType, paramDefaults, defaultSetIndex))
		return false;
	if (defaultSetIndex != 0) {
		immutable dedicatedFn = creek.types.cloneFunctionType(*state.types, fnType);
		if (dedicatedFn != creek.types.invalidType) fnType = dedicatedFn;
	}

	const protoSpec = ProtoEntrySpec(nameSlice, fnType, methodRecord, methodQuals, providesExternalDecl, defaultSetIndex, initDecl);
	creek.emit_state.SymbolEntry entry;
	if (!populateFunctionPrototypeEntry(state, spec, protoSpec, cxxAttrs, attrs, rawAttrs, ovPlan, entry))
		return false;
	auto registered = ovPlan.isOverloaded
		? creek.emit_overload.finalizeOverloadMember(state, ovPlan, entry)
		: creek.emit_state.registerSymbol(state, entry);
	if (registered is null) return false;
	if (registered.isAliasDecl) {
		if (!creek.emit_state.materializeExternSymbol(state, *registered)) return false;
		const aliasDoir = fp.string.size(registered.doirName) > 0 ? fp.string.slice(registered.doirName) : fp.string.slice(registered.name);
		immutable aliasRef = doir.core.strings.intern(*state.strings, aliasDoir);
		if (!creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.function_, aliasRef))
			return false;
	}
	return true;
}

private struct ProtoEntrySpec {
	const(char)[] nameSlice;
	creek.types.TypeId fnType;
	creek.types.TypeId methodRecord;
	creek.types.PointerQualifiers methodQuals;
	bool providesExternalDecl;
	uint defaultSetIndex;
	ecrs.registry.EntityId initDecl;
}

private bool populateFunctionPrototypeEntry(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ref const ProtoEntrySpec protoSpec, ref const creek.emit_cxx.CxxFunctionAttrs cxxAttrs, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs, ref const creek.emit_overload.OverloadSlotPlan ovPlan, ref creek.emit_state.SymbolEntry entry) {
	const nameSlice = protoSpec.nameSlice;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning function name");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = protoSpec.fnType;
	entry.kind = creek.emit_state.SymbolKind.functionDecl;
	entry.isStatic = spec.isStatic;
	entry.isStaticMethod = attrs.isStaticMethod;
	entry.ownerNamespace = state.currentNamespace;
	entry.methodRecordType = protoSpec.methodRecord;
	entry.methodQuals = protoSpec.methodQuals;
	entry.methodRefKind = extractFirstParamRefKind(*state.types, protoSpec.fnType);
	entry.cxxSpecialKind = cxxAttrs.specialKind;
	entry.isCxxVirtual = cxxAttrs.isVirtual;
	entry.cxxVirtualSlot = cxxAttrs.virtualSlot;
	entry.isCxxNoexcept = cxxAttrs.isNoexcept;
	entry.isNoreturn = spec.isNoreturn || creek.emit_attr.hasNoreturnAttr(rawAttrs);
	entry.isNodiscard = creek.emit_attr.hasNodiscardAttr(rawAttrs);
	entry.isDeprecated = creek.emit_attr.hasDeprecatedAttr(rawAttrs);
	entry.isAliasDecl = creek.emit_attr.hasGnuAliasAttr(rawAttrs);
	entry.hasExternalDecl = protoSpec.providesExternalDecl;
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	entry.isLvalueReturn = attrs.isLvalueReturn;
	entry.isConversionOp = nameSlice == "operator@conv";
	entry.defaultSetIndex = protoSpec.defaultSetIndex;
	if (!assignPrototypeDoirName(state, spec, nameSlice, ovPlan, entry)) {
		creek.emit_state.freeSymbolEntry(entry);
		return false;
	}
	if (attrs.hasLinkName && fp.string.size(attrs.linkName) > 0) {
		const linkCopy = fp.string.clone(fp.string.slice(attrs.linkName));
		if (!linkCopy.isNull) entry.linkName = cast(fp.string.String) linkCopy.get;
	} else {
		cast(void) creek.emit_types.extractAsmRename(state, protoSpec.initDecl, entry.linkName);
	}
	return true;
}

private bool assignPrototypeDoirName(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, ref const creek.emit_overload.OverloadSlotPlan ovPlan, ref creek.emit_state.SymbolEntry entry) {
	const safeLeaf = creek.emit_operator.sanitizeDoirOperatorLeaf(nameSlice);
	if (ovPlan.isOverloaded && fp.string.size(ovPlan.assignedRootName) > 0) {
		const rootCopy = fp.string.clone(fp.string.slice(ovPlan.assignedRootName));
		const doirCopy = fp.string.clone(fp.string.slice(ovPlan.assignedRootName));
		if (rootCopy.isNull || doirCopy.isNull) {
			if (!rootCopy.isNull) { auto owned = cast(fp.string.String) rootCopy.get; fp.string.free(owned); }
			if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
			return creek.emit_state.failEmit(state, "out of memory naming overloaded prototype");
		}
		entry.rootDoirName = cast(fp.string.String) rootCopy.get;
		entry.doirName = cast(fp.string.String) doirCopy.get;
		return true;
	}
	if (state.mode == creek.emit_state.EmitMode.headerModule) {
		entry.moduleBlock = state.rootBlock.block;
		const qualified = fp.string.size(state.modulePrefix) > 0
			? fp.string.joined(fp.string.slice(state.modulePrefix), ".", safeLeaf)
			: fp.string.clone(safeLeaf);
		if (qualified.isNull) return creek.emit_state.failEmit(state, "out of memory building qualified header symbol name");
		entry.doirName = cast(fp.string.String) qualified.get;
		return true;
	}
	if (state.currentNamespace != 0 && !spec.isStatic) {
		entry.doirName = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, safeLeaf);
		return fp.string.size(entry.doirName) > 0 || creek.emit_state.failEmit(state, "out of memory building namespaced function DOIR name");
	}
	if (creek.emit_operator.isOperatorName(nameSlice)) {
		immutable freshOp = creek.emit_state.freshName(state, "_c_op_");
		const opCopy = fp.string.clone(doir.core.strings.text(*state.strings, freshOp));
		const opRootCopy = fp.string.clone(doir.core.strings.text(*state.strings, freshOp));
		if (opCopy.isNull || opRootCopy.isNull) {
			if (!opCopy.isNull) { auto owned = cast(fp.string.String) opCopy.get; fp.string.free(owned); }
			if (!opRootCopy.isNull) { auto owned = cast(fp.string.String) opRootCopy.get; fp.string.free(owned); }
			return creek.emit_state.failEmit(state, "out of memory naming global operator prototype");
		}
		entry.doirName = cast(fp.string.String) opCopy.get;
		entry.rootDoirName = cast(fp.string.String) opRootCopy.get;
		return true;
	}
	auto mangled = makeUnitDoirName(state, nameSlice, spec.isStatic);
	if (fp.string.size(mangled) == 0) return creek.emit_state.failEmit(state, "out of memory cloning function DOIR name");
	entry.doirName = mangled;
	return true;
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
	entry.isConst = creek.emit_types.isConstBinding(state, topQuals) || spec.isConstexpr;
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
		const calleeName = isThreadLocal ? "std.static.allocate_thread_local" : "std.static.allocate";
		immutable callee = doir.core.strings.intern(*state.strings, calleeName);
		immutable doir.core.strings.StringId[2] allocArgs = [valDoirType, alignConst];
		return doir.core.builders.pushCall(state.rootBlock, symId, ptrDoirType, callee, allocArgs[]);
	}
	const calleeName = isThreadLocal ? "std.static.allocate_thread_local" : "std.static.allocate";
	immutable callee = doir.core.strings.intern(*state.strings, calleeName);
	immutable doir.core.strings.StringId[1] allocArgs = [valDoirType];
	return doir.core.builders.pushCall(state.rootBlock, symId, ptrDoirType, callee, allocArgs[]);
}

private bool registerGlobalSymbolEntry(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, ref fp.string.String entryDoirName, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initNode, ref const creek.emit_ns.DeclAttrInfo attrs, bool isDeprecated = false) {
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
	entry.isDeprecated = isDeprecated;
	entry.ownerNamespace = state.currentNamespace;
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	entry.isLvalueReturn = attrs.isLvalueReturn;
	entry.isConversionOp = nameSlice == "operator@conv";
	entry.isDefined = true;
	entry.doirMaterialized = true;
	entry.isThreadLocal = spec.isThreadLocal;
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	entry.isConst = creek.emit_types.isConstBinding(state, topQuals) || spec.isConstexpr || spec.isComptime;
	entry.isConstexprObject = spec.isConstexpr || spec.isComptime;
	attachConstexprValue(state, entry, spec.isConstexpr, initNode, varType, 0);
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool applyGlobalVisibilityFlags(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, ecrs.registry.EntityId entity, const(creek.emit_attr.RawAttribute)[] rawAttrs) {
	if (creek.emit_attr.hasBuiltinCreekAttr(state, rawAttrs, "internal"))
		return doir.core.builders.addFlags(*state.store, entity, doir.core.components.ast.Flags.Internal)
			? true : creek.emit_state.failEmit(state, "out of memory marking global Internal");
	if (shouldExportObjectSymbol(state, spec, nameSlice) && state.mode == creek.emit_state.EmitMode.objectFile
		&& !doir.core.builders.addFlags(*state.store, entity, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory exporting global symbol");
	return true;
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

	immutable hasNsBlock = state.currentNamespace != 0 && state.namespaces[state.currentNamespace].doirBlock != ecrs.registry.invalidEntity;
	immutable inPublicNs = state.currentNamespace != 0 && !spec.isStatic && hasNsBlock;
	doir.core.strings.StringId symId = doir.core.strings.refused;
	fp.string.String entryDoirName;
	if (inPublicNs) {
		symId = creek.emit_state.freshName(state, "_c_nsg_");
		entryDoirName = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, nameSlice);
	} else if (state.currentNamespace != 0 && !spec.isStatic) {
		symId = creek.emit_state.freshName(state, "_c_nsg_");
		const copy = fp.string.clone(doir.core.strings.text(*state.strings, symId));
		if (!copy.isNull) entryDoirName = cast(fp.string.String) copy.get;
	} else {
		entryDoirName = makeUnitDoirName(state, nameSlice, isTuPrivateSymbol(state, spec, nameSlice, attrs));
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
	if (!applyGlobalVisibilityFlags(state, spec, nameSlice, entity, rawAttrs)) {
		fp.string.free(entryDoirName);
		return false;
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
	if (!registerGlobalSymbolEntry(state, spec, nameSlice, entryDoirName, varType, topQuals, initNode, attrs, creek.emit_attr.hasDeprecatedAttr(rawAttrs)))
		return false;

	immutable isReadOnly = (creek.emit_types.isConstBinding(state, topQuals) || spec.isConstexpr || spec.isComptime) && !spec.isVolatile && !spec.isThreadLocal;
	immutable freeze = isReadOnly ? creek.emit_init.FreezeKind.readOnly : creek.emit_init.FreezeKind.mutable_;
	immutable isConstexprGlobal = spec.isConstexpr || spec.isComptime;
	immutable initKind = isConstexprGlobal ? creek.emit_init.GlobalInitKind.constexprObject : creek.emit_init.GlobalInitKind.regular;
	if (!creek.emit_init.emitGlobalInitializer(state, symId, varType, initNode, freeze, 0, initKind)) return false;
	if (rawAttrs.length > 0 && !creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.variable, symId))
		return false;
	if (!spec.isStatic && (state.currentNamespace != 0 || attrs.hasLinkName)) {
		immutable varMut = isReadOnly ? creek.emit_ns.MangleVarMutability.const_ : creek.emit_ns.MangleVarMutability.mutable_;
		auto mangleOpts = creek.emit_ns.CxxMangleOptions(varMut);
		return creek.emit_ns.applyCxxSymbolMangling(state, symId, ptrDoirType, nameSlice, varType, state.currentNamespace, creek.types.invalidType, creek.types.PointerQualifiers.none, attrs, creek.emit_ns.MangleEntityKind.variable_, mangleOpts);
	}
	return true;
}


// --- function definitions ----------------------------------------------------

private bool emitResolvedFunctionDef(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_types.DeclaratorResult resolved, const(char)[] overrideName, ecrs.registry.EntityId fnDefNode, ecrs.registry.EntityId declNode, ecrs.registry.EntityId bodyNode, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs) @trusted {
	immutable savedExportScope = state.inExportedScope;
	if (spec.isExport) state.inExportedScope = true;
	scope(exit) state.inExportedScope = savedExportScope;
	const nameSlice = overrideName.length > 0 ? overrideName : fp.string.slice(resolved.name);
	if (spec.isAuto && !spec.hasTypeSpec)
		return creek.emit_state.failEmit(state, "named functions require an explicit return type; use deduced `constexpr type T` parameters for generic returns");
	creek.types.TypeId fnType = resolved.fullType;
	if (!validateOperatorFunctionAttrs(state, fnType, attrs)) return false;
	immutable retKind = creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, fnType).inner).kind;
	if (spec.isComptime && retKind == creek.types.TypeKind.type_)
		return registerTypeConstructorSymbol(state, nameSlice, fnType, fnDefNode, rawAttrs);
	fnType = applyConstexprFnStage(state, fnType, spec.isComptime, attrs, rawAttrs);
	if (hasAnyParameterAttributes(state, declNode) || hasAnyParamDefault(fp.dynarray.slice(resolved.paramDefaults))
		|| hasAnyRestrictParam(fp.dynarray.slice(resolved.paramQuals))
		|| spec.isNoreturn || creek.emit_attr.hasNoreturnAttr(rawAttrs)
		|| creek.emit_attr.hasAlwaysInlineAttr(rawAttrs) || creek.emit_attr.hasNoinlineAttr(rawAttrs)
		|| creek.emit_attr.hasBuiltinCreekAttr(state, rawAttrs, "abi")) {
		immutable dedicatedFn = creek.types.cloneFunctionType(*state.types, fnType);
		if (dedicatedFn != creek.types.invalidType) fnType = dedicatedFn;
	}
	immutable needsCstTemplate = creek.types.hasComptimeStringParam(*state.types, fnType)
		|| creek.types.hasUnboundDeducedTypeParam(*state.types, fnType)
		|| creek.types.hasTemplatePatternType(*state.types, fnType)
		|| (creek.types.isParameterizedFunction(*state.types, fnType)
			&& (creek.emit_switch.subtreeContainsComptimeSwitch(state, bodyNode)
				|| subtreeRequiresCstSpecialization(state, fnType, fp.dynarray.slice(resolved.parameterNames), bodyNode, 0)));
	if (needsCstTemplate)
		return registerTemplateFunctionSymbol(state, spec, nameSlice, fnType, fnDefNode, attrs, rawAttrs, fp.dynarray.slice(resolved.paramDefaults));
	if (state.mode == creek.emit_state.EmitMode.headerModule && fp.string.size(state.modulePrefix) > 0) {
		immutable skipStaticInline = state.allowHeaderStaticInlineSkip && spec.isStatic;
		if (!spec.isExtern && !skipStaticInline) {
			state.unresolvedType = true;
			return false;
		}
		return registerFunctionPrototype(state, spec, nameSlice, fnType, fnDefNode, attrs, rawAttrs, fp.dynarray.slice(resolved.paramDefaults));
	}

	creek.types.TypeId methodRecord = creek.types.invalidType;
	auto methodQuals = creek.types.PointerQualifiers.none;
	if (attrs.hasMethod && !creek.emit_ns.validateMethodAttr(state, fnType, fp.string.slice(attrs.methodTypeName), methodRecord, methodQuals))
		return false;

	immutable savedFnInst = state.currentFnInstanceId;
	state.currentFnInstanceId = state.nextFnInstanceId++;
	scope(exit) state.currentFnInstanceId = savedFnInst;

	const fnParams = FnParamSlices(fp.dynarray.slice(resolved.parameterNames), fp.dynarray.slice(resolved.paramIsConst), fp.dynarray.slice(resolved.paramQuals), fp.dynarray.slice(resolved.paramDefaults));
	return emitDefinedFunctionBlock(state, spec, nameSlice, fnType, fnParams, declNode, bodyNode, methodRecord, methodQuals, attrs, rawAttrs);
}

private bool isTypeParamNamed(ref const creek.emit_state.EmitState state, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, const(char)[] ident) {
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	immutable count = fp.dynarray.size(fnInfo.parameters);
	foreach (index; 0 .. count) {
		if (index >= paramNames.length || fp.string.slice(paramNames[index]) != ident) continue;
		immutable paramType = fnInfo.parameters[index];
		if (creek.types.containsTypeParam(*state.types, paramType)) return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a parameterized function body requires Creek CST specialization
private bool subtreeRequiresCstSpecialization(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const kids = parse.cst.childrenOf(*state.store, node);
	if (rule == rules.postfixExpression && kids.length >= 2) {
		const headName = creek.emit_types.extractIdentifierText(state, kids[0]);
		const firstSuffix = creek.emit_types.cstTrimmedText(state, kids[1]);
		if (headName.length > 0 && firstSuffix.length > 0) {
			if (firstSuffix[0] == '(') {
				if (isTypeParamNamed(state, fnType, paramNames, headName)) return true;
				const sym = creek.emit_state.lookupSymbol(state, headName);
				if (sym !is null && sym.kind == creek.emit_state.SymbolKind.overloadSet) return true;
			} else if (fp.string.startsWith(firstSuffix, ".") || fp.string.startsWith(firstSuffix, "->")
				|| fp.string.startsWith(firstSuffix, "?.") || fp.string.startsWith(firstSuffix, "?->")) {
				if (isTypeParamNamed(state, fnType, paramNames, headName)) return true;
			}
		}
	}
	foreach (child; kids)
		if (subtreeRequiresCstSpecialization(state, fnType, paramNames, child, depth + 1)) return true;
	return false;
}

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

	immutable savedNs = state.currentNamespace;
	immutable savedInType = state.inTypeBody;
	fp.string.String rawDeclOwned;
	scope(exit) fp.string.free(rawDeclOwned);
	const rawDeclName = extractDeclaratorNameOwned(state, declNode, rawDeclOwned);
	const(char)[] qualLeaf;
	if (fp.string.contains(rawDeclName, "::")) {
		size_t targetNs = 0;
		if (!creek.emit_ns.resolveQualifiedPrefix(state, rawDeclName, targetNs, qualLeaf))
			return creek.emit_state.failEmit(state, "unknown namespace or type in qualified function definition");
		state.currentNamespace = targetNs;
		state.inTypeBody = targetNs != 0 && state.namespaces[targetNs].ownerTypeId != creek.types.invalidType;
	}
	scope(exit) {
		state.currentNamespace = savedNs;
		state.inTypeBody = savedInType;
	}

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
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType, 0, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	creek.emit_state.popScope(state);
	if (!resolved.ok || creek.types.typeOf(*state.types, resolved.fullType).kind != creek.types.TypeKind.function_)
		return state.unresolvedType ? false : creek.emit_state.failEmit(state, "invalid function declarator");

	return emitResolvedFunctionDef(state, spec, resolved, qualLeaf, fnDefNode, declNode, bodyNode, attrs, fp.dynarray.slice(rawAttrs));
}

private bool registerTemplateFunctionSymbol(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType, ecrs.registry.EntityId fnDefNode, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs, const(creek.types.ParamDefaultInfo)[] paramDefaults = null) {
	creek.emit_overload.OverloadSlotPlan ovPlan;
	scope(exit) creek.emit_overload.freeOverloadSlotPlan(ovPlan);
	immutable linkage = spec.isStatic ? creek.emit_overload.OverloadLinkage.internal_ : creek.emit_overload.OverloadLinkage.external_;
	if (!creek.emit_overload.prepareFunctionOverload(state, nameSlice, fnType, creek.emit_overload.OverloadRegisterKind.templateDef, linkage, attrs, ovPlan))
		return false;
	if (ovPlan.handled) return true;
	uint defaultSetIndex = 0;
	if (!validateAndRegisterParamDefaults(state, fnType, paramDefaults, defaultSetIndex))
		return false;

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory registering generic/comptime template function");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = fnType;
	entry.kind = creek.emit_state.SymbolKind.templateFunction;
	entry.ownerNamespace = state.currentNamespace;
	entry.templateNode = fnDefNode;
	entry.templateCstRoot = state.cstRoot;
	entry.isStatic = spec.isStatic;
	entry.isNoreturn = spec.isNoreturn || creek.emit_attr.hasNoreturnAttr(rawAttrs);
	entry.isNodiscard = creek.emit_attr.hasNodiscardAttr(rawAttrs);
	entry.isDeprecated = creek.emit_attr.hasDeprecatedAttr(rawAttrs);
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	entry.isLvalueReturn = attrs.isLvalueReturn;
	entry.isConversionOp = nameSlice == "operator@conv";
	entry.defaultSetIndex = defaultSetIndex;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	if (ovPlan.isOverloaded)
		return creek.emit_overload.finalizeOverloadMember(state, ovPlan, entry) !is null;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool rejectConflictingRecordFieldName(ref creek.emit_state.EmitState state, const(char)[] nameSlice) {
	if (state.currentNamespace == 0 || state.currentNamespace >= fp.dynarray.size(state.namespaces))
		return true;
	immutable ownerRec = state.namespaces[state.currentNamespace].ownerTypeId;
	if (ownerRec != creek.types.invalidType && creek.types.typeOf(*state.types, ownerRec).kind == creek.types.TypeKind.record
		&& creek.types.findField(*state.types, ownerRec, nameSlice) != fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "member function name conflicts with struct/union data field");
	return true;
}

private bool allocateFunctionDoirNames(ref creek.emit_state.EmitState state, bool isStatic, const(char)[] nameSlice, ref const creek.emit_overload.OverloadSlotPlan ovPlan, ref fp.string.String qualifiedDoirOut, ref doir.core.strings.StringId rootFnIdOut, ref ecrs.registry.EntityId aliasEntityOut) {
	aliasEntityOut = ecrs.registry.invalidEntity;
	if (ovPlan.isOverloaded && fp.string.size(ovPlan.assignedRootName) > 0) {
		const copy = fp.string.clone(fp.string.slice(ovPlan.assignedRootName));
		if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning overloaded function name");
		qualifiedDoirOut = cast(fp.string.String) copy.get;
		rootFnIdOut = doir.core.strings.intern(*state.strings, fp.string.slice(qualifiedDoirOut));
		return rootFnIdOut != doir.core.strings.refused;
	}
	immutable hasNsBlock = state.currentNamespace != 0 && state.namespaces[state.currentNamespace].doirBlock != ecrs.registry.invalidEntity;
	immutable inPublicNs = state.currentNamespace != 0 && !isStatic && hasNsBlock;
	immutable inEnumNs = state.currentNamespace != 0 && !isStatic && !hasNsBlock;
	const safeLeaf = creek.emit_operator.sanitizeDoirOperatorLeaf(nameSlice);
	if (inPublicNs || inEnumNs) {
		if (ovPlan.isDuplicateMerge && fp.string.size(ovPlan.assignedRootName) > 0)
			rootFnIdOut = doir.core.strings.intern(*state.strings, fp.string.slice(ovPlan.assignedRootName));
		else
			rootFnIdOut = creek.emit_state.freshName(state, "_c_nsf_");
		qualifiedDoirOut = inPublicNs
			? creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, safeLeaf)
			: fp.string.clone(doir.core.strings.text(*state.strings, rootFnIdOut)).get(fp.string.String.init);
	} else if (creek.emit_operator.isOperatorName(nameSlice)) {
		if (ovPlan.isDuplicateMerge && fp.string.size(ovPlan.assignedRootName) > 0)
			rootFnIdOut = doir.core.strings.intern(*state.strings, fp.string.slice(ovPlan.assignedRootName));
		else
			rootFnIdOut = creek.emit_state.freshName(state, "_c_op_");
		qualifiedDoirOut = fp.string.clone(doir.core.strings.text(*state.strings, rootFnIdOut)).get(fp.string.String.init);
	} else {
		qualifiedDoirOut = makeUnitDoirName(state, nameSlice, isStatic);
		if (fp.string.size(qualifiedDoirOut) > 0)
			rootFnIdOut = doir.core.strings.intern(*state.strings, fp.string.slice(qualifiedDoirOut));
	}
	if (fp.string.size(qualifiedDoirOut) == 0 || rootFnIdOut == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory building function DOIR name");
	if (inPublicNs && !exposeNamespacedFunctionAlias(state, safeLeaf, rootFnIdOut, aliasEntityOut))
		return false;
	return true;
}

private creek.types.TypeId resolveEffectiveMethodRecord(ref const creek.emit_state.EmitState state, creek.types.TypeId methodRecord) {
	if (methodRecord != creek.types.invalidType) return methodRecord;
	if (state.currentNamespace != 0 && state.currentNamespace < fp.dynarray.size(state.namespaces))
		return state.namespaces[state.currentNamespace].ownerTypeId;
	return creek.types.invalidType;
}

private creek.types.RefKind extractFirstParamRefKind(ref const creek.types.TypeTable types, creek.types.TypeId fnType) {
	if (fnType == creek.types.invalidType) return creek.types.RefKind.pointer;
	const fnInfo = &creek.types.typeOf(types, fnType);
	if (fnInfo.kind != creek.types.TypeKind.function_) return creek.types.RefKind.pointer;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.runtime_) {
			const paramInfo = &creek.types.typeOf(types, fnInfo.parameters[index]);
			return paramInfo.kind == creek.types.TypeKind.pointer ? paramInfo.refKind : creek.types.RefKind.pointer;
		}
	}
	return creek.types.RefKind.pointer;
}

private doir.core.strings.StringId computeCtorSelfParamName(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, creek.types.CxxSpecialKind specialKind) {
	if (!creek.emit_cxx.isCxxConstructor(specialKind)) return doir.core.strings.unnamed;
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		fp.string.String pName;
		scope(exit) fp.string.free(pName);
		cast(void) fp.string.concatenate(pName, "_p");
		cast(void) fp.string.numbers.appendUnsigned(pName, index);
		return doir.core.strings.intern(*state.strings, fp.string.slice(pName));
	}
	return doir.core.strings.unnamed;
}

private struct PreparedDefinedFn {
	bool ok = false;
	uint defaultSetIndex = 0;
	doir.core.strings.StringId fnDoirType = doir.core.strings.refused;
}

private PreparedDefinedFn prepareDefinedFnTypeAndDefaults(ref creek.emit_state.EmitState state, const(char)[] nameSlice, ref creek.types.TypeId fnType, const(creek.types.ParamDefaultInfo)[] paramDefaults, creek.types.CxxSpecialKind specialKind) {
	PreparedDefinedFn prepared;
	if (!resolveAndValidateDefinedParamDefaults(state, nameSlice, fnType, paramDefaults, prepared.defaultSetIndex))
		return prepared;
	if (prepared.defaultSetIndex != 0 && !creek.types.typeOf(*state.types, fnType).hasDedicatedParams) {
		immutable dedicatedFn = creek.types.cloneFunctionType(*state.types, fnType);
		if (dedicatedFn != creek.types.invalidType) fnType = dedicatedFn;
	}
	prepared.fnDoirType = creek.emit_cxx.ensureCxxSpecialFnDoirType(state, fnType, specialKind);
	if (prepared.fnDoirType == doir.core.strings.refused) {
		cast(void) creek.emit_state.failEmit(state, "out of memory emitting function type");
		return prepared;
	}
	if (prepared.defaultSetIndex != 0 && !attachDoirFunctionParamDefaults(state, fnType, prepared.defaultSetIndex))
		return prepared;
	prepared.ok = rejectConflictingRecordFieldName(state, nameSlice);
	return prepared;
}

private alias ParamDefaultSlice = const(creek.types.ParamDefaultInfo)[];
private alias ParamQualSlice = const(creek.types.PointerQualifiers)[];
private alias RawAttrSlice = const(creek.emit_attr.RawAttribute)[];

private struct FnParamSlices {
	const(fp.string.String)[] names;
	const(bool)[] isConst;
	ParamQualSlice quals;
	ParamDefaultSlice defaults;
}

private bool emitDefinedFunctionBlock(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType, ref const FnParamSlices fnParams, ecrs.registry.EntityId declNode, ecrs.registry.EntityId bodyNode, creek.types.TypeId methodRecord, creek.types.PointerQualifiers methodQuals, ref const creek.emit_ns.DeclAttrInfo attrs, RawAttrSlice rawAttrs) {
	immutable savedDeducing = state.deducingReturnType;
	immutable savedDeduced = state.deducedReturnType;
	immutable savedSawVal = state.sawValueReturn;
	immutable savedSawVoid = state.sawVoidReturn;
	state.deducingReturnType = false;
	scope(exit) {
		state.deducingReturnType = savedDeducing;
		state.deducedReturnType = savedDeduced;
		state.sawValueReturn = savedSawVal;
		state.sawVoidReturn = savedSawVoid;
	}
	creek.emit_cxx.CxxFunctionAttrs cxxAttrs;
	scope(exit) creek.emit_cxx.freeCxxFunctionAttrs(cxxAttrs);
	if (rawAttrs.length > 0 && !creek.emit_cxx.extractCxxFunctionAttrs(state, rawAttrs, cxxAttrs))
		return false;
	immutable ownerRecord = resolveEffectiveMethodRecord(state, methodRecord);
	if (cxxAttrs.specialKind != creek.types.CxxSpecialKind.none
		&& !creek.emit_cxx.validateCxxSpecialMember(state, cxxAttrs.specialKind, ownerRecord, fnType, nameSlice))
		return false;
	const prevSym = findExistingFunctionSymbolForDefaults(state, nameSlice, fnType);
	immutable prevNoreturn = prevSym !is null && prevSym.isNoreturn;
	if (prevNoreturn && !spec.isNoreturn && !creek.emit_attr.hasNoreturnAttr(rawAttrs)) {
		immutable dedicatedFn = creek.types.cloneFunctionType(*state.types, fnType);
		if (dedicatedFn != creek.types.invalidType) fnType = dedicatedFn;
	}
	immutable prepared = prepareDefinedFnTypeAndDefaults(state, nameSlice, fnType, fnParams.defaults, cxxAttrs.specialKind);
	if (!prepared.ok) return false;
	immutable mergedDefaultSetIndex = prepared.defaultSetIndex;
	immutable fnDoirType = prepared.fnDoirType;

	creek.emit_overload.OverloadSlotPlan ovPlan;
	scope(exit) creek.emit_overload.freeOverloadSlotPlan(ovPlan);
	immutable linkage = spec.isStatic ? creek.emit_overload.OverloadLinkage.internal_ : creek.emit_overload.OverloadLinkage.external_;
	if (!creek.emit_overload.prepareFunctionOverload(state, nameSlice, fnType, creek.emit_overload.OverloadRegisterKind.definition, linkage, attrs, ovPlan))
		return false;

	immutable isStrictC = state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.strictC23;
	immutable isInlineOnlyDef = isStrictC && spec.isInline && !spec.isStatic && !spec.isExtern && (prevSym is null || !prevSym.hasExternalDecl);
	immutable isTuLocal = isTuPrivateSymbol(state, spec, nameSlice, attrs) || isInlineOnlyDef;

	fp.string.String qualifiedDoir;
	scope(exit) fp.string.free(qualifiedDoir);
	doir.core.strings.StringId finalRootFnId = doir.core.strings.refused;
	ecrs.registry.EntityId aliasEntity = ecrs.registry.invalidEntity;
	if (!allocateFunctionDoirNames(state, isTuLocal, nameSlice, ovPlan, qualifiedDoir, finalRootFnId, aliasEntity))
		return false;

	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, finalRootFnId, fnDoirType);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting function body block");
	creek.emit_state.stampCstOrigin(state, fnBlock.block, declNode);
	immutable isParamFn = creek.types.isParameterizedFunction(*state.types, fnType);
	immutable isInternalAttr = creek.emit_attr.hasBuiltinCreekAttr(state, rawAttrs, "internal");
	if (!isInternalAttr && !markFunctionExportFlag(state, spec, nameSlice, fnBlock.block, isParamFn, isInlineOnlyDef)) return false;

	auto regArgs = makeDefinedFuncReg(nameSlice, fp.string.slice(qualifiedDoir), doir.core.strings.text(*state.strings, finalRootFnId), fnType, methodRecord, methodQuals, fnBlock.block, aliasEntity, spec, cxxAttrs, rawAttrs, isInlineOnlyDef, mergedDefaultSetIndex);
	if (prevNoreturn) regArgs.isNoreturn = true;
	auto sym = registerDefinedFunctionSymbol(state, spec, regArgs, attrs, ovPlan);
	if (sym is null) return false;

	auto bodyCtx = DefinedFnBodyCtx(nameSlice, fnType, fnBlock, declNode, bodyNode, methodRecord, ownerRecord, methodQuals);
	if (!emitDefinedFunctionBodyWithContext(state, spec, bodyCtx, fnParams, attrs, cxxAttrs))
		return false;
	const metaCtx = DefinedFnMetaCtx(nameSlice, fnType, fnDoirType, finalRootFnId, declNode, methodRecord, ownerRecord, methodQuals, isParamFn, fnParams.quals);
	return finishDefinedFunctionMetadata(state, spec, metaCtx, attrs, cxxAttrs, rawAttrs, ovPlan, sym);
}

private DefinedFuncReg makeDefinedFuncReg(const(char)[] nameSlice, const(char)[] doirNameSlice, const(char)[] rootNameSlice, creek.types.TypeId fnType, creek.types.TypeId methodRecord, creek.types.PointerQualifiers methodQuals, ecrs.registry.EntityId defEntity, ecrs.registry.EntityId aliasEntity, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_cxx.CxxFunctionAttrs cxxAttrs, RawAttrSlice rawAttrs, bool isInlineOnlyDef, uint defaultSetIndex) {
	DefinedFuncReg regArgs;
	regArgs.nameSlice = nameSlice;
	regArgs.doirNameSlice = doirNameSlice;
	regArgs.rootNameSlice = rootNameSlice;
	regArgs.fnType = fnType;
	regArgs.methodRecord = methodRecord;
	regArgs.methodQuals = methodQuals;
	regArgs.defEntity = defEntity;
	regArgs.aliasEntity = aliasEntity;
	regArgs.cxxSpecialKind = cxxAttrs.specialKind;
	regArgs.isCxxVirtual = cxxAttrs.isVirtual;
	regArgs.cxxVirtualSlot = cxxAttrs.virtualSlot;
	regArgs.isCxxNoexcept = cxxAttrs.isNoexcept;
	regArgs.isNoreturn = spec.isNoreturn || creek.emit_attr.hasNoreturnAttr(rawAttrs);
	regArgs.isNodiscard = creek.emit_attr.hasNodiscardAttr(rawAttrs);
	regArgs.isDeprecated = creek.emit_attr.hasDeprecatedAttr(rawAttrs);
	regArgs.isInlineOnly = isInlineOnlyDef;
	regArgs.hasExternalDecl = !spec.isStatic && !isInlineOnlyDef;
	regArgs.defaultSetIndex = defaultSetIndex;
	return regArgs;
}

private struct DefinedFnBodyCtx {
	const(char)[] nameSlice;
	creek.types.TypeId fnType;
	doir.core.builders.BlockBuilder fnBlock;
	ecrs.registry.EntityId declNode;
	ecrs.registry.EntityId bodyNode;
	creek.types.TypeId methodRecord;
	creek.types.TypeId ownerRecord;
	creek.types.PointerQualifiers methodQuals;
}

private bool emitDefinedFunctionBodyWithContext(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ref DefinedFnBodyCtx bodyCtx, ref const FnParamSlices fnParams, ref const creek.emit_ns.DeclAttrInfo attrs, ref const creek.emit_cxx.CxxFunctionAttrs cxxAttrs) {
	immutable isProgramMain = bodyCtx.nameSlice == "main" && state.currentNamespace == 0;
	if (isProgramMain) {
		state.sawMain = true;
		immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, bodyCtx.fnType).parameters);
		state.mainParamCount = paramCount >= 3 ? 3 : (paramCount >= 2 ? 2 : 0);
	}
	immutable savedFnEnt = state.activeFunctionEntity;
	immutable savedLamCount = state.currentFnLambdaCount;
	immutable savedCtorSelf = state.currentCtorSelfParam;
	auto savedEnclosing = swapEnclosingFnInfo(state, bodyCtx.nameSlice, bodyCtx.fnType, state.currentNamespace, bodyCtx.methodRecord, bodyCtx.methodQuals, spec.isInline, spec.isStatic, attrs.isUnmangled);
	state.activeFunctionEntity = bodyCtx.fnBlock.block;
	state.currentFnLambdaCount = 0;
	state.currentCtorSelfParam = computeCtorSelfParamName(state, bodyCtx.fnType, cxxAttrs.specialKind);
	scope(exit) {
		restoreEnclosingFnInfo(state, savedEnclosing);
		state.activeFunctionEntity = savedFnEnt;
		state.currentFnLambdaCount = savedLamCount;
		state.currentCtorSelfParam = savedCtorSelf;
	}
	immutable trackSuggestConst = state.warnings.wSuggestConst && bodyCtx.ownerRecord != creek.types.invalidType
		&& !cxxAttrs.isVirtual && cxxAttrs.specialKind == creek.types.CxxSpecialKind.none && !attrs.isStaticMethod;
	const suggestCtx = SuggestConstCtx(trackSuggestConst, bodyCtx.ownerRecord, bodyCtx.nameSlice, bodyCtx.declNode);
	return emitFunctionBody(state, bodyCtx.fnBlock, bodyCtx.fnType, fnParams.names, fnParams.isConst, fnParams.quals, isProgramMain, bodyCtx.bodyNode, null, &suggestCtx);
}

private struct DefinedFnMetaCtx {
	const(char)[] nameSlice;
	creek.types.TypeId fnType;
	doir.core.strings.StringId fnDoirType;
	doir.core.strings.StringId finalRootFnId;
	ecrs.registry.EntityId declNode;
	creek.types.TypeId methodRecord;
	creek.types.TypeId ownerRecord;
	creek.types.PointerQualifiers methodQuals;
	bool isParamFn;
	ParamQualSlice paramQuals;
}

private bool applyFunctionTypeModifiers(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, doir.core.strings.StringId fnDoirType, const(creek.emit_attr.RawAttribute)[] rawAttrs, bool isNoreturn) {
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable doir.core.strings.StringId[1] modArgs = [fnDoirType];
	if (creek.emit_attr.hasAlwaysInlineAttr(rawAttrs)) {
		if (doir.core.builders.pushCall(state.typesBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "std.functions.always_inline"), modArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting `std.functions.always_inline`");
	}
	if (creek.emit_attr.hasNoinlineAttr(rawAttrs)) {
		if (doir.core.builders.pushCall(state.typesBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "std.functions.never_inline"), modArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting `std.functions.never_inline`");
	}
	if (isNoreturn || spec.isNoreturn || creek.emit_attr.hasNoreturnAttr(rawAttrs)) {
		if (doir.core.builders.pushCall(state.typesBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "std.functions.mark_terminator"), modArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting `std.functions.mark_terminator`");
	}
	return true;
}

private bool hasAnyRestrictParam(ParamQualSlice paramQuals) @safe {
	foreach (qual; paramQuals)
		if ((cast(ubyte) qual & cast(ubyte) creek.types.PointerQualifiers.restrict_) != 0) return true;
	return false;
}

private bool applyDefinedFunctionLinkageAndMangling(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ref const DefinedFnMetaCtx metaCtx, ref const creek.emit_ns.DeclAttrInfo attrs, ref const creek.emit_cxx.CxxFunctionAttrs cxxAttrs, const(creek.emit_attr.RawAttribute)[] rawAttrs, ref const creek.emit_overload.OverloadSlotPlan ovPlan, creek.emit_state.SymbolEntry* sym) {
	immutable isPanicHandler = creek.emit_attr.hasBuiltinCreekAttr(state, rawAttrs, "panic_handler");
	immutable isInternalFn = creek.emit_attr.hasBuiltinCreekAttr(state, rawAttrs, "internal");
	immutable hasCustomMangler = creek.emit_attr.hasBuiltinCreekAttr(state, rawAttrs, "mangler");
	if (isPanicHandler && !registerCustomPanicHandlerFn(state, metaCtx.fnType, metaCtx.finalRootFnId, sym))
		return false;
	if (isInternalFn && sym.doirDefEntity != ecrs.registry.invalidEntity
		&& !doir.core.builders.addFlags(*state.store, sym.doirDefEntity, doir.core.components.ast.Flags.Internal))
		return creek.emit_state.failEmit(state, "out of memory marking function `[[creek::internal]]`");
	if (spec.isStatic || metaCtx.isParamFn || spec.isComptime || isPanicHandler || hasCustomMangler || isInternalFn)
		return true;
	immutable globalPolicy = ovPlan.isOverloaded
		? creek.emit_ns.MangleGlobalPolicy.forceMangle
		: creek.emit_ns.MangleGlobalPolicy.keepPlainC;
	ecrs.registry.EntityId symNameEnt = ecrs.registry.invalidEntity;
	auto mangleOpts = creek.emit_ns.CxxMangleOptions(creek.emit_ns.MangleVarMutability.mutable_, globalPolicy, &symNameEnt);
	mangleOpts.specialKind = cxxAttrs.specialKind;
	mangleOpts.isVirtual = cxxAttrs.isVirtual;
	mangleOpts.selfRefKind = extractFirstParamRefKind(*state.types, metaCtx.fnType);
	immutable isStrictC = state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.strictC23;
	immutable isExportedSym = shouldExportObjectSymbol(state, spec, metaCtx.nameSlice);
	immutable ownerIsTemplate = metaCtx.ownerRecord != creek.types.invalidType
		&& creek.types.typeOf(*state.types, metaCtx.ownerRecord).hasCxxTemplateProvenance;
	immutable useWeakComdat = isExportedSym
		&& (ownerIsTemplate || (spec.isInline && (!isStrictC || cxxAttrs.specialKind != creek.types.CxxSpecialKind.none)));
	if (useWeakComdat)
		mangleOpts.comdatMode = creek.emit_ns.MangleComdatMode.weakComdat;
	if (!creek.emit_ns.applyCxxSymbolMangling(state, metaCtx.finalRootFnId, metaCtx.fnDoirType, metaCtx.nameSlice, metaCtx.fnType, state.currentNamespace, metaCtx.methodRecord, metaCtx.methodQuals, attrs, creek.emit_ns.MangleEntityKind.function_, mangleOpts))
		return false;
	sym.doirSymNameEntity = symNameEnt;
	if (cxxAttrs.specialKind != creek.types.CxxSpecialKind.none && metaCtx.ownerRecord != creek.types.invalidType) {
		immutable spLink = useWeakComdat ? creek.emit_cxx.CxxSpecialLinkage.inlineWeak : creek.emit_cxx.CxxSpecialLinkage.external_;
		if (!creek.emit_cxx.emitItaniumCompanionSpecial(state, metaCtx.finalRootFnId, metaCtx.ownerRecord, metaCtx.fnType, cxxAttrs.specialKind, spLink))
			return false;
	}
	return true;
}

private bool finishDefinedFunctionMetadata(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ref const DefinedFnMetaCtx metaCtx, ref const creek.emit_ns.DeclAttrInfo attrs, ref const creek.emit_cxx.CxxFunctionAttrs cxxAttrs, const(creek.emit_attr.RawAttribute)[] rawAttrs, ref const creek.emit_overload.OverloadSlotPlan ovPlan, creek.emit_state.SymbolEntry* sym) {
	if (!applyFunctionTypeModifiers(state, spec, metaCtx.fnDoirType, rawAttrs, sym.isNoreturn)) return false;
	if (rawAttrs.length > 0) {
		if (!creek.emit_attr.registerFunctionAttrSpec(state, rawAttrs, *sym, metaCtx.finalRootFnId)) return false;
		if (!creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.function_, metaCtx.finalRootFnId))
			return false;
	}
	if (!applyParameterAttributes(state, metaCtx.declNode, metaCtx.finalRootFnId, metaCtx.paramQuals)) return false;
	if (cxxAttrs.isNoexcept && !creek.emit_cxx.emitFunctionFlagMark(state, metaCtx.finalRootFnId, "std.symbols.mark_no_unwind"))
		return false;
	if (!spec.isStatic && !metaCtx.isParamFn && !spec.isComptime && metaCtx.ownerRecord != creek.types.invalidType && !attrs.isStaticMethod) {
		if (!creek.emit_cxx.emitFunctionFlagMark(state, metaCtx.finalRootFnId, "creek.cxx.mark_member"))
			return false;
	}
	if (!applyDefinedFunctionLinkageAndMangling(state, spec, metaCtx, attrs, cxxAttrs, rawAttrs, ovPlan, sym))
		return false;
	if (metaCtx.isParamFn && fp.dynarray.size(attrs.specializationClauses) > 0)
		return creek.emit_ns.emitSpecializationExports(state, metaCtx.finalRootFnId, metaCtx.nameSlice, metaCtx.fnType, state.currentNamespace, metaCtx.methodRecord, metaCtx.methodQuals, attrs);
	return true;
}

private bool registerCustomPanicHandlerFn(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, doir.core.strings.StringId fnDoirId, const(creek.emit_state.SymbolEntry)* sym) {
	if (state.hasCustomPanicHandler)
		return creek.emit_state.failEmit(state, "duplicate `[[creek::panic_handler]]` definition in translation unit");
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	const paramTypes = fp.dynarray.slice(fnInfo.parameters);
	if (creek.types.typeOf(*state.types, fnInfo.inner).kind != creek.types.TypeKind.void_ || paramTypes.length != 1)
		return creek.emit_state.failEmit(state, "`[[creek::panic_handler]]` must have signature `void(const char[])`");
	const pInfo = &creek.types.typeOf(*state.types, paramTypes[0]);
	if (pInfo.kind != creek.types.TypeKind.slice || creek.types.typeOf(*state.types, pInfo.inner).kind != creek.types.TypeKind.char_)
		return creek.emit_state.failEmit(state, "`[[creek::panic_handler]]` parameter must be `const char[]`");
	if (sym !is null && sym.doirDefEntity != ecrs.registry.invalidEntity)
		cast(void) doir.core.builders.addFlags(*state.store, sym.doirDefEntity, doir.core.components.ast.Flags.Export);
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	immutable litName = creek.emit_state.freshName(state, "_c_phsym_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable handlerName = doir.core.strings.intern(*state.strings, "_creek_panic_handler");
	immutable doir.core.strings.StringId[1] usedArgs = [fnDoirId];
	immutable doir.core.strings.StringId[2] symArgs = [fnDoirId, litName];
	if (doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(handlerName)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name"), symArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.mark_used"), usedArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory exporting `[[creek::panic_handler]]`");
	state.hasCustomPanicHandler = true;
	state.customPanicHandlerDoirName = fnDoirId;
	state.customPanicHandlerIsNoreturn = sym !is null && sym.isNoreturn;
	return true;
}

private bool exposeNamespacedFunctionAlias(ref creek.emit_state.EmitState state, const(char)[] nameSlice, doir.core.strings.StringId rootFnId, ref ecrs.registry.EntityId aliasEntityOut) {
	auto nsBlock = creek.emit_state.targetDeclBlock(state);
	immutable leafId = doir.core.strings.intern(*state.strings, nameSlice);
	immutable aliasEnt = doir.core.builders.pushAlias(nsBlock, leafId, rootFnId);
	if (aliasEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, aliasEnt, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory exposing namespaced function alias");
	aliasEntityOut = aliasEnt;
	return true;
}

private bool isTuPrivateSymbol(ref const creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, ref const creek.emit_ns.DeclAttrInfo attrs) {
	if (spec.isStatic) return true;
	if (state.currentNamespace != 0) return false;
	if (state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek) {
		if (!spec.isExport && !state.inExportedScope && nameSlice != "main"
			&& !attrs.hasLinkName && !attrs.isUnmangled)
			return true;
	}
	return false;
}

private bool promoteInlineOnlyFunctionToExternal(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId fnType) @trusted {
	auto existing = findExistingFunctionSymbolForDefaults(state, nameSlice, fnType);
	if (existing is null || !existing.isInlineOnly) return true;
	existing.isInlineOnly = false;
	existing.hasExternalDecl = true;
	if (state.mode != creek.emit_state.EmitMode.objectFile || existing.doirDefEntity == ecrs.registry.invalidEntity)
		return true;
	if (!doir.core.builders.addFlags(*state.store, existing.doirDefEntity, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory exporting promoted inline function");
	const rootText = fp.string.size(existing.rootDoirName) > 0 ? fp.string.slice(existing.rootDoirName) : fp.string.slice(existing.doirName);
	if (rootText != nameSlice && rootText.length > 0) {
		immutable litName = creek.emit_state.freshName(state, "_c_inlsym_");
		immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
		immutable symId = doir.core.strings.intern(*state.strings, rootText);
		immutable nameId = doir.core.strings.intern(*state.strings, nameSlice);
		immutable infer = doir.core.strings.intern(*state.strings, "_");
		immutable doir.core.strings.StringId[2] renameArgs = [symId, litName];
		if (doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(nameId)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name"), renameArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory renaming promoted inline function");
	}
	return true;
}

private bool shouldExportObjectSymbol(ref const creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice) {
	if (spec.isStatic) return false;
	if (state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.strictC23)
		return true;
	if (nameSlice == "main" && state.currentNamespace == 0)
		return true;
	return spec.isExport || state.inExportedScope;
}

private bool markFunctionExportFlag(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, ecrs.registry.EntityId blockEnt, bool isParamFn, bool isInlineOnlyDef = false) {
	immutable isStandaloneMod = state.mode == creek.emit_state.EmitMode.headerModule && fp.string.size(state.modulePrefix) == 0;
	immutable isStrictC = state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.strictC23;
	immutable exported = shouldExportObjectSymbol(state, spec, nameSlice) && !isInlineOnlyDef;
	immutable exportForStandalone = isStandaloneMod && (exported || (isStrictC && spec.isInline));
	if (!isParamFn && ((exported && !spec.isComptime && state.mode == creek.emit_state.EmitMode.objectFile) || exportForStandalone)) {
		if (!doir.core.builders.addFlags(*state.store, blockEnt, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory marking function Export");
	}
	return true;
}

private bool registerTypeConstructorSymbol(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId fnType, ecrs.registry.EntityId fnDefNode, const(creek.emit_attr.RawAttribute)[] rawAttrs) {
	creek.emit_cxx.CxxFunctionAttrs cxxAttrs;
	scope(exit) creek.emit_cxx.freeCxxFunctionAttrs(cxxAttrs);
	if (rawAttrs.length > 0 && !creek.emit_cxx.extractCxxFunctionAttrs(state, rawAttrs, cxxAttrs))
		return false;
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory registering `constexpr type` constructor");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = fnType;
	entry.kind = creek.emit_state.SymbolKind.typeConstructor;
	entry.ownerNamespace = state.currentNamespace;
	entry.templateNode = fnDefNode;
	entry.templateCstRoot = state.cstRoot;
	entry.isCxxTemplateFn = cxxAttrs.isTemplate;
	if (cxxAttrs.isTemplate && fp.string.size(cxxAttrs.templateName) > 0) {
		const aliasCopy = fp.string.clone(fp.string.slice(cxxAttrs.templateName));
		if (!aliasCopy.isNull) entry.cxxTemplateAlias = cast(fp.string.String) aliasCopy.get;
	}
	entry.isDefined = true;
	entry.doirMaterialized = true;
	auto sym = creek.emit_state.registerSymbol(state, entry);
	if (sym is null) return false;
	if (rawAttrs.length > 0 && !creek.emit_attr.registerFunctionAttrSpec(state, rawAttrs, *sym, doir.core.strings.unnamed))
		return false;
	return true;
}

private struct DefinedFuncReg {
	const(char)[] nameSlice;
	const(char)[] doirNameSlice;
	const(char)[] rootNameSlice;
	creek.types.TypeId fnType;
	creek.types.TypeId methodRecord;
	creek.types.PointerQualifiers methodQuals;
	ecrs.registry.EntityId defEntity;
	ecrs.registry.EntityId aliasEntity;
	creek.types.CxxSpecialKind cxxSpecialKind = creek.types.CxxSpecialKind.none;
	bool isCxxVirtual = false;
	int cxxVirtualSlot = -1;
	bool isCxxNoexcept = false;
	bool isNoreturn = false;
	bool isNodiscard = false;
	bool isDeprecated = false;
	bool isInlineOnly = false;
	bool hasExternalDecl = false;
	uint defaultSetIndex = 0;
}

private creek.emit_state.SymbolEntry* registerDefinedFunctionSymbol(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ref const DefinedFuncReg reg, ref const creek.emit_ns.DeclAttrInfo attrs, ref const creek.emit_overload.OverloadSlotPlan ovPlan) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(reg.nameSlice);
	const doirCopy = fp.string.clone(reg.doirNameSlice);
	const rootCopy = fp.string.clone(reg.rootNameSlice);
	if (nameCopy.isNull || doirCopy.isNull || rootCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		if (!rootCopy.isNull) { auto owned = cast(fp.string.String) rootCopy.get; fp.string.free(owned); }
		cast(void) creek.emit_state.failEmit(state, "out of memory registering function symbol");
		return null;
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) doirCopy.get;
	entry.rootDoirName = cast(fp.string.String) rootCopy.get;
	entry.typeId = reg.fnType;
	entry.kind = creek.emit_state.SymbolKind.functionDecl;
	entry.isStatic = spec.isStatic;
	entry.isStaticMethod = attrs.isStaticMethod;
	entry.ownerNamespace = state.currentNamespace;
	entry.methodRecordType = reg.methodRecord;
	entry.methodQuals = reg.methodQuals;
	entry.methodRefKind = extractFirstParamRefKind(*state.types, reg.fnType);
	entry.cxxSpecialKind = reg.cxxSpecialKind;
	entry.isCxxVirtual = reg.isCxxVirtual;
	entry.cxxVirtualSlot = reg.cxxVirtualSlot;
	entry.isCxxNoexcept = reg.isCxxNoexcept;
	entry.isNoreturn = reg.isNoreturn;
	entry.isNodiscard = reg.isNodiscard;
	entry.isDeprecated = reg.isDeprecated;
	entry.isInlineOnly = reg.isInlineOnly;
	entry.hasExternalDecl = reg.hasExternalDecl;
	entry.isUnmangled = attrs.isUnmangled;
	entry.hasCustomLinkName = attrs.hasLinkName;
	entry.isLvalueReturn = attrs.isLvalueReturn;
	entry.isConversionOp = reg.nameSlice == "operator@conv";
	entry.defaultSetIndex = reg.defaultSetIndex;
	entry.doirDefEntity = reg.defEntity;
	entry.doirAliasEntity = reg.aliasEntity;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	if (ovPlan.isOverloaded)
		return creek.emit_overload.finalizeOverloadMember(state, ovPlan, entry);
	return creek.emit_state.registerSymbol(state, entry);
}

private bool hasAnyParamDefault(const(creek.types.ParamDefaultInfo)[] defaults) @safe {
	foreach (ref defInfo; defaults)
		if (defInfo.hasDefault) return true;
	return false;
}

private creek.emit_state.SymbolEntry* findExistingFunctionSymbolForDefaults(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId fnType) {
	creek.emit_state.SymbolEntry* existing = null;
	if (creek.emit_state.isNamespaceDeclScope(state)) {
		if (state.currentNamespace < fp.dynarray.size(state.namespaces)) {
			auto list = &state.namespaces[state.currentNamespace].symbols;
			foreach (i, ref sym; fp.dynarray.slice(*list)) {
				if (fp.string.slice(sym.name) == nameSlice) { existing = &(*list)[i]; break; }
			}
		}
	} else if (fp.dynarray.size(state.scopes) > 0) {
		auto frame = &state.scopes[fp.dynarray.size(state.scopes) - 1];
		foreach (i, ref sym; fp.dynarray.slice(frame.symbols)) {
			if (fp.string.slice(sym.name) == nameSlice) { existing = &frame.symbols[i]; break; }
		}
	}
	if (existing is null) return null;
	if (existing.kind == creek.emit_state.SymbolKind.overloadSet && existing.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
		auto ovSet = &state.overloadSets[existing.overloadSetIndex];
		foreach (i, ref mem; fp.dynarray.slice(ovSet.members)) {
			if (creek.emit_overload.sameOverloadSignature(*state.types, mem.typeId, fnType))
				return &ovSet.members[i];
		}
		return null;
	}
	if ((existing.kind == creek.emit_state.SymbolKind.functionDecl || existing.kind == creek.emit_state.SymbolKind.templateFunction)
		&& creek.emit_overload.sameOverloadSignature(*state.types, existing.typeId, fnType))
		return existing;
	return null;
}

private bool mergeDefaultsIntoExistingFunction(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId fnType, const(creek.types.ParamDefaultInfo)[] paramDefaults) {
	if (!hasAnyParamDefault(paramDefaults)) return true;
	if (!validateParamDefaultsConstexpr(state, fnType, paramDefaults)) return false;
	auto existing = findExistingFunctionSymbolForDefaults(state, nameSlice, fnType);
	if (existing is null) return true;
	return creek.emit_state.mergeParamDefaultSet(state, existing.defaultSetIndex, paramDefaults, existing.defaultSetIndex);
}

private bool resolveAndValidateDefinedParamDefaults(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId fnType, const(creek.types.ParamDefaultInfo)[] paramDefaults, ref uint mergedIdxOut) {
	if (hasAnyParamDefault(paramDefaults) && !validateParamDefaultsConstexpr(state, fnType, paramDefaults))
		return false;
	const existing = findExistingFunctionSymbolForDefaults(state, nameSlice, fnType);
	immutable existingIdx = existing !is null ? existing.defaultSetIndex : 0;
	return creek.emit_state.mergeParamDefaultSet(state, existingIdx, paramDefaults, mergedIdxOut);
}

private bool validateAndRegisterParamDefaults(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(creek.types.ParamDefaultInfo)[] paramDefaults, ref uint idxOut) {
	idxOut = 0;
	if (!hasAnyParamDefault(paramDefaults)) return true;
	if (!validateParamDefaultsConstexpr(state, fnType, paramDefaults)) return false;
	idxOut = creek.emit_state.registerParamDefaultSet(state, paramDefaults);
	return true;
}

private bool validateParamDefaultsConstexpr(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(creek.types.ParamDefaultInfo)[] paramDefaults) @trusted {
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	immutable pCount = fp.dynarray.size(fnInfo.parameters);
	foreach (i, ref defInfo; paramDefaults) {
		if (!defInfo.hasDefault || i >= pCount) continue;
		immutable savedRoot = state.cstRoot;
		if (defInfo.cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defInfo.cstRoot;
		scope(exit) state.cstRoot = savedRoot;
		immutable paramType = fnInfo.parameters[i];
		if (creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_) {
			if (creek.emit_comptime.resolveTypeExpression(state, defInfo.initNode, 0) == creek.types.invalidType)
				return creek.emit_state.failEmit(state, "default type argument must resolve at compile time");
			continue;
		}
		if (!isConstexprDefaultExpr(state, defInfo.initNode, 0))
			return creek.emit_state.failEmit(state, "default function argument must be a compile-time `constexpr` expression");
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking that a default parameter initializer references only compile-time constants/constexpr functions
private bool isConstexprDefaultExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.constant || rule == rules.integerConstant || rule == rules.floatingConstant
		|| rule == rules.characterConstant || rule == rules.predefinedConstant || rule == rules.stringLiterals
		|| rule == rules.stringLiteral || rule == rules.typeName || rule == rules.typeArgument
		|| rule == rules.designation || rule == rules.designator)
		return true;
	if (rule == rules.qualifiedIdentifier) {
		const name = creek.emit_types.extractIdentifierText(state, node);
		if (name == "nullptr" || name == "true" || name == "false") return true;
		const sym = creek.emit_state.lookupSymbol(state, name);
		if (sym is null) return true;
		if (sym.kind == creek.emit_state.SymbolKind.enumConstant || sym.kind == creek.emit_state.SymbolKind.comptimeConstant
			|| sym.kind == creek.emit_state.SymbolKind.comptimeParam || sym.kind == creek.emit_state.SymbolKind.taggedVariantCtor
			|| sym.kind == creek.emit_state.SymbolKind.doirSymbol
			|| sym.hasConstexprValue || sym.isConstexprObject)
			return true;
		if (sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.templateFunction
			|| sym.kind == creek.emit_state.SymbolKind.overloadSet)
			return true;
		return false;
	}
	if (rule == rules.postfixExpression) {
		const children = parse.cst.childrenOf(*state.store, node);
		if (children.length >= 2) {
			const calleeText = creek.emit_types.extractIdentifierText(state, children[0]);
			const firstSuf = creek.emit_types.cstTrimmedText(state, children[1]);
			if (calleeText.length > 0 && firstSuf.length > 0 && firstSuf[0] == '(') {
				const sym = creek.emit_state.lookupSymbol(state, calleeText);
				if (sym !is null && sym.kind == creek.emit_state.SymbolKind.functionDecl
					&& creek.types.typeOf(*state.types, sym.typeId).fnStage == creek.types.FunctionStage.neverComptime)
					return false;
			}
		}
	}
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (!isConstexprDefaultExpr(state, child, depth + 1)) return false;
	}
	return true;
}

private bool attachDoirFunctionParamDefaults(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, uint defaultSetIndex) @trusted {
	immutable fnEntity = creek.types.typeOf(*state.types, fnType).doirBlock;
	if (fnEntity == ecrs.registry.invalidEntity) return true;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*state.store, fnEntity);
	if (inputs is null) return true;
	const doirParams = fp.dynarray.slice(inputs.related);
	const defSet = creek.emit_state.getParamDefaultSet(state, defaultSetIndex);
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	immutable pCount = fp.dynarray.size(fnInfo.parameters);
	if (doirParams.length != pCount) return true;
	foreach (i; 0 .. pCount) {
		if (i >= defSet.length || !defSet[i].hasDefault) continue;
		immutable paramType = fnInfo.parameters[i];
		immutable pKind = creek.types.typeOf(*state.types, paramType).kind;
		if (!creek.types.isIntegerKind(pKind) && !creek.types.isFloatKind(pKind) && pKind != creek.types.TypeKind.comptimeString)
			continue;
		immutable savedRoot = state.cstRoot;
		if (defSet[i].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[i].cstRoot;
		scope(exit) state.cstRoot = savedRoot;
		auto folded = creek.emit_types.evaluateConstantExpr(state, defSet[i].initNode, 0);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind == creek.emit_types.ConstantKind.integer && creek.types.isIntegerKind(pKind)) {
			immutable isNeg = !folded.isUnsigned && folded.signedValue < 0 && creek.types.isSignedKind(pKind);
			immutable mag = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
			immutable cv = isNeg ? doir.core.components.ast.negativeIntegerConstant(mag) : doir.core.components.ast.integerConstant(mag);
			cast(void) doir.core.builders.setDefault(*state.store, doirParams[i], cv);
		} else if (folded.kind == creek.emit_types.ConstantKind.floating && creek.types.isFloatKind(pKind)) {
			cast(void) doir.core.builders.setDefault(*state.store, doirParams[i], doir.core.components.ast.floatConstant(folded.floatValue));
		} else if (folded.kind == creek.emit_types.ConstantKind.stringBytes && pKind == creek.types.TypeKind.comptimeString) {
			immutable sid = doir.core.strings.intern(*state.strings, fp.string.slice(folded.textValue));
			cast(void) doir.core.builders.setDefault(*state.store, doirParams[i], doir.core.components.ast.bytesConstant(sid));
		}
	}
	return true;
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

private bool applyParameterAttributes(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, doir.core.strings.StringId rootFnId, ParamQualSlice paramQuals = null) @trusted {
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
		immutable isRestrict = index < paramQuals.length
			&& (cast(ubyte) paramQuals[index] & cast(ubyte) creek.types.PointerQualifiers.restrict_) != 0;
		if (fp.dynarray.size(paramAttrs) == 0 && !isRestrict) continue;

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
		if (isRestrict) {
			immutable doir.core.strings.StringId[1] naArgs = [paramEnt];
			if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, entType, doir.core.strings.intern(*state.strings, "creek.symbols.mark_noalias"), naArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory marking `restrict` parameter noalias");
		}
		if (fp.dynarray.size(paramAttrs) > 0
			&& !creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(paramAttrs), creek.types.AttrTarget.param, paramEnt, creek.emit_attr.AttrTargetForm.entityValue))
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

/// Captured environment context supplied by `creek.emit_lambda` when lowering or return-deducing a lambda `operator()` body (`CK-Lambda`, `CK-LambdaEscape`).
struct LambdaBodyContext {
	creek.types.TypeId envType = creek.types.invalidType; /// Synthesized closure aggregate `TypeId`.
	const(creek.emit_state.LambdaCaptureDesc)[] captures; /// Ordered capture descriptors matching the fields of `envType`.
	const(char)[] selfName; /// Optional internal self-name for recursive lambdas (`[] Ret self(...)`), empty if unnamed.
	bool isMutable = false; /// True when the lambda's `operator()` takes mutable `Env *` (`false` for `const Env *`).
}

/// Deduces the concrete return `TypeId` of a lambda body using a sandboxed Pass-1 lowering with lambda frame isolation (`CK-Lambda`, `CK-LambdaEscape`).
///
/// Params:
///   state = Emitter state.
///   fnType = Probe function signature `(Env *, Params...) -> void`.
///   paramNames = Parameter names parallel to `fnType.parameters` (slot 0 empty for `_p0`).
///   paramIsConst = Parameter constness flags parallel to `fnType.parameters`.
///   bodyNode = `lambda_body` CST entity.
///   lambdaCtx = Captured environment and self-name descriptor.
///
/// Returns: Deduced return `TypeId` (`void_` when no value returns exist), or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// LambdaBodyContext ctx;
/// assert(deduceLambdaReturnType(state, creek.types.invalidType, null, null, ecrs.registry.invalidEntity, ctx) == creek.types.invalidType);
/// ---
creek.types.TypeId deduceLambdaReturnType(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, const(bool)[] paramIsConst, ecrs.registry.EntityId bodyNode, ref const LambdaBodyContext lambdaCtx) @trusted {
	if (state.store is null || fnType == creek.types.invalidType || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	auto probeBlock = doir.core.builders.createRoot(*state.store);
	if (probeBlock.block == ecrs.registry.invalidEntity) return creek.types.invalidType;

	immutable savedRootLen = fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*state.store, state.rootBlock.block).related);
	immutable externMark = creek.emit_state.ExternMark(fp.dynarray.size(state.materializedExterns), state.hasLibcHandle);
	immutable savedSpecLen = fp.dynarray.size(state.templateFnInstances);
	immutable savedDeducing = state.deducingReturnType;
	immutable savedDeduced = state.deducedReturnType;
	immutable savedSawVal = state.sawValueReturn;
	immutable savedSawVoid = state.sawVoidReturn;
	state.deducingReturnType = true;
	state.deducedReturnType = creek.types.invalidType;
	state.sawValueReturn = false;
	state.sawVoidReturn = false;

	immutable ok = emitLambdaFunctionBody(state, probeBlock, fnType, paramNames, paramIsConst, bodyNode, lambdaCtx);
	immutable deduced = state.deducedReturnType;
	immutable sawVal = state.sawValueReturn;

	state.deducingReturnType = savedDeducing;
	state.deducedReturnType = savedDeduced;
	state.sawValueReturn = savedSawVal;
	state.sawVoidReturn = savedSawVoid;

	if (auto rootComp = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*state.store, state.rootBlock.block)) {
		while (fp.dynarray.size(rootComp.related) > savedRootLen)
			fp.dynarray.removeAt(rootComp.related, fp.dynarray.size(rootComp.related) - 1);
	}
	creek.emit_state.forgetRootExternsSince(state, externMark);
	while (fp.dynarray.size(state.templateFnInstances) > savedSpecLen) {
		immutable lastIdx = fp.dynarray.size(state.templateFnInstances) - 1;
		fp.string.free(state.templateFnInstances[lastIdx].specKey);
		fp.string.free(state.templateFnInstances[lastIdx].doirName);
		fp.dynarray.removeAt(state.templateFnInstances, lastIdx);
	}
	cast(void) ecrs.context.removeEntity(*state.store, probeBlock.block);
	if (!ok) return creek.types.invalidType;
	return sawVal ? deduced : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

/// Lowers a lambda `operator()` body inside an isolated function frame (`CK-Lambda`, `CK-LambdaEscape`).
///
/// Params:
///   state = Emitter state.
///   fnBlock = Target DOIR `operator()` block builder.
///   fnType = Concrete `operator()` function signature `(Env *, Params...) -> Ret`.
///   paramNames = Parameter names parallel to `fnType.parameters` (slot 0 empty for `_p0`).
///   paramIsConst = Parameter constness flags parallel to `fnType.parameters`.
///   bodyNode = `lambda_body` CST entity.
///   lambdaCtx = Captured environment and self-name descriptor.
///
/// Returns: True on success, or false on lowering error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.builders;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// doir.core.builders.BlockBuilder blk;
/// LambdaBodyContext ctx;
/// assert(!emitLambdaFunctionBody(state, blk, creek.types.invalidType, null, null, ecrs.registry.invalidEntity, ctx));
/// ---
bool emitLambdaFunctionBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder fnBlock, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, const(bool)[] paramIsConst, ecrs.registry.EntityId bodyNode, ref const LambdaBodyContext lambdaCtx) @trusted {
	if (state.store is null || fnType == creek.types.invalidType || bodyNode == ecrs.registry.invalidEntity)
		return false;

	SavedLambdaFrame saved;
	if (!enterLambdaIsolatedFrame(state, lambdaCtx, saved))
		return false;
	scope(exit) leaveLambdaIsolatedFrame(state, saved);
	return emitFunctionBody(state, fnBlock, fnType, paramNames, paramIsConst, null, false, bodyNode, &lambdaCtx);
}

private struct SavedLambdaFrame {
	fp.dynarray.DynamicArray!(creek.emit_state.LoopTargets) loopStack;
	fp.dynarray.DynamicArray!(creek.emit_state.SwitchFrame) switchStack;
	size_t lambdaScopeFloor = 0;
	uint activeDeferId = 0;
	size_t deferLoopFloor = 0;
	bool inLambda = false;
}

private bool enterLambdaIsolatedFrame(ref creek.emit_state.EmitState state, ref const LambdaBodyContext lambdaCtx, ref SavedLambdaFrame savedOut) {
	savedOut.loopStack = state.loopStack;
	savedOut.switchStack = state.switchStack;
	savedOut.lambdaScopeFloor = state.lambdaScopeFloor;
	savedOut.activeDeferId = state.activeDeferId;
	savedOut.deferLoopFloor = state.deferLoopFloor;
	savedOut.inLambda = state.inLambda;

	state.loopStack = typeof(state.loopStack).init;
	state.switchStack = typeof(state.switchStack).init;
	state.lambdaScopeFloor = fp.dynarray.size(state.scopes);
	state.activeDeferId = 0;
	state.deferLoopFloor = 0;
	state.inLambda = true;

	if (!creek.emit_state.pushScope(state)) {
		leaveLambdaIsolatedFrame(state, savedOut);
		return false;
	}
	return true;
}

private void leaveLambdaIsolatedFrame(ref creek.emit_state.EmitState state, ref SavedLambdaFrame saved) {
	while (fp.dynarray.size(state.scopes) > state.lambdaScopeFloor)
		creek.emit_state.popScope(state);
	fp.dynarray.free(state.loopStack);
	fp.dynarray.free(state.switchStack);
	state.loopStack = saved.loopStack;
	state.switchStack = saved.switchStack;
	state.lambdaScopeFloor = saved.lambdaScopeFloor;
	state.activeDeferId = saved.activeDeferId;
	state.deferLoopFloor = saved.deferLoopFloor;
	state.inLambda = saved.inLambda;
}

private creek.emit_state.EnclosingFnInfo swapEnclosingFnInfo(ref creek.emit_state.EmitState state, const(char)[] cName, creek.types.TypeId fnType, size_t ownerNs, creek.types.TypeId methodRecord, creek.types.PointerQualifiers methodQuals, bool isInline, bool isStatic, bool isUnmangled) {
	creek.emit_state.EnclosingFnInfo previous = state.enclosingFn;
	creek.emit_state.EnclosingFnInfo next;
	const copy = fp.string.clone(cName);
	if (!copy.isNull) next.cName = cast(fp.string.String) copy.get;
	next.fnType = fnType;
	next.ownerNamespace = ownerNs;
	next.methodRecord = methodRecord;
	next.selfQuals = methodQuals;
	next.isInline = isInline;
	next.isStatic = isStatic;
	next.isUnmangled = isUnmangled;
	state.enclosingFn = next;
	return previous;
}

private void restoreEnclosingFnInfo(ref creek.emit_state.EmitState state, ref creek.emit_state.EnclosingFnInfo previous) {
	fp.string.free(state.enclosingFn.cName);
	state.enclosingFn = previous;
	previous = creek.emit_state.EnclosingFnInfo.init;
}

private bool bindLambdaBodySymbols(ref creek.emit_state.EmitState state, ref const LambdaBodyContext lambdaCtx) {
	immutable selfParamId = doir.core.strings.intern(*state.strings, "_p0");
	foreach (ref cap; lambdaCtx.captures) {
		creek.emit_state.SymbolEntry capSym;
		const nameCopy = fp.string.clone(fp.string.slice(cap.name));
		if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory binding lambda capture");
		capSym.name = cast(fp.string.String) nameCopy.get;
		capSym.typeId = cap.valueType;
		capSym.kind = creek.emit_state.SymbolKind.localSlot;
		capSym.isLambdaCapture = true;
		capSym.isRefCapture = cap.isRef;
		capSym.captureFieldIndex = cap.fieldIndex;
		capSym.captureRecordType = lambdaCtx.envType;
		capSym.captureSelfName = selfParamId;
		capSym.isConst = cap.isConst;
		capSym.doirMaterialized = true;
		if (creek.emit_state.registerSymbol(state, capSym) is null) return false;
	}
	if (lambdaCtx.selfName.length > 0) {
		creek.emit_state.SymbolEntry selfSym;
		const nameCopy = fp.string.clone(lambdaCtx.selfName);
		const doirCopy = fp.string.clone("_p0");
		if (nameCopy.isNull || doirCopy.isNull) {
			if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
			if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
			return creek.emit_state.failEmit(state, "out of memory binding lambda self name");
		}
		selfSym.name = cast(fp.string.String) nameCopy.get;
		selfSym.doirName = cast(fp.string.String) doirCopy.get;
		selfSym.typeId = lambdaCtx.envType;
		selfSym.kind = creek.emit_state.SymbolKind.localSlot;
		selfSym.isConst = !lambdaCtx.isMutable;
		selfSym.doirMaterialized = true;
		if (creek.emit_state.registerSymbol(state, selfSym) is null) return false;
	}
	return true;
}

/// Lowers `bodyNode` (`block_expression`) into `fnBlock` for concrete `templateFunction` specializations (`CK-AutoFn`).
///
/// Params:
///   state = Emitter state.
///   fnBlock = Target concrete DOIR function block builder.
///   fnType = Concrete function signature.
///   paramNames = Runtime parameter names parallel to `fnType.parameters`.
///   paramIsConst = Parameter body-constness flags parallel to `fnType.parameters`.
///   bodyNode = `block_expression` CST entity.
///
/// Returns: True on success, or false on lowering error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.builders;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// doir.core.builders.BlockBuilder blk;
/// assert(!emitSpecializedFunctionBody(state, blk, creek.types.invalidType, null, null, ecrs.registry.invalidEntity));
/// ---
bool emitSpecializedFunctionBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder fnBlock, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, const(bool)[] paramIsConst, ecrs.registry.EntityId bodyNode) @trusted {
	if (state.store is null || fnType == creek.types.invalidType || bodyNode == ecrs.registry.invalidEntity)
		return false;
	return emitFunctionBody(state, fnBlock, fnType, paramNames, paramIsConst, null, false, bodyNode);
}

private bool recordDeducedReturnType(ref creek.emit_state.EmitState state, creek.types.TypeId valueType, bool isVoidReturn) {
	if (isVoidReturn) {
		if (state.sawValueReturn)
			return creek.emit_state.failEmit(state, "conflicting `void` and value returns in `auto` function");
		state.sawVoidReturn = true;
		state.blockTerminated = true;
		return true;
	}
	if (state.sawVoidReturn)
		return creek.emit_state.failEmit(state, "conflicting `void` and value returns in `auto` function");
	immutable decayed = creek.emit_types.decayType(*state.types, valueType);
	if (decayed == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "cannot deduce return type in `auto` function");
	if (state.deducedReturnType == creek.types.invalidType) {
		state.deducedReturnType = decayed;
	} else {
		immutable unified = creek.emit_types.unifyBranchTypes(*state.types, state.deducedReturnType, decayed);
		if (unified == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "incompatible return types in `auto` function");
		state.deducedReturnType = unified;
	}
	state.sawValueReturn = true;
	state.blockTerminated = true;
	return true;
}

private bool hasActiveAttrDecl(ref const creek.emit_state.EmitState state, const(creek.emit_attr.RawAttribute)[] rawAttrs) {
	foreach (ref item; rawAttrs) {
		fp.string.String normLeaf;
		scope(exit) fp.string.free(normLeaf);
		if (creek.emit_cxx.normalizeBuiltinCreekAttr(state, fp.string.slice(item.token), normLeaf) && fp.string.slice(normLeaf) == "attribute")
			return true;
	}
	return false;
}

private creek.types.TypeId applyConstexprFnStage(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, bool isConstexpr, ref const creek.emit_ns.DeclAttrInfo attrs, const(creek.emit_attr.RawAttribute)[] rawAttrs) {
	if (fnType == creek.types.invalidType || creek.types.typeOf(*state.types, fnType).kind != creek.types.TypeKind.function_)
		return fnType;
	if (attrs.isComptimeOnly)
		return creek.types.withFunctionStage(*state.types, fnType, creek.types.FunctionStage.alwaysComptime);
	if (isConstexpr) {
		const fnInfo = &creek.types.typeOf(*state.types, fnType);
		immutable takesDoirMeta = fp.dynarray.size(fnInfo.parameters) > 0
			&& creek.types.typeOf(*state.types, fnInfo.parameters[0]).kind == creek.types.TypeKind.doirType;
		if (takesDoirMeta || hasActiveAttrDecl(state, rawAttrs))
			return creek.types.withFunctionStage(*state.types, fnType, creek.types.FunctionStage.alwaysComptime);
		return creek.types.withFunctionStage(*state.types, fnType, creek.types.FunctionStage.dual, creek.types.ZeroParamStage.preserveDual);
	}
	if (!creek.types.hasRuntimeParameters(*state.types, fnType)
		&& creek.types.typeOf(*state.types, fnType).fnStage == creek.types.FunctionStage.dual)
		return creek.types.withFunctionStage(*state.types, fnType, creek.types.FunctionStage.neverComptime);
	return fnType;
}

private bool shouldEmitAsComptimeDecl(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, creek.types.TypeId fullType, ecrs.registry.EntityId initNode) @trusted {
	if (!spec.isComptime) return false;
	if (fullType != creek.types.invalidType) {
		immutable kind = creek.types.typeOf(*state.types, fullType).kind;
		if (kind == creek.types.TypeKind.function_ || kind == creek.types.TypeKind.record || kind == creek.types.TypeKind.array || kind == creek.types.TypeKind.slice)
			return false;
	}
	if (initNode != ecrs.registry.invalidEntity && creek.emit_types.findDirectChild(state, initNode, state.grammar.rules.bracedInitializer) != ecrs.registry.invalidEntity)
		return false;
	if (spec.isAuto && !spec.hasTypeSpec && initNode != ecrs.registry.invalidEntity) {
		immutable inferred = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode));
		if (inferred != creek.types.invalidType) {
			immutable ikind = creek.types.typeOf(*state.types, inferred).kind;
			if (ikind == creek.types.TypeKind.record || ikind == creek.types.TypeKind.array || ikind == creek.types.TypeKind.slice)
				return false;
		}
	}
	return true;
}

private struct SavedGotoContext {
	fp.dynarray.DynamicArray!(creek.emit_state.NamedLabel) labels;
	fp.dynarray.DynamicArray!(creek.emit_state.PendingGoto) pending;
	fp.dynarray.DynamicArray!(creek.emit_state.TrackedRaiiLocal) raiiLocals;
}

private void swapGotoContext(ref creek.emit_state.EmitState state, ref SavedGotoContext saved) {
	SavedGotoContext previous;
	previous.labels = state.gotoLabels;
	previous.pending = state.pendingGotos;
	previous.raiiLocals = state.raiiLocals;
	state.gotoLabels = saved.labels;
	state.pendingGotos = saved.pending;
	state.raiiLocals = saved.raiiLocals;
	saved = previous;
}

private struct SavedFnContext {
	ecrs.registry.EntityId blockId = ecrs.registry.invalidEntity;
	bool inFunction = false;
	bool inTypeBody = false;
	bool inParameterizedFn = false;
	bool inComptimeExpr = false;
	bool emitPureComptime = false;
	size_t comptimeScopeFloor = 0;
	creek.types.TypeId currentReturnType = creek.types.invalidType;
	bool blockTerminated = false;
	size_t currentFuncDepth = 0;
	doir.core.strings.StringId errDeferFailedSlot = doir.core.strings.unnamed;
	doir.core.strings.StringId errDeferErrSlot = doir.core.strings.unnamed;
	creek.types.TypeId errDeferErrType = creek.types.invalidType;
	size_t funcBodyScopeDepth = 0;
	size_t paramScopeDepth = fp.pointer.notFound;
	bool allowDivergingOr = false;
	SavedGotoContext gotos;
}

private void saveFnContext(ref creek.emit_state.EmitState state, ref SavedFnContext saved) {
	saved.blockId = state.activeBlock.block;
	saved.inFunction = state.inFunction;
	saved.inTypeBody = state.inTypeBody;
	saved.inParameterizedFn = state.inParameterizedFn;
	saved.inComptimeExpr = state.inComptimeExpr;
	saved.emitPureComptime = state.emitPureComptime;
	saved.comptimeScopeFloor = state.comptimeScopeFloor;
	saved.currentReturnType = state.currentReturnType;
	saved.blockTerminated = state.blockTerminated;
	saved.currentFuncDepth = state.currentFuncDepth;
	saved.errDeferFailedSlot = state.errDeferFailedSlot;
	saved.errDeferErrSlot = state.errDeferErrSlot;
	saved.errDeferErrType = state.errDeferErrType;
	saved.funcBodyScopeDepth = state.funcBodyScopeDepth;
	saved.paramScopeDepth = state.paramScopeDepth;
	saved.allowDivergingOr = state.allowDivergingOr;
	swapGotoContext(state, saved.gotos);
}

private void restoreFnContext(ref creek.emit_state.EmitState state, ref SavedFnContext saved) {
	creek.emit_cxx.popRaiiLocalsAtDepth(state, 0);
	creek.emit_state.clearGotoLabels(state);
	swapGotoContext(state, saved.gotos);
	fp.dynarray.free(saved.gotos.labels);
	fp.dynarray.free(saved.gotos.pending);
	fp.dynarray.free(saved.gotos.raiiLocals);
	state.activeBlock.block = saved.blockId;
	state.inFunction = saved.inFunction;
	state.inTypeBody = saved.inTypeBody;
	state.inParameterizedFn = saved.inParameterizedFn;
	state.inComptimeExpr = saved.inComptimeExpr;
	state.emitPureComptime = saved.emitPureComptime;
	state.comptimeScopeFloor = saved.comptimeScopeFloor;
	state.currentReturnType = saved.currentReturnType;
	state.blockTerminated = saved.blockTerminated;
	state.currentFuncDepth = saved.currentFuncDepth;
	state.errDeferFailedSlot = saved.errDeferFailedSlot;
	state.errDeferErrSlot = saved.errDeferErrSlot;
	state.errDeferErrType = saved.errDeferErrType;
	state.funcBodyScopeDepth = saved.funcBodyScopeDepth;
	state.paramScopeDepth = saved.paramScopeDepth;
	state.allowDivergingOr = saved.allowDivergingOr;
}

private struct SuggestConstCtx {
	bool active = false;
	creek.types.TypeId ownerRecord = creek.types.invalidType;
	const(char)[] fnName;
	ecrs.registry.EntityId declNode = ecrs.registry.invalidEntity;
}

private bool emitFunctionBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder fnBlock, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, const(bool)[] paramIsConst, ParamQualSlice paramQuals, bool isMain, ecrs.registry.EntityId bodyNode, const(LambdaBodyContext)* lambdaCtx = null, const(SuggestConstCtx)* suggestCtx = null) @trusted {
	SavedFnContext saved;
	saveFnContext(state, saved);
	scope(exit) restoreFnContext(state, saved);

	state.activeBlock = fnBlock;
	state.inFunction = true;
	state.inTypeBody = false;
	state.errDeferFailedSlot = doir.core.strings.unnamed;
	state.errDeferErrSlot = doir.core.strings.unnamed;
	state.errDeferErrType = creek.types.invalidType;
	state.allowDivergingOr = false;
	state.currentFuncDepth = saved.currentFuncDepth + 1;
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
	immutable fnScopeDepth = fp.dynarray.size(state.scopes);
	state.funcBodyScopeDepth = fnScopeDepth + 1;
	state.paramScopeDepth = fnScopeDepth - 1;
	scope(exit) {
		creek.emit_cxx.popRaiiLocalsAtDepth(state, fnScopeDepth);
		creek.emit_state.popScope(state);
	}

	if (isParamFn && !creek.emit_comptime.emitParameterizedFnPrelude(state, fnType, paramNames))
		return false;
	if (!spillFunctionParameters(state, fnType, paramNames, paramIsConst, paramQuals, suggestCtx)) return false;
	if (lambdaCtx !is null && !bindLambdaBodySymbols(state, *lambdaCtx))
		return false;
	if (!state.deducingReturnType && !initErrorDeferSlotsIfNeeded(state, bodyNode))
		return false;

	if (!emitFunctionBodyNode(state, bodyNode)) return false;
	if (!creek.emit_state.validateFunctionGotos(state)) return false;
	if (!state.deducingReturnType && suggestCtx !is null && suggestCtx.active)
		emitSuggestConstWarnings(state, *suggestCtx);
	if (!state.blockTerminated && !state.deducingReturnType) {
		creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, fnScopeDepth, creek.emit_cxx.RaiiExitKind.normal);
		return emitImplicitFunctionReturn(state, isMain);
	}
	return true;
}

private bool isParamMaybeUnused(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t paramIndex) @trusted {
	if (declNode == ecrs.registry.invalidEntity) return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) paramNodes;
	scope(exit) fp.dynarray.free(paramNodes);
	collectFunctionParamDecls(state, declNode, paramNodes);
	if (paramIndex >= fp.dynarray.size(paramNodes)) return false;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) paramAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(paramAttrs);
	collectOneParamAttrs(state, paramNodes[paramIndex], paramAttrs);
	return creek.emit_attr.hasMaybeUnusedAttr(fp.dynarray.slice(paramAttrs));
}

private void emitSuggestConstWarnings(ref creek.emit_state.EmitState state, ref const SuggestConstCtx context) {
	if (state.paramScopeDepth >= fp.dynarray.size(state.scopes)) return;
	const recName = (context.ownerRecord != creek.types.invalidType && fp.string.size(creek.types.typeOf(*state.types, context.ownerRecord).tagName) > 0)
		? fp.string.slice(creek.types.typeOf(*state.types, context.ownerRecord).tagName)
		: "Self";
	foreach (ref sym; fp.dynarray.slice(state.scopes[state.paramScopeDepth].symbols)) {
		if (!sym.isMemberParam || sym.pointeeMutated || sym.isMaybeUnused) continue;
		fp.string.String warningMessage;
		scope(exit) fp.string.free(warningMessage);
		cast(void) fp.string.append(warningMessage, "non-const member `", recName, "::", context.fnName, "` never mutates receiver `", fp.string.slice(sym.name), "`; consider `const Self *` [-Wsuggest-const]");
		creek.emit_state.emitWarning(state, fp.string.slice(warningMessage));
	}
}

private bool spillFunctionParameters(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, const(bool)[] paramIsConst, ParamQualSlice paramQuals, const(SuggestConstCtx)* suggestCtx = null) {
	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnType).parameters);
	bool seenFirstRuntime = false;
	foreach (index; 0 .. paramCount) {
		immutable stage = index < fp.dynarray.size(creek.types.typeOf(*state.types, fnType).paramStages)
			? creek.types.typeOf(*state.types, fnType).paramStages[index]
			: creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		immutable isFirstRuntime = !seenFirstRuntime;
		seenFirstRuntime = true;
		immutable paramType = creek.types.typeOf(*state.types, fnType).parameters[index];
		const cName = index < paramNames.length ? fp.string.slice(paramNames[index]) : "";
		immutable isParamConst = index < paramIsConst.length && paramIsConst[index];
		immutable quals = index < paramQuals.length ? paramQuals[index] : creek.types.PointerQualifiers.none;
		bool trackAsMember = false;
		if (isFirstRuntime && suggestCtx !is null && suggestCtx.active && cName.length > 0) {
			const pInfo = &creek.types.typeOf(*state.types, paramType);
			trackAsMember = pInfo.kind == creek.types.TypeKind.pointer
				&& pInfo.inner == suggestCtx.ownerRecord
				&& (cast(ubyte) pInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) == 0;
		}
		immutable maybeUnused = trackAsMember && isParamMaybeUnused(state, suggestCtx.declNode, index);
		if (!spillParameterToSlot(state, index, cName, paramType, isParamConst, quals, trackAsMember, maybeUnused)) return false;
	}
	return true;
}

private bool emitFunctionBodyNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bodyNode) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId targetNode = bodyNode;
	if (parse.cst.syntaxNodeOf(*state.store, targetNode).ruleId == rules.lambdaBody) {
		targetNode = creek.emit_types.findDirectChild(state, targetNode, rules.blockExpression);
		if (targetNode == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "malformed lambda body");
	}
	return emitBlockBody(state, targetNode, BlockBodyKind.functionBody, 0);
}

private bool emitImplicitFunctionReturn(ref creek.emit_state.EmitState state, bool isMain) @trusted {
	immutable retKind = creek.types.typeOf(*state.types, state.currentReturnType).kind;
	if (retKind == creek.types.TypeKind.void_) return emitVoidReturn(state);
	if (state.grammar.dialect == creek.driver.Dialect.creek && !isMain)
		return creek.emit_state.failEmit(state, "non-void function must end with an explicit `return` statement");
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

private bool spillParameterToSlot(ref creek.emit_state.EmitState state, size_t index, const(char)[] cName, creek.types.TypeId paramType, bool isParamConst, creek.types.PointerQualifiers paramQuals, bool isMemberParam = false, bool isMaybeUnused = false) {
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
	immutable slotEntity = doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]);
	if (slotEntity == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating parameter slot");
	attachDebugLocalName(state, slotEntity, cName);
	creek.emit_state.stampCstOrigin(state, slotEntity, state.currentCstNode);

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
	entry.isConst = isParamConst;
	entry.isVolatile = (cast(ubyte) paramQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) paramQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	entry.isMemberParam = isMemberParam;
	entry.isMaybeUnused = isMaybeUnused;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}


// --- statements & blocks -----------------------------------------------------

/// Selects whether `emitBlockBody` lowers a nested compound statement or a function/comptime body.
package enum BlockBodyKind : ubyte {
	nested,
	functionBody,
}

// bounded: `creek.emit_state.maxEmitDepth`, nested compound block lowering
/// Lowers the items of a `{ ... }` block CST node into the current active DOIR block.
package bool emitBlockBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, BlockBodyKind kind, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "statement nesting limit exceeded");
	if (kind == BlockBodyKind.nested && directBlockContainsDeferOrVla(state, blockNode))
		return emitScopedDeferRunBlock(state, blockNode, depth + 1);

	if (!creek.emit_state.pushScope(state)) return false;
	immutable blkScopeDepth = fp.dynarray.size(state.scopes);
	scope(exit) {
		creek.emit_cxx.popRaiiLocalsAtDepth(state, blkScopeDepth);
		creek.emit_state.popScope(state);
	}

	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (shouldSkipDeadItem(state, child)) continue;
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
			if (!emitBlockItem(state, child, depth + 1)) return false;
		}
	}
	if (!state.blockTerminated)
		creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, blkScopeDepth, creek.emit_cxx.RaiiExitKind.normal);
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
		immutable deferBlkDepth = fp.dynarray.size(state.scopes);
		scope(exit) {
			creek.emit_cxx.popRaiiLocalsAtDepth(state, deferBlkDepth);
			creek.emit_state.popScope(state);
		}
		const rules = &state.grammar.rules;
		foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
			if (!ok || shouldSkipDeadItem(state, child)) continue;
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
				if (!emitBlockItem(state, child, depth + 1)) { ok = false; break; }
			}
		}
		if (ok && !state.blockTerminated) {
			creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, deferBlkDepth, creek.emit_cxx.RaiiExitKind.normal);
			ok = emitNothingBlockResult(state);
		}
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
	if (innerTerminated) return creek.emit_state.emitUnreachableTerminator(state);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, block item lowering
private bool emitBlockItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, size_t depth) @trusted {
	immutable savedTarget = state.expectedTargetType;
	immutable savedCst = state.currentCstNode;
	immutable targetBlock = state.activeBlock.block;
	immutable beforeCount = activeBlockChildCount(state);
	state.expectedTargetType = creek.types.invalidType;
	state.currentCstNode = itemNode;
	scope(exit) {
		creek.emit_state.stampBlockTailOrigin(state, targetBlock, beforeCount, itemNode);
		state.currentCstNode = savedCst;
		state.expectedTargetType = savedTarget;
	}
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, itemNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.pragmaPackDirective) return creek.emit_types.applyPragmaPackDirective(state, child);
		if (rule == rules.usingDeclaration) return creek.emit_ns.emitUsingDeclaration(state, child, depth + 1);
		if (rule == rules.namespaceDeclaration) return creek.emit_ns.emitNamespaceDeclaration(state, child, depth + 1);
		if (rule == rules.importDeclaration) return creek.emit_interop.emitImportDeclaration(state, child);
		if (rule == rules.languageBlock) return creek.emit_interop.emitLanguageBlock(state, child, depth + 1);
		if (rule == rules.declaration) return emitLocalDeclaration(state, child, depth + 1);
		if (rule == rules.destructuringDeclaration) return creek.emit_switch.emitStructDestructuringDecl(state, child, depth + 1);
		return emitStatement(state, child, depth + 1);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, statement lowering
private bool emitStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "statement nesting limit exceeded");
	immutable savedCst = state.currentCstNode;
	immutable targetBlock = state.activeBlock.block;
	immutable beforeCount = activeBlockChildCount(state);
	state.currentCstNode = node;
	scope(exit) {
		creek.emit_state.stampBlockTailOrigin(state, targetBlock, beforeCount, node);
		state.currentCstNode = savedCst;
	}
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.labeledItem) return emitLabeledItem(state, node, depth + 1);
	if (state.blockTerminated && !subtreeContainsLabel(state, node)) return true;

	if (rule == rules.usingDeclaration) return creek.emit_ns.emitUsingDeclaration(state, node, depth + 1);
	if (rule == rules.namespaceDeclaration) return creek.emit_ns.emitNamespaceDeclaration(state, node, depth + 1);
	if (rule == rules.importDeclaration) return creek.emit_interop.emitImportDeclaration(state, node);
	if (rule == rules.languageBlock) return creek.emit_interop.emitLanguageBlock(state, node, depth + 1);
	if (rule == rules.comptimeStatement) return creek.emit_comptime.emitComptimeStatement(state, node, depth + 1);
	if (rule == rules.destructuringDeclaration) return creek.emit_switch.emitStructDestructuringDecl(state, node, depth + 1);
	if (rule == rules.deferStatement) return emitDeferStatement(state, node, depth + 1);
	if (rule == rules.blockExpression) return emitBlockBody(state, node, BlockBodyKind.nested, depth + 1);
	if (rule == rules.expressionStatement) return emitExpressionStatement(state, node, depth + 1);
	if (rule == rules.switchExpression)
		return creek.emit_switch.emitSwitchExpr(state, node, creek.types.invalidType, creek.emit_switch.SwitchContext.statement, depth + 1).valid;
	if (rule == rules.selectionStatement) return emitSelectionStatement(state, node, depth + 1);
	if (rule == rules.iterationStatement) return emitIterationStatement(state, node, depth + 1);
	if (rule == rules.jumpStatement) return emitJumpStatement(state, node, depth + 1);

	if (rule == rules.unlabeledStatement) {
		immutable attrRes = applyUnlabeledStatementAttrs(state, node);
		if (attrRes == AttrStmtResult.failed) return false;
		if (attrRes == AttrStmtResult.handled) return true;
	}

	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (state.blockTerminated && !subtreeContainsLabel(state, child)) continue;
		if (!emitStatement(state, child, depth + 1)) return false;
	}
	return true;
}

private enum AttrStmtResult : ubyte {
	continue_,
	handled,
	failed,
}

private AttrStmtResult applyUnlabeledStatementAttrs(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const rules = &state.grammar.rules;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) stmtAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(stmtAttrs);
	creek.emit_attr.collectAttributes(state, node, stmtAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	if (fp.dynarray.size(stmtAttrs) == 0) return AttrStmtResult.continue_;
	immutable innerStmt = creek.emit_types.unwrapControlStatement(state, node);
	immutable isBlock = innerStmt != ecrs.registry.invalidEntity && parse.cst.syntaxNodeOf(*state.store, innerStmt).ruleId == rules.blockExpression;
	immutable targetKind = isBlock ? creek.types.AttrTarget.block : creek.types.AttrTarget.statement;
	if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(stmtAttrs), targetKind, doir.core.strings.unnamed))
		return AttrStmtResult.failed;
	return AttrStmtResult.continue_;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `defer` and `error defer [(auto e)]` onto `std.defer` (`CK-Defer`)
private bool emitDeferStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId deferNode, size_t depth) @trusted {
	assert(fp.dynarray.size(state.scopes) > 0, "defer requires active scope");
	const rules = &state.grammar.rules;
	immutable isErrDefer = creek.emit_types.findDirectChild(state, deferNode, rules.errorDeferPrefix) != ecrs.registry.invalidEntity;
	immutable errBindNode = creek.emit_types.findDirectChild(state, deferNode, rules.orErrorBind);
	if (!isErrDefer && errBindNode != ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "error binding `(auto e)` is only valid on `error defer`, not plain `defer`");
	if (isErrDefer && !validateErrorDeferSite(state, deferNode, errBindNode))
		return false;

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
	immutable savedInDefer = state.inDeferBody;
	state.activeBlock.block = defBlockId;
	state.blockTerminated = false;
	state.activeDeferId = state.nextDeferId++;
	state.deferLoopFloor = fp.dynarray.size(state.loopStack);
	state.inDeferBody = true;

	// `CK-ErrnoPreserve`: cleanup must not overwrite the `errno` a predicate-`error defer` function reports to its caller.
	ErrnoSave errnoSave;
	bool ok = !preservesErrnoAcrossDefers(state) || saveErrno(state, errnoSave);
	if (ok) {
		ok = isErrDefer
			? emitErrorDeferGuardBody(state, deferNode, errBindNode, depth + 1)
			: emitPlainDeferBody(state, deferNode, depth + 1);
	}
	if (ok && !state.blockTerminated && errnoSave.location != doir.core.strings.unnamed)
		ok = restoreErrno(state, errnoSave);
	if (ok && !state.blockTerminated)
		ok = emitNothingBlockResult(state);

	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	state.activeDeferId = savedDeferId;
	state.deferLoopFloor = savedLoopFloor;
	state.inDeferBody = savedInDefer;
	if (!ok) return false;

	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[1] deferArgs = [defName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.defer"), deferArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting std.defer");
	return true;
}

private struct ErrnoSave {
	doir.core.strings.StringId location = doir.core.strings.unnamed; /// `int *` naming this thread's `errno`.
	doir.core.strings.StringId value = doir.core.strings.unnamed; /// `errno` as the defer body found it.
}

/// Whether `defer` bodies in the function being lowered save and restore `errno` (`CK-ErrnoPreserve`): true in a hosted function whose return type takes a predicate `error defer`.
package bool preservesErrnoAcrossDefers(ref creek.emit_state.EmitState state) {
	if (state.freestanding || state.deducingReturnType || state.errDeferFailedSlot == doir.core.strings.unnamed) return false;
	return classifyErrorDeferReturnType(state, state.currentReturnType).kind == ErrorDeferKind.predicateOnly;
}

private bool saveErrno(ref creek.emit_state.EmitState state, ref ErrnoSave save) {
	save.location = creek.emit_state.emitErrnoLocation(state);
	if (save.location == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "cannot reach the C library's `errno` to preserve it across `defer`");
	immutable intDoir = creek.emit_state.emitTypeName(state, creek.types.builtinType(*state.types, creek.types.TypeKind.int_));
	save.value = creek.emit_state.emitUnaryCall(state, intDoir, "std.pointers.load", save.location);
	return save.value != doir.core.strings.refused;
}

private bool restoreErrno(ref creek.emit_state.EmitState state, ref const ErrnoSave save) {
	immutable intDoir = creek.emit_state.emitTypeName(state, creek.types.builtinType(*state.types, creek.types.TypeKind.int_));
	return creek.emit_state.emitBinaryCall(state, intDoir, "std.pointers.store", save.location, save.value) != doir.core.strings.refused;
}

private bool emitPlainDeferBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId deferNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, deferNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.errorDeferPrefix || rule == rules.orErrorBind) continue;
		immutable ok = rule == rules.blockExpression
			? emitDeferBlockItems(state, child, depth + 1)
			: emitStatement(state, child, depth + 1);
		if (!ok) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting items directly inside a `defer { ... }` block
private bool emitDeferBlockItems(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth) @trusted {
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

private bool shouldSkipDeadItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId child) @trusted {
	if (!state.blockTerminated || subtreeContainsLabel(state, child)) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
	if (rule == rules.deferStatement
		|| (rule == rules.blockItem && creek.emit_types.findDirectChild(state, child, rules.deferStatement) != ecrs.registry.invalidEntity)) {
		if (fp.dynarray.size(state.scopes) > 0)
			++state.scopes[fp.dynarray.size(state.scopes) - 1].deferCount;
	}
	immutable declNode = rule == rules.declaration
		? child
		: (rule == rules.blockItem ? creek.emit_types.findDirectChild(state, child, rules.declaration) : ecrs.registry.invalidEntity);
	if (declNode != ecrs.registry.invalidEntity && declContainsPotentialVla(state, declNode, 0)) {
		if (fp.dynarray.size(state.scopes) > 0)
			++state.scopes[fp.dynarray.size(state.scopes) - 1].vlaCount;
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
		if (creek.emit_state.switchHasActiveVla(state))
			return creek.emit_state.failEmit(state, "`case`/`default` cannot jump into the scope of a variably modified type");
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

// bounded: `creek.emit_state.maxEmitDepth`, checking if an expression node directly wraps a single postfix call
private bool isDirectPostfixCallExpr(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 8) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.postfixExpression) {
		const kids = parse.cst.childrenOf(*state.store, node);
		return kids.length == 2 && creek.emit_types.cstTrimmedText(state, kids[1]).length > 0
			&& creek.emit_types.cstTrimmedText(state, kids[1])[0] == '(';
	}
	if (rule == rules.expression || rule == rules.assignmentExpression || rule == rules.conditionalExpression || rule == rules.orExpression || rule == rules.unaryExpression) {
		const kids = parse.cst.childrenOf(*state.store, node);
		if (kids.length == 1) return isDirectPostfixCallExpr(state, kids[0], depth + 1);
	}
	return false;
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

	immutable savedDiscard = state.discardingExprValue;
	immutable savedAllowDiv = state.allowDivergingOr;
	state.discardingExprValue = isDirectPostfixCallExpr(state, exprNode, 0);
	state.allowDivergingOr = true;
	scope(exit) {
		state.discardingExprValue = savedDiscard;
		state.allowDivergingOr = savedAllowDiv;
	}
	immutable evaluated = creek.emit_expr.emitExpression(state, exprNode, depth);
	return creek.emit_expr.discardUnusedValue(state, evaluated);
}

private size_t scanLeadingQualifiedTypeEnd(const(char)[] text) @safe {
	size_t identEnd = 0;
	while (identEnd < text.length) {
		if (text[identEnd] == '(' && identEnd > 0) {
			size_t scan = identEnd;
			size_t depth = 0;
			while (scan < text.length) {
				if (text[scan] == '(') ++depth;
				else if (text[scan] == ')') {
					--depth;
					if (depth == 0) {
						++scan;
						break;
					}
				}
				++scan;
			}
			if (scan + 1 < text.length && text[scan] == ':' && text[scan + 1] == ':') {
				identEnd = scan + 2;
				continue;
			}
			break;
		}
		if (isIdentByte(text[identEnd])) {
			++identEnd;
		} else if (identEnd + 1 < text.length && text[identEnd] == ':' && text[identEnd + 1] == ':') {
			identEnd += 2;
		} else {
			break;
		}
	}
	return identEnd;
}

private size_t skipHorizontalSpace(const(char)[] text, size_t cursor) @safe {
	while (cursor < text.length && (text[cursor] == ' ' || text[cursor] == '\t')) ++cursor;
	return cursor;
}

private bool tryEmitDisambiguatedLocalDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode) @trusted {
	const text = creek.emit_types.cstTrimmedText(state, exprNode);
	immutable identEnd = scanLeadingQualifiedTypeEnd(text);
	if (identEnd == 0) return false;
	const leadName = text[0 .. identEnd];
	creek.types.TypeId typedefId = creek.emit_state.lookupTypedef(state, leadName);
	if (typedefId == creek.types.invalidType && state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek
		&& creek.emit_state.lookupSymbol(state, leadName) is null)
		typedefId = creek.emit_state.lookupTag(state, leadName);
	if (typedefId == creek.types.invalidType) return false;

	size_t cursor = skipHorizontalSpace(text, identEnd);
	if (cursor >= text.length) return false;

	// Case 1: `T * x` (with optional extra `*` levels).
	if (text[cursor] == '*') {
		creek.types.TypeId ptrType = typedefId;
		while (cursor < text.length && text[cursor] == '*') {
			ptrType = creek.types.makePointer(*state.types, ptrType);
			cursor = skipHorizontalSpace(text, cursor + 1);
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
		cursor = skipHorizontalSpace(trimmed, cursor + 1);
		immutable varStart = cursor;
		while (cursor < trimmed.length && isIdentByte(trimmed[cursor])) ++cursor;
		immutable tail = skipHorizontalSpace(trimmed, cursor);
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
	if (specNode == ecrs.registry.invalidEntity)
		return emitStandaloneAttrDecl(state, declNode);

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
	auto spec = resolveDeclSpecsWithCxxAttrs(state, specNode, fp.dynarray.slice(rawAttrs), depth, enumHint);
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

private bool canBindSsaRegisterLocal(ref const creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, creek.types.PointerQualifiers topQuals, creek.types.TypeId fullType, ecrs.registry.EntityId initNode) {
	if (!spec.isRegister || initNode == ecrs.registry.invalidEntity || spec.alignBytes != 0) return false;
	if (!creek.emit_types.isConstBinding(state, topQuals)) return false;
	if ((cast(ubyte) topQuals & (cast(ubyte) creek.types.PointerQualifiers.volatile_ | cast(ubyte) creek.types.PointerQualifiers.atomic_)) != 0)
		return false;
	return creek.types.typeOf(*state.types, fullType).kind != creek.types.TypeKind.array;
}

private creek.types.TypeId applyAutoDeclaratorPattern(ref creek.emit_state.EmitState state, creek.types.TypeId patternType, creek.types.TypeId initType) {
	if (patternType == creek.types.invalidType) return initType;
	creek.types.PointerQualifiers[16] patQuals;
	creek.types.RefKind[16] patRefs;
	size_t layers = 0;
	creek.types.TypeId cursor = patternType;
	while (layers < 16 && cursor != creek.types.invalidType && creek.types.typeOf(*state.types, cursor).kind == creek.types.TypeKind.pointer) {
		const info = creek.types.typeOf(*state.types, cursor);
		patQuals[layers] = info.pointerQuals;
		patRefs[layers] = info.refKind;
		++layers;
		cursor = info.inner;
	}
	if (layers == 0) return initType;
	creek.types.PointerQualifiers[16] initQuals;
	creek.types.TypeId inner = initType;
	foreach (layer; 0 .. layers) {
		if (inner == creek.types.invalidType || creek.types.typeOf(*state.types, inner).kind != creek.types.TypeKind.pointer) {
			cast(void) creek.emit_state.failEmit(state, "initializer does not match pointer pattern in `auto` declaration");
			return creek.types.invalidType;
		}
		const info = creek.types.typeOf(*state.types, inner);
		initQuals[layer] = info.pointerQuals;
		inner = info.inner;
	}
	creek.types.TypeId rebuilt = inner;
	foreach_reverse (layer; 0 .. layers) {
		immutable merged = cast(creek.types.PointerQualifiers) (cast(ubyte) initQuals[layer] | cast(ubyte) patQuals[layer]);
		rebuilt = creek.types.makePointer(*state.types, rebuilt, merged, patRefs[layer]);
	}
	return rebuilt;
}

private creek.types.TypeId deduceAutoLocalType(ref creek.emit_state.EmitState state, creek.types.TypeId patternType, ecrs.registry.EntityId initNode, size_t depth) @trusted {
	if (initNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "`auto` declaration requires an initializer");
		return creek.types.invalidType;
	}
	immutable deduced = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode, depth + 1));
	if (deduced != creek.types.invalidType) return applyAutoDeclaratorPattern(state, patternType, deduced);
	immutable initExpr = creek.emit_types.findDirectChild(state, initNode, state.grammar.rules.assignmentExpression);
	cast(void) creek.emit_expr.emitExpression(state, initExpr != ecrs.registry.invalidEntity ? initExpr : initNode, depth + 1);
	if (!state.failed)
		cast(void) creek.emit_state.failEmit(state, "cannot deduce type for `auto` declaration");
	return creek.types.invalidType;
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
	if (effectiveSpec.isAuto && !effectiveSpec.hasTypeSpec && initNode != ecrs.registry.invalidEntity) {
		immutable ovOutcome = tryEmitLocalOverloadDecl(state, nameSlice, initNode, fp.dynarray.slice(combinedAttrs), depth + 1);
		if (ovOutcome == creek.emit_overload.ExplicitOverloadOutcome.failed) return false;
		if (ovOutcome == creek.emit_overload.ExplicitOverloadOutcome.matched) return true;
	}
	immutable isLocalTypeVar = fullType != creek.types.invalidType && creek.types.typeOf(*state.types, fullType).kind == creek.types.TypeKind.type_;
	if (isLocalTypeVar || shouldEmitAsComptimeDecl(state, effectiveSpec, fullType, initNode))
		return emitComptimeOrTypeVarDecl(state, effectiveSpec, nameSlice, fullType, initNode, fp.dynarray.slice(combinedAttrs), creek.emit_comptime.ComptimeDeclScope.local_, depth + 1);
	if (effectiveSpec.isAuto && !effectiveSpec.hasTypeSpec) {
		fullType = deduceAutoLocalType(state, fullType, initNode, depth);
		if (fullType == creek.types.invalidType) return false;
	}
	doir.core.strings.StringId slotId = doir.core.strings.unnamed;
	immutable localKind = fullType != creek.types.invalidType ? creek.types.typeOf(*state.types, fullType).kind : creek.types.TypeKind.void_;
	if (localKind == creek.types.TypeKind.function_)
		return emitBlockScopeFunctionProto(state, effectiveSpec, nameSlice, fullType, initDecl, fp.dynarray.slice(combinedAttrs), fp.dynarray.slice(resolved.paramDefaults));
	if (effectiveSpec.isExtern)
		return emitBlockScopeExternVar(state, effectiveSpec, nameSlice, fullType, resolved.topQuals, initDecl, initNode);
	if (!emitLocalStorageBinding(state, effectiveSpec, nameSlice, fullType, resolved, initNode, fp.dynarray.slice(combinedAttrs), depth, slotId))
		return false;
	if (fp.dynarray.size(combinedAttrs) > 0)
		return creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(combinedAttrs), creek.types.AttrTarget.variable, slotId);
	return true;
}

private bool emitLocalStorageBinding(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult effectiveSpec, const(char)[] nameSlice, creek.types.TypeId fullType, ref const creek.emit_types.DeclaratorResult resolved, ecrs.registry.EntityId initNode, RawAttrSlice combinedAttrs, size_t depth, ref doir.core.strings.StringId slotId) @trusted {
	if (resolved.vlaDimCount > 0)
		return allocateVlaVariable(state, effectiveSpec, nameSlice, resolved.vlaLeafType, resolved.vlaDims[0 .. resolved.vlaDimCount], resolved.topQuals, initNode, depth);
	if (effectiveSpec.typeofVlaDimCount > 0 && fullType == effectiveSpec.baseType)
		return allocateVlaFromExistingDims(state, effectiveSpec, nameSlice, effectiveSpec.typeofVlaElemType, effectiveSpec.typeofVlaDims[0 .. effectiveSpec.typeofVlaDimCount], resolved.topQuals, initNode);
	if (effectiveSpec.isStatic || effectiveSpec.isThreadLocal)
		return allocateStaticLocalVariable(state, effectiveSpec, nameSlice, fullType, resolved.topQuals, initNode, depth, slotId);
	if (state.emitPureComptime)
		return bindPureComptimeLocal(state, nameSlice, fullType, initNode, depth, slotId);
	if (canBindSsaRegisterLocal(state, effectiveSpec, resolved.topQuals, fullType, initNode))
		return bindSsaRegisterLocal(state, nameSlice, fullType, initNode, depth, slotId);
	immutable trackMode = creek.emit_cxx.hasMaybeUnusedAttr(combinedAttrs)
		? creek.emit_cxx.RaiiTrackMode.suppressed
		: creek.emit_cxx.RaiiTrackMode.tracked;
	return allocateLocalVariable(state, nameSlice, fullType, resolved.topQuals, effectiveSpec.alignBytes, effectiveSpec.isConstexpr, initNode, depth, slotId, trackMode);
}

private bool emitBlockScopeFunctionProto(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType, ecrs.registry.EntityId initDecl, RawAttrSlice rawAttrs, ParamDefaultSlice paramDefaults) @trusted {
	if (auto existing = creek.emit_state.lookupFileScopeSymbol(state, nameSlice)) {
		creek.emit_state.SymbolEntry copy;
		if (!creek.emit_state.cloneSymbolEntry(*existing, copy))
			return creek.emit_state.failEmit(state, "out of memory cloning file-scope function declaration");
		return creek.emit_state.registerSymbol(state, copy) !is null;
	}
	creek.emit_ns.DeclAttrInfo declAttrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(declAttrs);
	creek.emit_ns.extractDeclAttrs(state, initDecl, declAttrs);
	if (creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, fnType).inner).kind != creek.types.TypeKind.type_)
		fnType = applyConstexprFnStage(state, fnType, spec.isComptime, declAttrs, rawAttrs);
	return registerFunctionPrototype(state, spec, nameSlice, fnType, initDecl, declAttrs, rawAttrs, paramDefaults);
}

private bool emitBlockScopeExternVar(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initDecl, ecrs.registry.EntityId initNode) @trusted {
	if (initNode != ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "block-scope `extern` declaration cannot have an initializer");
	if (auto existing = creek.emit_state.lookupFileScopeSymbol(state, nameSlice)) {
		creek.emit_state.SymbolEntry copy;
		if (!creek.emit_state.cloneSymbolEntry(*existing, copy))
			return creek.emit_state.failEmit(state, "out of memory cloning file-scope extern symbol");
		copy.typeId = varType;
		if (spec.isThreadLocal) copy.isThreadLocal = true;
		return creek.emit_state.registerSymbol(state, copy) !is null;
	}
	creek.emit_ns.DeclAttrInfo declAttrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(declAttrs);
	creek.emit_ns.extractDeclAttrs(state, initDecl, declAttrs);
	return registerExternGlobal(state, spec, nameSlice, varType, topQuals, initDecl, declAttrs);
}

// bounded: `creek.emit_state.maxEmitDepth`, function-scoped static or thread_local variable allocation & comptime init
private creek.emit_overload.ExplicitOverloadOutcome tryEmitLocalOverloadDecl(ref creek.emit_state.EmitState state, const(char)[] nameSlice, ecrs.registry.EntityId initNode, const(creek.emit_attr.RawAttribute)[] combinedAttrs, size_t depth) @trusted {
	creek.emit_ns.DeclAttrInfo localDeclAttrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(localDeclAttrs);
	foreach (ref item; combinedAttrs) {
		const token = fp.string.slice(item.token);
		if (token == "creek::link_name" || token == "::creek::link_name") localDeclAttrs.hasLinkName = true;
	}
	return creek.emit_overload.tryEmitExplicitOverloadDecl(state, nameSlice, initNode, localDeclAttrs, depth);
}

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
	entry.isConst = creek.emit_types.isConstBinding(state, topQuals) || spec.isConstexpr || spec.isComptime;
	entry.isConstexprObject = spec.isConstexpr || spec.isComptime;
	attachConstexprValue(state, entry, spec.isConstexpr, initNode, varType, depth);
	if (creek.emit_state.registerSymbol(state, entry) is null) return false;

	immutable isReadOnly = entry.isConst && !spec.isVolatile && !spec.isThreadLocal;
	immutable freeze = isReadOnly
		? creek.emit_init.FreezeKind.readOnly
		: creek.emit_init.FreezeKind.mutable_;
	immutable initKind = entry.isConstexprObject ? creek.emit_init.GlobalInitKind.constexprObject : creek.emit_init.GlobalInitKind.regular;
	return creek.emit_init.emitGlobalInitializer(state, mangledId, varType, initNode, freeze, depth + 1, initKind);
}

// bounded: `creek.emit_state.maxEmitDepth`, local variable-length array (VLA) stack allocation with scope-attached restore
private bool allocateVlaVariable(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] cName, creek.types.TypeId leafType, const(creek.emit_types.ArrayDimSpec)[] dims, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initNode, size_t depth) {
	if (dims.length == 0 || dims.length > 8)
		return creek.emit_state.failEmit(state, "unsupported VLA dimension count");
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	doir.core.strings.StringId[8] dimCounts;
	foreach (i, ref dim; dims) {
		if (dim.runtimeExpr != ecrs.registry.invalidEntity) {
			immutable lenVal = creek.emit_expr.emitRvalue(state, dim.runtimeExpr, depth + 1);
			if (!lenVal.valid) return false;
			dimCounts[i] = creek.emit_state.emitConvert(state, lenVal.doirName, lenVal.typeId, u64Id);
		} else {
			dimCounts[i] = creek.emit_state.emitRuntimeInteger(state, u64Id, cast(ulong) dim.staticCount, creek.emit_state.SignKind.positive);
		}
		if (dimCounts[i] == doir.core.strings.refused) return false;
	}
	return allocateVlaFromExistingDims(state, spec, cName, leafType, dimCounts[0 .. dims.length], topQuals, initNode);
}

private bool allocateVlaFromExistingDims(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] cName, creek.types.TypeId leafType, const(doir.core.strings.StringId)[] dimCounts, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initNode) {
	if (initNode != ecrs.registry.invalidEntity && !isEmptyBracedInitializer(state, initNode))
		return creek.emit_state.failEmit(state, "variable-length array may only be initialized with an empty initializer `{}`");
	immutable elemDoir = creek.types.ensureDoirType(*state.types, leafType, state.typesBlock, *state.strings);
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable u64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	doir.core.strings.StringId totalElems = dimCounts[0];
	foreach (dimIndex; 1 .. dimCounts.length)
		totalElems = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", totalElems, dimCounts[dimIndex]);
	immutable elemSizeComp = creek.emit_state.emitUnaryCall(state, u64Doir, "creek.ops.sizeof_bytes", elemDoir);
	immutable elemSizeRt = creek.emit_state.emitUnaryCall(state, u64Doir, "std.comptime_to_runtime", elemSizeComp);
	immutable byteCount = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", totalElems, elemSizeRt);

	size_t vlaAlign = creek.types.typeAlignBytes(*state.types, leafType);
	if (spec.alignBytes > vlaAlign) vlaAlign = spec.alignBytes;
	if (vlaAlign < 8) vlaAlign = 8;
	immutable alignRt = creek.emit_state.emitRuntimeInteger(state, u64Id, cast(ulong) vlaAlign, creek.emit_state.SignKind.positive);
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable rawPtr = creek.emit_state.emitBinaryCall(state, bpDoir, "std.stack.push", byteCount, alignRt);
	if (rawPtr == doir.core.strings.refused) return creek.emit_state.failEmit(state, "out of memory emitting VLA stack allocation");
	if (!emitVlaStackRestoreDefer(state, rawPtr)) return false;
	if (initNode != ecrs.registry.invalidEntity) {
		immutable zeroByte = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.uchar), 0UL, creek.emit_state.SignKind.positive);
		if (creek.emit_state.emitTernaryCall(state, bpDoir, "std.memory.set", rawPtr, zeroByte, byteCount) == doir.core.strings.refused)
			return creek.emit_state.failEmit(state, "out of memory zero-initializing VLA");
	}
	if (fp.dynarray.size(state.scopes) > 0)
		++state.scopes[fp.dynarray.size(state.scopes) - 1].vlaCount;
	return registerVlaSymbolSlot(state, cName, leafType, topQuals, rawPtr, byteCount, dimCounts);
}

private bool emitVlaStackRestoreDefer(ref creek.emit_state.EmitState state, doir.core.strings.StringId rawPtr) {
	immutable deferBlockName = creek.emit_state.freshName(state, "_vla_restore_");
	immutable blockType = doir.core.strings.intern(*state.strings, "block");
	auto cleanupBlock = doir.core.builders.pushBlock(state.activeBlock, deferBlockName, blockType);
	if (cleanupBlock.block == ecrs.registry.invalidEntity) return creek.emit_state.failEmit(state, "out of memory emitting VLA restore block");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[1] restoreArgs = [rawPtr];
	immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
	if (doir.core.builders.pushCall(cleanupBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.stack.restore"), restoreArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(cleanupBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.block_result"), nothingArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting VLA stack restore defer");
	immutable doir.core.strings.StringId[1] deferArgs = [deferBlockName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.defer"), deferArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory registering VLA defer");
	return true;
}

private bool registerVlaSymbolSlot(ref creek.emit_state.EmitState state, const(char)[] cName, creek.types.TypeId leafType, creek.types.PointerQualifiers topQuals, doir.core.strings.StringId rawPtr, doir.core.strings.StringId byteCount, const(doir.core.strings.StringId)[] dimCounts) {
	ubyte vlaQuals = cast(ubyte) topQuals;
	if (creek.emit_types.isConstBinding(state, topQuals))
		vlaQuals |= cast(ubyte) creek.types.PointerQualifiers.const_;
	immutable ptrType = creek.types.makePointer(*state.types, leafType, cast(creek.types.PointerQualifiers) vlaQuals);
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
	entry.vlaCountName = dimCounts[0];
	entry.vlaElemType = leafType;
	entry.vlaDimCount = cast(ubyte) dimCounts.length;
	foreach (i, dimId; dimCounts) entry.vlaDimCounts[i] = dimId;
	entry.isVla = true;
	entry.isConst = true;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool isEmptyBracedInitializer(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId initNode) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, initNode);
	if (raw.length < 2 || raw[0] != '{' || raw[$ - 1] != '}') return false;
	foreach (character; raw[1 .. $ - 1])
		if (character != ' ' && character != '\t' && character != '\r' && character != '\n') return false;
	return true;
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

// bounded: `creek.emit_state.maxEmitDepth`, pure-SSA runtime `register const` local binding (enables `compiler.assembler.pin_register`)
private bool bindSsaRegisterLocal(ref creek.emit_state.EmitState state, const(char)[] cName, creek.types.TypeId varType, ecrs.registry.EntityId initNode, size_t depth, ref doir.core.strings.StringId bindingIdOut) {
	immutable savedAllowDiv = state.allowDivergingOr;
	state.allowDivergingOr = true;
	immutable initVal = creek.emit_expr.emitRvalue(state, initNode, depth + 1);
	state.allowDivergingOr = savedAllowDiv;
	if (!initVal.valid) return false;
	if (initVal.isVoid || initVal.doirName == doir.core.strings.unnamed)
		return creek.emit_state.failEmit(state, "cannot initialize `register` variable from a `void` expression");
	immutable converted = initVal.isRawDoirReturn
		? initVal.doirName
		: creek.emit_state.emitConvertValue(state, initVal, varType);
	if (converted == doir.core.strings.refused) return false;
	immutable valDoir = creek.emit_state.emitTypeName(state, varType);
	immutable copied = creek.emit_state.emitUnaryCall(state, valDoir, "std.copy", converted);
	if (copied == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting SSA register binding");
	bindingIdOut = copied;
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const refCopy = fp.string.clone(doir.core.strings.text(*state.strings, copied));
	if (nameCopy.isNull || refCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!refCopy.isNull) { auto owned = cast(fp.string.String) refCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering SSA register variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) refCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.ssaValue;
	entry.isConst = true;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

// bounded: `creek.emit_state.maxEmitDepth`, local stack allocation and initializer
private bool allocateLocalVariable(ref creek.emit_state.EmitState state, const(char)[] cName, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, size_t alignBytes, bool isConstexpr, ecrs.registry.EntityId initNode, size_t depth, ref doir.core.strings.StringId slotIdOut, creek.emit_cxx.RaiiTrackMode raiiMode = creek.emit_cxx.RaiiTrackMode.tracked) {
	varType = creek.emit_init.inferArrayTypeFromInitializer(state, varType, initNode, depth + 1);
	immutable valDoir = creek.emit_state.emitTypeName(state, varType);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoir = creek.emit_state.emitTypeName(state, ptrType);
	immutable slotId = creek.emit_state.freshName(state, "_loc_");
	slotIdOut = slotId;
	ecrs.registry.EntityId slotEntity = ecrs.registry.invalidEntity;
	if (alignBytes > 0) {
		immutable alignConst = creek.emit_state.freshName(state, "_c_lal_");
		immutable ptrSizeId = doir.core.strings.intern(*state.strings, "std.pointer_sized");
		if (doir.core.builders.pushConstant(state.activeBlock, alignConst, ptrSizeId, doir.core.components.ast.integerConstant(cast(ulong) alignBytes)) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting stack alignment constant");
		immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
		immutable doir.core.strings.StringId[2] allocArgs = [valDoir, alignConst];
		slotEntity = doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]);
		if (slotEntity == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory allocating aligned local stack slot");
	} else {
		immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
		immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
		slotEntity = doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]);
		if (slotEntity == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory allocating local stack slot");
	}
	attachDebugLocalName(state, slotEntity, cName);
	creek.emit_state.stampCstOrigin(state, slotEntity, state.currentCstNode);

	state.lastInitBindsLocal = false;
	if (initNode != ecrs.registry.invalidEntity) {
		const initRaw = creek.emit_types.cstTrimmedText(state, initNode);
		if (!fp.string.startsWith(initRaw, "{") && !fp.string.contains(initRaw, "("))
			creek.emit_cxx.warnBitwiseRaiiCopyOrAssign(state, varType, creek.emit_cxx.RaiiCopyKind.copyInit);
		immutable savedSup = state.suppressRaiiTempWarning;
		if (creek.types.recordNeedsDestruction(*state.types, varType))
			state.suppressRaiiTempWarning = true;
		immutable initOk = creek.emit_init.emitLocalInitializer(state, slotId, varType, initNode, depth + 1);
		state.suppressRaiiTempWarning = savedSup;
		if (!initOk) return false;
	}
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
	entry.isConst = creek.emit_types.isConstBinding(state, topQuals) || isConstexpr;
	entry.isFnRefBindingLocal = state.lastInitBindsLocal;
	if (initNode != ecrs.registry.invalidEntity && creek.types.typeOf(*state.types, varType).kind == creek.types.TypeKind.slice)
		entry.sliceBacksLocal = creek.emit_slice.exprBacksLocalSliceStorage(state, initNode);
	entry.isMaybeUnused = raiiMode == creek.emit_cxx.RaiiTrackMode.suppressed;
	attachConstexprValue(state, entry, isConstexpr, initNode, varType, depth);
	if (creek.emit_state.registerSymbol(state, entry) is null) return false;
	creek.emit_cxx.trackRaiiLocal(state, cName, varType, raiiMode);
	return true;
}

private void attachConstexprValue(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry entry, bool isConstexpr, ecrs.registry.EntityId initNode, creek.types.TypeId varType, size_t depth) {
	if (!isConstexpr || initNode == ecrs.registry.invalidEntity || varType == creek.types.invalidType) return;
	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (!creek.types.isIntegerKind(kind) && !creek.types.isFloatKind(kind)) return;
	immutable savedFailed = state.failed;
	auto folded = creek.emit_types.evaluateConstantExpr(state, initNode, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (!savedFailed && state.failed) {
		fp.string.free(state.errorMessage);
		state.failed = false;
	}
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		entry.hasConstexprValue = true;
		entry.constantValue = folded.signedValue;
		entry.isUnsignedConstant = !creek.types.isSignedKind(kind);
	}
}

private fp.string.String makeUnitDoirName(ref const creek.emit_state.EmitState state, const(char)[] nameSlice, bool isStatic) {
	if (state.isCreekModule && fp.string.size(state.modulePrefix) > 0) {
		fp.string.String modMangled;
		if (!fp.string.concatenate(modMangled, "_c_m_") || !fp.string.concatenate(modMangled, fp.string.slice(state.modulePrefix))
			|| !fp.string.concatenate(modMangled, "_") || !fp.string.concatenate(modMangled, nameSlice)) {
			fp.string.free(modMangled);
			return fp.string.String.init;
		}
		return modMangled;
	}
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

private bool validateOperatorFunctionAttrs(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, ref const creek.emit_ns.DeclAttrInfo attrs) {
	if (attrs.isLvalueReturn && fnType != creek.types.invalidType) {
		immutable retType = creek.types.typeOf(*state.types, fnType).inner;
		immutable retKind = creek.types.typeOf(*state.types, retType).kind;
		if (retKind != creek.types.TypeKind.pointer && retKind != creek.types.TypeKind.typeParam)
			return creek.emit_state.failEmit(state, "`[[creek::lvalue]]` requires a pointer return type");
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, extracting a regular or `operator` declarator name
private const(char)[] extractDeclaratorNameOwned(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.string.String ownedOut, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return null;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.operatorDeclaratorName) {
		if (creek.emit_operator.extractOperatorDeclaratorName(state, node, ownedOut))
			return fp.string.slice(ownedOut);
		return null;
	}
	if (rule == rules.qualifiedIdentifier) return creek.emit_types.extractIdentifierText(state, node);
	if (rule == rules.declaratorSuffix || rule == rules.arrayDeclaratorSuffix || rule == rules.functionDeclaratorSuffix)
		return null;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		const found = extractDeclaratorNameOwned(state, child, ownedOut, depth + 1);
		if (found.length > 0) return found;
	}
	return null;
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

private bool directHasArraySuffix(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId directNode) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, directNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.arrayDeclaratorSuffix) return true;
		if (rule == rules.declaratorSuffix && creek.emit_types.findDirectChild(state, child, rules.arrayDeclaratorSuffix) != ecrs.registry.invalidEntity)
			return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a top-level declarator is a function prototype
private bool declaratorLooksLikeFunctionCst(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || declNode == ecrs.registry.invalidEntity) return false;
	const rules = &state.grammar.rules;
	immutable direct = creek.emit_types.findDirectChild(state, declNode, rules.directDeclarator);
	if (direct == ecrs.registry.invalidEntity) return false;
	immutable innerDecl = creek.emit_types.findDirectChild(state, direct, rules.declarator);
	if (innerDecl != ecrs.registry.invalidEntity) {
		if (declaratorLooksLikeFunctionCst(state, innerDecl, depth + 1))
			return true;
		if (creek.emit_types.findDirectChild(state, innerDecl, rules.pointer) != ecrs.registry.invalidEntity)
			return false;
		immutable innerDirect = creek.emit_types.findDirectChild(state, innerDecl, rules.directDeclarator);
		if (innerDirect != ecrs.registry.invalidEntity && directHasArraySuffix(state, innerDirect))
			return false;
	}
	foreach (child; parse.cst.childrenOf(*state.store, direct)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.arrayDeclaratorSuffix) return false;
		if (rule == rules.functionDeclaratorSuffix) return true;
		if (rule == rules.declaratorSuffix) {
			if (creek.emit_types.findDirectChild(state, child, rules.arrayDeclaratorSuffix) != ecrs.registry.invalidEntity)
				return false;
			if (creek.emit_types.findDirectChild(state, child, rules.functionDeclaratorSuffix) != ecrs.registry.invalidEntity)
				return true;
		}
	}
	return false;
}

private bool pushAndEmitScopedInit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId initNode, size_t depth) @trusted {
	if (initNode == ecrs.registry.invalidEntity) return true;
	if (!creek.emit_state.pushScope(state)) return false;
	if (!emitForInit(state, initNode, depth)) {
		creek.emit_state.popScope(state);
		return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `if`/`else` and `switch` lowering
private bool emitSelectionStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (fp.string.startsWith(creek.emit_types.cstTrimmedText(state, node), "switch"))
		return emitSwitchStatement(state, node, depth);
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId initNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId patCondNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.scopedCondInit) initNode = creek.emit_types.findDirectChild(state, child, rules.forInit);
		else if (rule == rules.patternCond) patCondNode = child;
		else if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	if (patCondNode != ecrs.registry.invalidEntity) {
		if (thenNode == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "unsupported `if (case ...)` statement");
		return emitPatternSelectionStatement(state, patCondNode, thenNode, elseNode, depth + 1);
	}
	if (condNode == ecrs.registry.invalidEntity || thenNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "unsupported selection statement");

	immutable hasScopedInit = initNode != ecrs.registry.invalidEntity;
	if (!pushAndEmitScopedInit(state, initNode, depth + 1)) return false;
	scope(exit) { if (hasScopedInit) creek.emit_state.popScope(state); }

	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth);
	if (!condVal.valid) return false;
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	if (!subtreeContainsLabel(state, thenNode) && !subtreeContainsLabel(state, elseNode))
		return emitStructuredSelection(state, flag, thenNode, elseNode, depth);
	immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", flag);
	immutable falseLabel = creek.emit_state.freshName(state, "_if_else_");
	immutable endLabel = elseNode != ecrs.registry.invalidEntity ? creek.emit_state.freshName(state, "_if_end_") : falseLabel;

	fp.dynarray.DynamicArray!bool raiiBefore;
	fp.dynarray.DynamicArray!bool raiiAfterThen;
	scope(exit) { fp.dynarray.free(raiiBefore); fp.dynarray.free(raiiAfterThen); }
	creek.emit_cxx.snapshotRaiiDestroyedStates(state, raiiBefore);

	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notFlag, falseLabel);
	if (!emitSingleStatementBranch(state, thenNode, depth + 1)) return false;
	immutable thenTerminated = state.blockTerminated;
	creek.emit_cxx.snapshotRaiiDestroyedStates(state, raiiAfterThen);
	creek.emit_cxx.restoreRaiiDestroyedStates(state, fp.dynarray.slice(raiiBefore));

	bool elseTerminated = false;
	if (elseNode != ecrs.registry.invalidEntity) {
		if (!thenTerminated) emitJumpTo(state, endLabel);
		emitPlaceLabel(state, falseLabel);
		state.blockTerminated = false;
		if (!emitSingleStatementBranch(state, elseNode, depth + 1)) return false;
		elseTerminated = state.blockTerminated;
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
	reconcileRaiiIfBranches(state, fp.dynarray.slice(raiiBefore), fp.dynarray.slice(raiiAfterThen), elseNode != ecrs.registry.invalidEntity, thenTerminated, elseTerminated);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, statement-position `if (case pat = expr) thenStmt [else elseStmt]`
private bool emitPatternSelectionStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patCondNode, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, size_t depth) @trusted {
	immutable matchLabel = creek.emit_state.freshName(state, "_pif_hit_");
	immutable falseLabel = creek.emit_state.freshName(state, "_pif_else_");
	immutable endLabel = elseNode != ecrs.registry.invalidEntity ? creek.emit_state.freshName(state, "_pif_end_") : falseLabel;

	creek.emit_state.EmittedValue scrutVal;
	ecrs.registry.EntityId patListNode = ecrs.registry.invalidEntity;
	if (!creek.emit_switch.emitPatternCondCheck(state, patCondNode, scrutVal, patListNode, matchLabel, falseLabel, depth + 1))
		return false;

	fp.dynarray.DynamicArray!bool raiiBefore;
	fp.dynarray.DynamicArray!bool raiiAfterThen;
	scope(exit) { fp.dynarray.free(raiiBefore); fp.dynarray.free(raiiAfterThen); }
	creek.emit_cxx.snapshotRaiiDestroyedStates(state, raiiBefore);

	emitPlaceLabel(state, matchLabel);
	state.blockTerminated = false;
	if (!creek.emit_state.pushScope(state)) return false;
	immutable thenOk = creek.emit_switch.emitBindPatternVars(state, patListNode, scrutVal, depth + 1)
		&& creek.emit_switch.emitPatternCondGuards(state, patCondNode, falseLabel, depth + 1)
		&& emitSingleStatementBranch(state, thenNode, depth + 1);
	creek.emit_state.popScope(state);
	if (!thenOk) return false;
	immutable thenTerminated = state.blockTerminated;
	creek.emit_cxx.snapshotRaiiDestroyedStates(state, raiiAfterThen);
	creek.emit_cxx.restoreRaiiDestroyedStates(state, fp.dynarray.slice(raiiBefore));

	bool elseTerminated = false;
	if (elseNode != ecrs.registry.invalidEntity) {
		if (!thenTerminated) emitJumpTo(state, endLabel);
		emitPlaceLabel(state, falseLabel);
		state.blockTerminated = false;
		if (!emitSingleStatementBranch(state, elseNode, depth + 1)) return false;
		elseTerminated = state.blockTerminated;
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
	reconcileRaiiIfBranches(state, fp.dynarray.slice(raiiBefore), fp.dynarray.slice(raiiAfterThen), elseNode != ecrs.registry.invalidEntity, thenTerminated, elseTerminated);
	return true;
}

private void reconcileRaiiIfBranches(ref creek.emit_state.EmitState state, const(bool)[] before, const(bool)[] afterThen, bool hasElse, bool thenTerminated, bool elseTerminated) {
	if (hasElse) {
		if (!thenTerminated && elseTerminated)
			creek.emit_cxx.restoreRaiiDestroyedStates(state, afterThen);
		else if (!thenTerminated && !elseTerminated)
			creek.emit_cxx.mergeRaiiBranchStates(state, before, afterThen, creek.emit_cxx.RaiiBranchShape.ifElse);
		return;
	}
	if (thenTerminated)
		creek.emit_cxx.restoreRaiiDestroyedStates(state, before);
	else
		creek.emit_cxx.mergeRaiiBranchStates(state, before, afterThen, creek.emit_cxx.RaiiBranchShape.ifOnly);
}

// bounded: `creek.emit_state.maxEmitDepth`, structured DOIR `std.if` lowering for label-free `if`/`else` statements
private bool emitStructuredSelection(ref creek.emit_state.EmitState state, doir.core.strings.StringId condFlag, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, size_t depth) @trusted {
	fp.dynarray.DynamicArray!bool raiiBefore;
	fp.dynarray.DynamicArray!bool raiiAfterThen;
	scope(exit) { fp.dynarray.free(raiiBefore); fp.dynarray.free(raiiAfterThen); }
	creek.emit_cxx.snapshotRaiiDestroyedStates(state, raiiBefore);

	immutable thenName = creek.emit_state.freshName(state, "_sift_");
	immutable elseName = creek.emit_state.freshName(state, "_sife_");
	immutable thenOutcome = emitStmtIfBranchBlock(state, thenName, thenNode, depth + 1);
	if (!thenOutcome.ok) return false;
	creek.emit_cxx.snapshotRaiiDestroyedStates(state, raiiAfterThen);
	creek.emit_cxx.restoreRaiiDestroyedStates(state, fp.dynarray.slice(raiiBefore));

	immutable elseOutcome = emitStmtIfBranchBlock(state, elseName, elseNode, depth + 1);
	if (!elseOutcome.ok) return false;
	reconcileRaiiIfBranches(state, fp.dynarray.slice(raiiBefore), fp.dynarray.slice(raiiAfterThen), elseNode != ecrs.registry.invalidEntity, thenOutcome.terminated, elseOutcome.terminated);

	immutable doir.core.strings.StringId[3] ifArgs = [condFlag, thenName, elseName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting structured `std.if`");
	if (thenOutcome.terminated && elseOutcome.terminated)
		return creek.emit_state.emitUnreachableTerminator(state);
	return true;
}

private struct BranchEmitOutcome {
	bool ok = false;
	bool terminated = false;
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
	ulong normalizedBits = 0;
	bool isNegative = false;
	doir.core.strings.StringId labelName = doir.core.strings.unnamed;
}

private struct NormalizedSwitchCase {
	ulong magnitude = 0;
	bool isNegative = false;
}

private NormalizedSwitchCase normalizeSwitchCaseBits(ref const creek.types.TypeTable types, creek.types.TypeId promotedType, long rawSigned) {
	immutable kind = creek.types.typeOf(types, promotedType).kind;
	immutable bits = creek.types.scalarBits(kind);
	immutable ulong mask = bits >= 64 ? ~0UL : ((1UL << bits) - 1UL);
	immutable ulong wrapped = cast(ulong) rawSigned & mask;
	if (creek.types.isSignedKind(kind)) {
		immutable ulong signBit = 1UL << (bits - 1);
		if ((wrapped & signBit) != 0)
			return NormalizedSwitchCase((0UL - wrapped) & mask, true);
	}
	return NormalizedSwitchCase(wrapped, false);
}

// bounded: `creek.emit_state.maxEmitDepth`, `switch` pre-scan, dispatch, and body lowering
private bool emitSwitchStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable scopedInit = creek.emit_types.findDirectChild(state, node, rules.scopedCondInit);
	immutable initNode = scopedInit != ecrs.registry.invalidEntity ? creek.emit_types.findDirectChild(state, scopedInit, rules.forInit) : ecrs.registry.invalidEntity;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.statement);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed switch statement");

	immutable hasScopedInit = initNode != ecrs.registry.invalidEntity;
	if (!pushAndEmitScopedInit(state, initNode, depth + 1)) return false;
	scope(exit) { if (hasScopedInit) creek.emit_state.popScope(state); }

	immutable rawVal = creek.emit_expr.emitRvalue(state, exprNode, depth + 1);
	if (!rawVal.valid) return false;
	immutable promotedType = creek.types.integerPromote(*state.types, rawVal.typeId);
	immutable switchVal = creek.emit_state.emitConvert(state, rawVal.doirName, rawVal.typeId, promotedType);

	creek.emit_state.SwitchFrame frame;
	frame.entryScopeDepth = fp.dynarray.size(state.scopes);
	fp.dynarray.DynamicArray!SwitchDispatchArm arms;
	scope(exit) fp.dynarray.free(arms);
	doir.core.strings.StringId defaultLabel = doir.core.strings.refused;
	if (!collectSwitchLabels(state, bodyNode, promotedType, frame, arms, defaultLabel, depth + 1)) {
		fp.dynarray.free(frame.bindings);
		return false;
	}

	immutable endLabel = creek.emit_state.freshName(state, "_sw_end_");
	immutable unwrappedBody = creek.emit_types.unwrapControlStatement(state, bodyNode);
	immutable bodyIsBlock = parse.cst.syntaxNodeOf(*state.store, unwrappedBody).ruleId == rules.blockExpression;
	immutable wrapSwitchRunBlock = bodyIsBlock && directBlockContainsDeferOrVla(state, unwrappedBody);
	if (!emitClassicSwitchDispatchAndBody(state, promotedType, switchVal, fp.dynarray.slice(arms), defaultLabel, endLabel, frame, bodyNode, unwrappedBody, bodyIsBlock, wrapSwitchRunBlock, depth))
		return false;
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

private bool tryEmitClassicSwitchJumpTable(ref creek.emit_state.EmitState state, creek.types.TypeId promotedType, doir.core.strings.StringId switchVal, const(SwitchDispatchArm)[] arms, doir.core.strings.StringId fallbackLabel, bool forceJumpTable = false) {
	immutable minArms = forceJumpTable ? 2 : 4;
	if (arms.length < minArms || state.inComptimeExpr || state.emitPureComptime) return false;
	immutable kind = creek.types.typeOf(*state.types, promotedType).kind;
	if (!creek.types.isIntegerKind(kind) || creek.types.typeSizeBytes(*state.types, promotedType) > 8) return false;

	immutable isSigned = creek.types.isSignedIntegerType(*state.types, promotedType);
	ulong minBits = 0;
	ulong spanMinusOne = 0;
	if (isSigned) {
		long minVal = long.max;
		long maxVal = long.min;
		foreach (ref arm; arms) {
			immutable value = arm.isNegative ? -cast(long) arm.normalizedBits : cast(long) arm.normalizedBits;
			if (value < minVal) minVal = value;
			if (value > maxVal) maxVal = value;
		}
		minBits = cast(ulong) minVal;
		spanMinusOne = cast(ulong) maxVal - minBits;
	} else {
		ulong minVal = ulong.max;
		ulong maxVal = 0;
		foreach (ref arm; arms) {
			if (arm.normalizedBits < minVal) minVal = arm.normalizedBits;
			if (arm.normalizedBits > maxVal) maxVal = arm.normalizedBits;
		}
		minBits = minVal;
		spanMinusOne = maxVal - minVal;
	}
	immutable maxSpan = forceJumpTable ? 1023UL : 253UL;
	if (spanMinusOne > maxSpan) return false;
	immutable span = cast(size_t) (spanMinusOne + 1);
	if (!forceJumpTable && arms.length * 10 < span * 4) return false;

	immutable psDoir = doir.core.strings.intern(*state.strings, "std.pointer_sized");
	immutable widenType = creek.types.builtinType(*state.types, isSigned ? creek.types.TypeKind.long_ : creek.types.TypeKind.ulong_);
	immutable widened = creek.emit_state.emitConvert(state, switchVal, promotedType, widenType);
	if (widened == doir.core.strings.refused) return false;
	doir.core.strings.StringId indexPs = creek.emit_state.emitUnaryCall(state, psDoir, "std.reinterpret_bits", widened);
	if (indexPs == doir.core.strings.refused) return false;
	if (minBits != 0) {
		immutable minConst = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_), minBits, creek.emit_state.SignKind.positive);
		immutable minPs = creek.emit_state.emitUnaryCall(state, psDoir, "std.reinterpret_bits", minConst);
		if (minPs == doir.core.strings.refused) return false;
		indexPs = creek.emit_state.emitBinaryCall(state, psDoir, "std.integer.subtract", indexPs, minPs);
		if (indexPs == doir.core.strings.refused) return false;
	}

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) jtArgs;
	scope(exit) fp.dynarray.free(jtArgs);
	if (!fp.dynarray.pushBack(jtArgs, indexPs) || !fp.dynarray.pushBack(jtArgs, fallbackLabel))
		return false;
	foreach (_; 0 .. span) {
		if (!fp.dynarray.pushBack(jtArgs, fallbackLabel)) return false;
	}
	foreach (ref arm; arms) {
		immutable armBits = isSigned ? cast(ulong) (arm.isNegative ? -cast(long) arm.normalizedBits : cast(long) arm.normalizedBits) : arm.normalizedBits;
		jtArgs[2 + cast(size_t) (armBits - minBits)] = arm.labelName;
	}
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.jump_table"), fp.dynarray.slice(jtArgs)) == ecrs.registry.invalidEntity)
		return false;
	state.blockTerminated = true;
	return true;
}

private bool tryEmitClassicSwitchBinarySearch(ref creek.emit_state.EmitState state, creek.types.TypeId promotedType, doir.core.strings.StringId switchVal, const(SwitchDispatchArm)[] arms, doir.core.strings.StringId fallbackLabel) {
	if (arms.length < 2) return false;
	immutable kind = creek.types.typeOf(*state.types, promotedType).kind;
	if (!creek.types.isIntegerKind(kind)) return false;
	immutable isSigned = creek.types.isSignedIntegerType(*state.types, promotedType);

	fp.dynarray.DynamicArray!SwitchDispatchArm sorted;
	scope(exit) fp.dynarray.free(sorted);
	foreach (arm; arms) {
		if (!fp.dynarray.pushBack(sorted, arm)) return false;
	}
	auto items = fp.dynarray.slice(sorted);
	for (size_t i = 1; i < items.length; ++i) {
		immutable key = items[i];
		size_t j = i;
		while (j > 0 && compareSwitchArms(key, items[j - 1], isSigned)) {
			items[j] = items[j - 1];
			--j;
		}
		items[j] = key;
	}
	emitBinarySearchTree(state, promotedType, switchVal, items, fallbackLabel, 0);
	return true;
}

private bool compareSwitchArms(ref const SwitchDispatchArm first, ref const SwitchDispatchArm second, bool isSigned) @safe {
	if (isSigned) {
		immutable aVal = first.isNegative ? -cast(long) first.normalizedBits : cast(long) first.normalizedBits;
		immutable bVal = second.isNegative ? -cast(long) second.normalizedBits : cast(long) second.normalizedBits;
		return aVal < bVal;
	}
	return first.normalizedBits < second.normalizedBits;
}

// bounded: `64`, balanced binary search tree dispatch for `[[creek::switch_policy("binary_search")]]`
private void emitBinarySearchTree(ref creek.emit_state.EmitState state, creek.types.TypeId promotedType, doir.core.strings.StringId switchVal, const(SwitchDispatchArm)[] arms, doir.core.strings.StringId fallbackLabel, size_t depth) {
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	if (arms.length == 0 || depth >= 64) {
		emitJumpTo(state, fallbackLabel);
		return;
	}
	if (arms.length == 1) {
		immutable armConst = creek.emit_state.emitRuntimeInteger(state, promotedType, arms[0].normalizedBits, arms[0].isNegative ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
		immutable eq = creek.emit_state.emitBinaryCall(state, u1Doir, "std.is_equal", switchVal, armConst);
		cast(void) creek.emit_state.emitBinaryCall(state, voidDoir, "std.jump_to_if", eq, arms[0].labelName);
		emitJumpTo(state, fallbackLabel);
		return;
	}
	immutable midIndex = arms.length / 2;
	immutable midConst = creek.emit_state.emitRuntimeInteger(state, promotedType, arms[midIndex].normalizedBits, arms[midIndex].isNegative ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
	immutable eqMid = creek.emit_state.emitBinaryCall(state, u1Doir, "std.is_equal", switchVal, midConst);
	cast(void) creek.emit_state.emitBinaryCall(state, voidDoir, "std.jump_to_if", eqMid, arms[midIndex].labelName);
	immutable hiLabel = creek.emit_state.freshName(state, "_sw_hi_");
	immutable ltMid = creek.emit_state.emitBinaryCall(state, u1Doir, "std.is_less", switchVal, midConst);
	immutable notLt = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", ltMid);
	cast(void) creek.emit_state.emitBinaryCall(state, voidDoir, "std.jump_to_if", notLt, hiLabel);
	emitBinarySearchTree(state, promotedType, switchVal, arms[0 .. midIndex], fallbackLabel, depth + 1);
	emitPlaceLabel(state, hiLabel);
	state.blockTerminated = false;
	emitBinarySearchTree(state, promotedType, switchVal, arms[midIndex + 1 .. $], fallbackLabel, depth + 1);
}

private bool emitClassicSwitchDispatchAndBody(ref creek.emit_state.EmitState state, creek.types.TypeId promotedType, doir.core.strings.StringId switchVal, const(SwitchDispatchArm)[] arms, doir.core.strings.StringId defaultLabel, doir.core.strings.StringId endLabel, ref creek.emit_state.SwitchFrame frame, ecrs.registry.EntityId bodyNode, ecrs.registry.EntityId unwrappedBody, bool bodyIsBlock, bool wrapSwitchRunBlock, size_t depth) @trusted {
	doir.core.strings.StringId swBlkName = doir.core.strings.unnamed;
	immutable savedOuterBlock = state.activeBlock.block;
	immutable savedOuterTerm = state.blockTerminated;
	if (wrapSwitchRunBlock) {
		swBlkName = creek.emit_state.freshName(state, "_sw_blk_");
		immutable swBlkId = doir.core.builders.pushBlock(state.activeBlock, swBlkName, doir.core.strings.intern(*state.strings, "block")).block;
		if (swBlkId == ecrs.registry.invalidEntity) {
			fp.dynarray.free(frame.bindings);
			return creek.emit_state.failEmit(state, "out of memory emitting scoped switch block");
		}
		state.activeBlock.block = swBlkId;
		state.blockTerminated = false;
	}
	scope(exit) {
		if (wrapSwitchRunBlock) {
			state.activeBlock.block = savedOuterBlock;
			state.blockTerminated = savedOuterTerm;
		}
	}

	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable fallbackLabel = defaultLabel != doir.core.strings.refused ? defaultLabel : endLabel;
	immutable switchPolicy = state.pendingSwitchPolicy;
	state.pendingSwitchPolicy = creek.emit_state.SwitchPolicyKind.auto_;
	bool dispatched = false;
	if (switchPolicy == creek.emit_state.SwitchPolicyKind.binarySearch)
		dispatched = tryEmitClassicSwitchBinarySearch(state, promotedType, switchVal, arms, fallbackLabel);
	else if (switchPolicy != creek.emit_state.SwitchPolicyKind.linear)
		dispatched = tryEmitClassicSwitchJumpTable(state, promotedType, switchVal, arms, fallbackLabel, switchPolicy == creek.emit_state.SwitchPolicyKind.jumpTable);
	if (!dispatched) {
		immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
		foreach (ref arm; arms) {
			immutable armConst = creek.emit_state.emitRuntimeInteger(state, promotedType, arm.normalizedBits, arm.isNegative ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
			immutable matched = creek.emit_state.emitBinaryCall(state, u1Doir, "std.is_equal", switchVal, armConst);
			cast(void) creek.emit_state.emitBinaryCall(state, voidDoir, "std.jump_to_if", matched, arm.labelName);
		}
		emitJumpTo(state, fallbackLabel);
	}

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

	immutable bodyOk = bodyIsBlock
		? emitBlockItemsFlat(state, unwrappedBody, depth + 1)
		: emitStatement(state, bodyNode, depth + 1);
	if (!bodyOk) return false;
	if (!wrapSwitchRunBlock) return true;
	if (!state.blockTerminated && !emitNothingBlockResult(state)) return false;
	state.activeBlock.block = savedOuterBlock;
	state.blockTerminated = savedOuterTerm;
	immutable doir.core.strings.StringId[1] runArgs = [swBlkName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.run_block"), runArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting scoped switch std.run_block");
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting direct `case`/`default` labels for one switch
private bool collectSwitchLabels(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId promotedType, ref creek.emit_state.SwitchFrame frame, ref fp.dynarray.DynamicArray!SwitchDispatchArm arms, ref doir.core.strings.StringId defaultLabel, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return true;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.switchExpression || (rule == rules.selectionStatement && fp.string.startsWith(creek.emit_types.cstTrimmedText(state, node), "switch")))
		return true;
	if (rule == rules.label) {
		if (creek.emit_types.findDirectChild(state, node, rules.switchMixedArrowLabel) != ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "cannot mix classic `:` and `=>` arms in the same `switch` (CK-SwitchMix)");
		const raw = creek.emit_types.cstTrimmedText(state, node);
		if (fp.string.startsWith(raw, "case")) {
			immutable constExpr = creek.emit_types.findDirectChild(state, node, rules.constantExpression);
			auto folded = creek.emit_types.evaluateConstantExpr(state, constExpr, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer)
				return creek.emit_state.failEmit(state, "`case` label requires an integer constant expression");
			immutable normalized = normalizeSwitchCaseBits(*state.types, promotedType, folded.signedValue);
			foreach (ref existing; fp.dynarray.slice(arms)) {
				if (existing.normalizedBits == normalized.magnitude && existing.isNegative == normalized.isNegative)
					return creek.emit_state.failEmit(state, "duplicate `case` value in `switch` statement");
			}
			immutable lbl = creek.emit_state.freshName(state, "_sw_case_");
			if (!fp.dynarray.pushBack(frame.bindings, creek.emit_state.SwitchCaseBinding(node, lbl))
				|| !fp.dynarray.pushBack(arms, SwitchDispatchArm(normalized.magnitude, normalized.isNegative, lbl)))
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
		if (!collectSwitchLabels(state, child, promotedType, frame, arms, defaultLabel, depth + 1)) return false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `while`, `for`, `do ... while` lowering
private bool emitIterationStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	immutable parts = extractLoopParts(state, node);
	if (parts.bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "unsupported iteration statement");
	return emitVoidLoopWithParts(state, parts, null, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, statement-position `while`/`for`/`do` loop with optional label
private bool emitVoidLoopWithParts(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, size_t depth) @trusted {
	if (parts.kind == LoopForm.forLoop)
		return emitForLoopCore(state, parts, labelName, depth);
	if (parts.kind == LoopForm.whileLoop)
		return emitWhileLoopCore(state, parts, labelName, depth);
	return emitDoWhileLoopCore(state, parts, labelName, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, `while` loop lowering
private bool emitWhileLoopCore(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, size_t depth) @trusted {
	immutable hasScopedInit = parts.initNode != ecrs.registry.invalidEntity;
	if (hasScopedInit && !creek.emit_state.pushScope(state)) return false;
	scope(exit) { if (hasScopedInit) creek.emit_state.popScope(state); }

	fp.dynarray.DynamicArray!DeferredLocalInit deferredInits;
	scope(exit) fp.dynarray.free(deferredInits);
	ecrs.registry.EntityId initExprNode = ecrs.registry.invalidEntity;
	if (hasScopedInit && !prepareScopedLoopInit(state, parts.initNode, deferredInits, initExprNode, depth + 1))
		return false;

	immutable condLabel = creek.emit_state.freshName(state, "_wh_cond_");
	immutable endLabel = creek.emit_state.freshName(state, "_wh_end_");

	emitPlaceLabel(state, condLabel);
	if (hasScopedInit && !emitDeferredInitItems(state, fp.dynarray.slice(deferredInits), initExprNode, depth + 1))
		return false;
	creek.emit_state.EmittedValue patScrutVal;
	ecrs.registry.EntityId patListNode = ecrs.registry.invalidEntity;
	if (parts.patternCondNode != ecrs.registry.invalidEntity) {
		immutable hitLabel = creek.emit_state.freshName(state, "_wh_pat_");
		if (!creek.emit_switch.emitPatternCondCheck(state, parts.patternCondNode, patScrutVal, patListNode, hitLabel, endLabel, depth + 1))
			return false;
		emitPlaceLabel(state, hitLabel);
		state.blockTerminated = false;
	} else {
		immutable condVal = creek.emit_expr.emitRvalue(state, parts.condNode, depth);
		if (!condVal.valid) return false;
		immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
		immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", flag);
		cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notFlag, endLabel);
	}

	creek.emit_state.LoopTargets target;
	target.breakLabel = endLabel;
	target.continueLabel = condLabel;
	target.kind = creek.emit_state.LoopKind.statementLoop;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	if (parts.patternCondNode != ecrs.registry.invalidEntity) {
		if (!creek.emit_state.pushScope(state)) return false;
		immutable bodyOk = creek.emit_switch.emitBindPatternVars(state, patListNode, patScrutVal, depth + 1)
			&& creek.emit_switch.emitPatternCondGuards(state, parts.patternCondNode, endLabel, depth + 1)
			&& emitSingleStatementBranch(state, parts.bodyNode, depth + 1);
		creek.emit_state.popScope(state);
		if (!bodyOk) return false;
	} else if (!emitSingleStatementBranch(state, parts.bodyNode, depth + 1)) {
		return false;
	}
	if (!state.blockTerminated) emitJumpTo(state, condLabel);
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `for` loop lowering
private bool emitForLoopCore(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, size_t depth) @trusted {
	if (parts.rangeHeaderNode != ecrs.registry.invalidEntity)
		return creek.emit_slice.emitRangeForCore(state, parts.rangeHeaderNode, parts.bodyNode, labelName, depth);
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	if (parts.initNode != ecrs.registry.invalidEntity && !emitForInit(state, parts.initNode, depth + 1))
		return false;
	immutable condLabel = creek.emit_state.freshName(state, "_for_cond_");
	immutable stepLabel = creek.emit_state.freshName(state, "_for_step_");
	immutable endLabel = creek.emit_state.freshName(state, "_for_end_");

	emitPlaceLabel(state, condLabel);
	if (parts.condNode != ecrs.registry.invalidEntity) {
		immutable condVal = creek.emit_expr.emitRvalue(state, parts.condNode, depth + 1);
		if (!condVal.valid) return false;
		immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
		immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", flag);
		cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notFlag, endLabel);
	}

	creek.emit_state.LoopTargets target;
	target.breakLabel = endLabel;
	target.continueLabel = stepLabel;
	target.kind = creek.emit_state.LoopKind.statementLoop;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	if (!emitSingleStatementBranch(state, parts.bodyNode, depth + 1)) return false;
	emitPlaceLabel(state, stepLabel);
	state.blockTerminated = false;
	if (parts.stepNode != ecrs.registry.invalidEntity && !creek.emit_expr.emitExpression(state, parts.stepNode, depth + 1).valid)
		return false;
	emitJumpTo(state, condLabel);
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

/// Lowers a `for_init` CST node (used by `for`, scoped `if (init; cond)`, and scoped `switch (init; expr)`).
///
/// Params:
///   state = Emitter state.
///   forInitNode = `for_init` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitForInitNode(state, ecrs.registry.invalidEntity, 0));
/// ---
bool emitForInitNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId forInitNode, size_t depth) @trusted {
	if (forInitNode == ecrs.registry.invalidEntity) return true;
	return emitForInit(state, forInitNode, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, `for` initializer
private bool emitForInit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId forInitNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (creek.emit_types.findDirectChild(state, forInitNode, rules.declarationSpecifiers) != ecrs.registry.invalidEntity)
		return emitLocalDeclaration(state, forInitNode, depth);
	foreach (child; parse.cst.childrenOf(*state.store, forInitNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.declaration) return emitLocalDeclaration(state, child, depth);
		if (rule == rules.expression) return creek.emit_expr.emitExpression(state, child, depth).valid;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `do ... while` loop lowering
private bool emitDoWhileLoopCore(ref creek.emit_state.EmitState state, ref const LoopParts parts, const(char)[] labelName, size_t depth) @trusted {
	immutable topLabel = creek.emit_state.freshName(state, "_do_top_");
	immutable condLabel = creek.emit_state.freshName(state, "_do_cond_");
	immutable endLabel = creek.emit_state.freshName(state, "_do_end_");

	emitPlaceLabel(state, topLabel);
	creek.emit_state.LoopTargets target;
	target.breakLabel = endLabel;
	target.continueLabel = condLabel;
	target.kind = creek.emit_state.LoopKind.statementLoop;
	if (!creek.emit_state.pushLoopTarget(state, target, labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);

	if (!emitSingleStatementBranch(state, parts.bodyNode, depth + 1)) return false;
	emitPlaceLabel(state, condLabel);
	state.blockTerminated = false;
	immutable condVal = creek.emit_expr.emitRvalue(state, parts.condNode, depth + 1);
	if (!condVal.valid) return false;
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", flag, topLabel);
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `return`, `break`, `continue`, `goto`
/// Lowers a statement-level `jump_statement` or expression-level `or_jump_expr` (`return`, `break`, `continue`, `goto`).
package bool emitJumpStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	if (fp.string.startsWith(raw, "goto"))
		return emitGotoJump(state, node);
	if (fp.string.startsWith(raw, "break"))
		return emitBreakJump(state, node, depth);
	if (fp.string.startsWith(raw, "continue"))
		return emitContinueJump(state, node);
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

// bounded: `creek.emit_state.maxEmitDepth`, `break [label] [expr]`
private bool emitBreakJump(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const parts = creek.emit_types.resolveJumpLabelAndExpr(state, node, null);
	if (parts.ambiguous)
		return creek.emit_state.failEmit(state, "ambiguous `break` target: identifier names both an active label and a symbol in scope");
	if ((parts.label.length > 0 || parts.exprNode != ecrs.registry.invalidEntity) && !requireCreekDialect(state, "labeled or value-bearing `break`"))
		return false;

	immutable targetIdx = resolveJumpTarget(state, parts.label, true);
	if (targetIdx == fp.pointer.notFound) {
		if (state.inLambda)
			return creek.emit_state.failEmit(state, "cannot `break` across lambda boundary (CK-LambdaEscape)");
		return creek.emit_state.failEmit(state, parts.label.length > 0 ? "unknown `break` target label" : "`break` requires an enclosing loop, switch, or labeled block");
	}
	if (state.activeDeferId != 0 && targetIdx < state.deferLoopFloor)
		return creek.emit_state.failEmit(state, "`break` cannot escape a `defer` body (CK-DeferEscape)");

	const target = &state.loopStack[targetIdx];
	if (target.kind == creek.emit_state.LoopKind.patternSwitch)
		return creek.emit_state.failEmit(state, "unlabeled `break` is not allowed inside a `=>` `switch` arm; use a labeled `break label` to exit an enclosing loop (CK-SwitchBreak)");
	if (parts.exprNode != ecrs.registry.invalidEntity) {
		if (!target.hasValueResult)
			return creek.emit_state.failEmit(state, "`break` with a value is only valid for labeled block expressions (`blk: { ... break blk expr; }`)");
		immutable savedRoot = state.cstRoot;
		if (parts.exprCstRoot != ecrs.registry.invalidEntity) state.cstRoot = parts.exprCstRoot;
		scope(exit) state.cstRoot = savedRoot;
		if (!storeYieldIntoSlot(state, parts.exprNode, target.resultSlot, target.resultType, depth + 1))
			return false;
	} else if (target.hasValueResult) {
		return creek.emit_state.failEmit(state, "value-yielding labeled block requires `break label expr;` with a value");
	}
	emitJumpTo(state, target.breakLabel);
	return true;
}

private bool emitContinueJump(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const parts = creek.emit_types.resolveJumpLabelAndExpr(state, node, null);
	if (parts.ambiguous)
		return creek.emit_state.failEmit(state, "ambiguous `continue` target: identifier names both an active label and a symbol in scope");
	if (parts.exprNode != ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "`continue` does not accept a value expression");
	if (parts.label.length > 0 && !requireCreekDialect(state, "labeled `continue`"))
		return false;

	immutable targetIdx = resolveJumpTarget(state, parts.label, false);
	if (targetIdx == fp.pointer.notFound) {
		if (state.inLambda)
			return creek.emit_state.failEmit(state, "cannot `continue` across lambda boundary (CK-LambdaEscape)");
		return creek.emit_state.failEmit(state, parts.label.length > 0 ? "unknown `continue` target label" : "`continue` outside loop");
	}
	if (state.activeDeferId != 0 && targetIdx < state.deferLoopFloor)
		return creek.emit_state.failEmit(state, "`continue` cannot escape a `defer` body (CK-DeferEscape)");

	const target = &state.loopStack[targetIdx];
	if (target.kind == creek.emit_state.LoopKind.switchStmt || target.kind == creek.emit_state.LoopKind.patternSwitch || target.kind == creek.emit_state.LoopKind.valueBlock)
		return creek.emit_state.failEmit(state, "`continue` cannot target a `switch` or block");
	emitJumpTo(state, target.continueLabel);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `return [expr];`
private bool emitReturnJump(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (state.activeDeferId != 0)
		return creek.emit_state.failEmit(state, "`return` cannot escape a `defer` body (CK-DeferEscape)");
	if (state.currentReturnType == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "`return` is only valid inside a function body");
	immutable bracedNode = creek.emit_init.findTargetBracedNode(state, node);
	ecrs.registry.EntityId exprNode = ecrs.registry.invalidEntity;
	if (bracedNode == ecrs.registry.invalidEntity) {
		exprNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.expression);
		if (exprNode == ecrs.registry.invalidEntity)
			exprNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.assignmentExpression);
	}
	if (state.deducingReturnType) {
		if (bracedNode != ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "cannot deduce `auto` return type from target-typed braced initializer");
		if (exprNode == ecrs.registry.invalidEntity)
			return recordDeducedReturnType(state, creek.types.invalidType, true);
		immutable dedVal = creek.emit_expr.emitRvalue(state, exprNode, depth);
		if (!dedVal.valid) return false;
		return recordDeducedReturnType(state, dedVal.typeId, dedVal.isVoid);
	}
	if ((exprNode == ecrs.registry.invalidEntity && bracedNode == ecrs.registry.invalidEntity)
		|| creek.types.typeOf(*state.types, state.currentReturnType).kind == creek.types.TypeKind.void_) {
		if (exprNode != ecrs.registry.invalidEntity && !creek.emit_expr.emitExpression(state, exprNode, depth).valid)
			return false;
		creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, 1, creek.emit_cxx.RaiiExitKind.earlyExit);
		return emitVoidReturn(state);
	}
	immutable savedSup = state.suppressRaiiTempWarning;
	if (creek.types.recordNeedsDestruction(*state.types, state.currentReturnType))
		state.suppressRaiiTempWarning = true;
	immutable savedRetExpected = state.expectedTargetType;
	state.expectedTargetType = state.currentReturnType;
	immutable rawReturn = bracedNode != ecrs.registry.invalidEntity
		? creek.emit_init.emitTargetBracedValue(state, state.currentReturnType, bracedNode, depth + 1)
		: creek.emit_expr.emitExpression(state, exprNode, depth);
	state.expectedTargetType = savedRetExpected;
	state.suppressRaiiTempWarning = savedSup;
	if (!rawReturn.valid) return false;
	if (exprNode != ecrs.registry.invalidEntity && !creek.emit_lambda.checkReturnEscape(state, rawReturn, state.currentReturnType, exprNode))
		return false;
	if (creek.types.typeOf(*state.types, state.currentReturnType).kind == creek.types.TypeKind.slice
		&& (bracedNode != ecrs.registry.invalidEntity || creek.emit_slice.exprBacksLocalSliceStorage(state, exprNode)))
		creek.emit_state.emitWarning(state, "returning a slice backed by local stack storage; slice will dangle after function returns");
	if (exprNode != ecrs.registry.invalidEntity)
		creek.emit_cxx.markRaiiTransferredFromExprNode(state, exprNode);
	creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, 1, creek.emit_cxx.RaiiExitKind.earlyExit);
	doir.core.strings.StringId converted = doir.core.strings.refused;
	if (creek.types.typeOf(*state.types, state.currentReturnType).kind == creek.types.TypeKind.record
		&& creek.types.typeOf(*state.types, state.currentReturnType).isMoveOnly) {
		if (!creek.emit_cxx.emitMoveOnlyTransfer(state, rawReturn, state.currentReturnType, converted))
			return false;
	} else {
		converted = creek.emit_lambda.convertArgPreservingFnRef(state, rawReturn, state.currentReturnType, exprNode);
	}
	if (converted == doir.core.strings.refused) return false;
	if (!emitErrorDeferRecordReturn(state, converted, state.currentReturnType)) return false;
	return emitValueReturn(state, converted);
}

private void emitPlaceLabel(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelName) {
	immutable labelType = doir.core.strings.intern(*state.strings, "std.label");
	immutable placeCallee = doir.core.strings.intern(*state.strings, "std.place_label");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) doir.core.builders.pushCall(state.activeBlock, labelName, labelType, placeCallee, emptyArgs[]);
}

private void emitJumpTo(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelName) {
	cast(void) creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to", labelName);
	state.blockTerminated = true;
}

private bool emitVoidReturn(ref creek.emit_state.EmitState state) {
	if (state.currentCtorSelfParam != doir.core.strings.unnamed)
		return emitValueReturn(state, state.currentCtorSelfParam);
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
	ecrs.registry.EntityId rangeHeaderNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId initNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId patternCondNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId stepNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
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

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a `block_expression` has a direct, labeled, or `constexpr`-spliced `defer` or VLA item (without crossing nested compound blocks)
private bool directBlockContainsDeferOrVla(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.blockItem) continue;
		if (blockItemContainsDirectDeferOrVla(state, child, 0))
			return true;
	}
	return false;
}

// bounded: `32`, inspecting a block item through `labeled_item` and `comptime_statement` splices for direct `defer` or VLA
private bool blockItemContainsDirectDeferOrVla(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.deferStatement) return true;
	if (rule == rules.declaration) return declContainsPotentialVla(state, node, 0);
	if (rule == rules.blockExpression || rule == rules.lambdaExpression) return false;
	if (rule == rules.comptimeStatement) return comptimeSubtreeContainsDeferOrVla(state, node, depth + 1);
	if (rule == rules.blockItem || rule == rules.labeledItem || rule == rules.statement) {
		foreach (child; parse.cst.childrenOf(*state.store, node))
			if (blockItemContainsDirectDeferOrVla(state, child, depth + 1)) return true;
	}
	return false;
}

// bounded: `32`, inspecting a `constexpr` control statement whose body splices directly into the enclosing block
private bool comptimeSubtreeContainsDeferOrVla(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.deferStatement) return true;
	if (rule == rules.declaration) return declContainsPotentialVla(state, node, 0);
	if (rule == rules.lambdaExpression) return false;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (comptimeSubtreeContainsDeferOrVla(state, child, depth + 1)) return true;
	return false;
}

// bounded: `32`, checking whether a local declaration contains a runtime VLA dimension or `typeof(vla)`
private bool declContainsPotentialVla(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.blockExpression || rule == rules.initializer || rule == rules.functionDeclaratorSuffix) return false;
	if (rule == rules.arrayDeclaratorSuffix) {
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.assignmentExpression) continue;
			auto evaluated = creek.emit_types.evaluateConstantExpr(state, child, 0);
			scope(exit) creek.emit_types.freeConstantValue(evaluated);
			if (evaluated.kind != creek.emit_types.ConstantKind.integer) return true;
		}
		return false;
	}
	if (rule == rules.typeofSpecifier) {
		immutable typeChild = creek.emit_types.findDirectChild(state, node, rules.typeName);
		const inner = typeChild != ecrs.registry.invalidEntity ? creek.emit_types.cstTrimmedText(state, typeChild) : "";
		if (inner.length > 0) {
			const sym = creek.emit_state.lookupSymbol(state, inner);
			if (sym !is null && sym.isVla) return true;
		}
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (declContainsPotentialVla(state, child, depth + 1)) return true;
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
/// Emits a single control-flow branch statement, wrapping bare `defer` statements in an isolated `std.run_block`.
package bool emitSingleStatementBranch(ref creek.emit_state.EmitState state, ecrs.registry.EntityId stmtNode, size_t depth) @trusted {
	immutable unwrapped = creek.emit_types.unwrapControlStatement(state, stmtNode);
	if (parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId != state.grammar.rules.deferStatement)
		return emitStatement(state, stmtNode, depth);
	if (!state.deducingReturnType)
		creek.emit_state.emitWarning(state, "unbraced `defer` executes immediately at the end of the controlling statement; wrap in `{ ... }` to clarify scope");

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

// bounded: `creek.emit_state.maxEmitDepth`, straight-line block lowering directly to `std.run_block` (`CK-Block`)
private creek.emit_state.EmittedValue emitSimpleBlockExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth) @trusted {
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

	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	bool ok = creek.emit_state.pushScope(state);
	if (ok) {
		immutable exprBlkDepth = fp.dynarray.size(state.scopes);
		scope(exit) {
			creek.emit_cxx.popRaiiLocalsAtDepth(state, exprBlkDepth);
			creek.emit_state.popScope(state);
		}
		const rules = &state.grammar.rules;
		foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
			if (!ok || shouldSkipDeadItem(state, child)) continue;
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
				if (!emitBlockItem(state, child, depth + 1)) { ok = false; break; }
			}
		}
		if (ok && !state.blockTerminated) {
			creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, exprBlkDepth, creek.emit_cxx.RaiiExitKind.normal);
			ok = emitNothingBlockResult(state);
		}
	}
	immutable innerTerminated = state.blockTerminated;
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	if (!ok) return creek.emit_state.EmittedValue.init;

	immutable doir.core.strings.StringId[1] runArgs = [blkName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.run_block"), runArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (innerTerminated && !creek.emit_state.emitUnreachableTerminator(state))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, labeled early-break expression block (`blk: { if (c) break blk -1; break blk val; }`)
private creek.emit_state.EmittedValue emitBreakableBlockExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, const(char)[] labelName, ref const creek.emit_types.ControlBodyAnalysis info, creek.types.TypeId expectedType, size_t depth) @trusted {
	creek.types.TypeId resType = info.breakType;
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
		immutable exprBlkDepth = fp.dynarray.size(state.scopes);
		scope(exit) {
			creek.emit_cxx.popRaiiLocalsAtDepth(state, exprBlkDepth);
			creek.emit_state.popScope(state);
		}
		const rules = &state.grammar.rules;
		foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
			if (!ok || shouldSkipDeadItem(state, child)) continue;
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) {
				if (!emitBlockItem(state, child, depth + 1)) { ok = false; break; }
			}
		}
		if (ok && !state.blockTerminated) {
			creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, exprBlkDepth, creek.emit_cxx.RaiiExitKind.normal);
			ok = emitNothingBlockResult(state);
		}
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

private bool emitVoidDoirIf(ref creek.emit_state.EmitState state, doir.core.strings.StringId condFlag, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, size_t depth) @trusted {
	immutable thenName = creek.emit_state.freshName(state, "_ctift_");
	immutable elseName = creek.emit_state.freshName(state, "_ctife_");
	immutable thenTerm = emitVoidDoirBranch(state, thenName, thenNode, depth + 1);
	if (state.failed) return false;
	immutable elseTerm = emitVoidDoirBranch(state, elseName, elseNode, depth + 1);
	if (state.failed) return false;
	immutable doir.core.strings.StringId[3] ifArgs = [condFlag, thenName, elseName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting std.if");
	if (thenTerm && elseTerm) return creek.emit_state.emitUnreachableTerminator(state);
	return true;
}

private bool emitVoidDoirBranch(ref creek.emit_state.EmitState state, doir.core.strings.StringId blkName, ecrs.registry.EntityId branchNode, size_t depth) @trusted {
	immutable blkId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (blkId == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating branch block");
		return false;
	}
	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = blkId;
	state.blockTerminated = false;
	bool ok = true;
	if (branchNode != ecrs.registry.invalidEntity)
		ok = emitSingleStatementBranch(state, branchNode, depth + 1);
	if (ok && !state.blockTerminated)
		ok = emitNothingBlockResult(state);
	immutable terminated = state.blockTerminated;
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	return ok && terminated;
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
			immutable rangeNode = creek.emit_types.findDirectChild(state, child, rules.forRangeHeader);
			if (rangeNode != ecrs.registry.invalidEntity)
				parts.rangeHeaderNode = rangeNode;
			else
				splitForHeader(state, child, parts.initNode, parts.condNode, parts.stepNode);
		} else if (rule == rules.patternCond) {
			parts.patternCondNode = child;
		} else if (rule == rules.scopedCondInit) {
			parts.initNode = creek.emit_types.findDirectChild(state, child, rules.forInit);
		} else if (rule == rules.expression && parts.condNode == ecrs.registry.invalidEntity) {
			parts.condNode = child;
		} else if ((rule == rules.blockExpression || rule == rules.statement) && parts.bodyNode == ecrs.registry.invalidEntity) {
			parts.bodyNode = child;
		}
	}
	return parts;
}

private bool prepareScopedLoopInit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId initNode, ref fp.dynarray.DynamicArray!DeferredLocalInit deferredInits, ref ecrs.registry.EntityId initExprOut, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable target = parse.cst.syntaxNodeOf(*state.store, initNode).ruleId == rules.scopedCondInit
		? creek.emit_types.findDirectChild(state, initNode, rules.forInit)
		: initNode;
	if (target == ecrs.registry.invalidEntity) return true;
	immutable directDecl = creek.emit_types.findDirectChild(state, target, rules.declaration);
	immutable declNode = directDecl != ecrs.registry.invalidEntity
		? directDecl
		: (creek.emit_types.findDirectChild(state, target, rules.declarationSpecifiers) != ecrs.registry.invalidEntity ? target : ecrs.registry.invalidEntity);
	if (declNode != ecrs.registry.invalidEntity)
		return allocateForInitSlots(state, declNode, deferredInits, depth + 1);
	initExprOut = creek.emit_types.findDirectChild(state, target, rules.expression);
	return true;
}

private bool emitDeferredInitItems(ref creek.emit_state.EmitState state, const(DeferredLocalInit)[] deferredInits, ecrs.registry.EntityId initExprNode, size_t depth) @trusted {
	foreach (ref item; deferredInits) {
		if (!creek.emit_init.emitLocalInitializer(state, item.slotId, item.varType, item.initNode, depth + 1))
			return false;
	}
	if (initExprNode != ecrs.registry.invalidEntity && !creek.emit_expr.emitExpression(state, initExprNode, depth + 1).valid)
		return false;
	return true;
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
		entry.isConst = creek.emit_types.isConstBinding(state, resolved.topQuals);
		entry.doirMaterialized = true;
		if (creek.emit_state.registerSymbol(state, entry) is null) return false;
		if (initNode != ecrs.registry.invalidEntity && !fp.dynarray.pushBack(deferredInits, DeferredLocalInit(slotId, fullType, initNode)))
			return creek.emit_state.failEmit(state, "out of memory recording deferred `for` init");
	}
	return true;
}

// --- `error defer` helpers ---------------------------------------------------

private enum ErrorDeferKind : ubyte {
	invalid = 0,
	taggedUnion,
	customError,
	predicateOnly,
}

private struct ErrorDeferReturnInfo {
	ErrorDeferKind kind = ErrorDeferKind.invalid;
	size_t okIndex = 0;
	size_t failIndex = 0;
	bool isResult = false;
	creek.types.TypeId errType = creek.types.invalidType;
	creek.emit_operator.ErrorProtocolInfo proto;
}

private struct ErrorDeferScan {
	bool found = false;
	bool hasBinding = false;
}

private ErrorDeferReturnInfo classifyErrorDeferReturnType(ref creek.emit_state.EmitState state, creek.types.TypeId retType) {
	ErrorDeferReturnInfo result;
	if (retType == creek.types.invalidType) return result;
	const info = &creek.types.typeOf(*state.types, retType);
	if (info.isTaggedUnion && fp.dynarray.size(info.variants) == 2) {
		immutable okIndex = creek.types.findTaggedVariant(*state.types, retType, "Ok");
		immutable errIndex = creek.types.findTaggedVariant(*state.types, retType, "Error");
		if (okIndex != fp.pointer.notFound && errIndex != fp.pointer.notFound) {
			result.kind = ErrorDeferKind.taggedUnion;
			result.okIndex = okIndex;
			result.failIndex = errIndex;
			result.isResult = true;
			result.errType = info.variants[errIndex].hasPayload ? info.variants[errIndex].payloadType : creek.types.invalidType;
			return result;
		}
		immutable valIndex = creek.types.findTaggedVariant(*state.types, retType, "Value");
		immutable noneIndex = creek.types.findTaggedVariant(*state.types, retType, "None");
		if (valIndex != fp.pointer.notFound && noneIndex != fp.pointer.notFound) {
			result.kind = ErrorDeferKind.taggedUnion;
			result.okIndex = valIndex;
			result.failIndex = noneIndex;
			return result;
		}
	}
	auto proto = creek.emit_operator.classifyErrorProtocol(state, retType);
	if (proto.probeKind != creek.emit_operator.ErrorProbeKind.none) {
		result.kind = ErrorDeferKind.customError;
		result.proto = proto;
		result.isResult = proto.probeKind == creek.emit_operator.ErrorProbeKind.optionPayload;
		if (result.isResult && proto.errorPayloadType != creek.types.invalidType
			&& creek.types.typeOf(*state.types, proto.errorPayloadType).kind != creek.types.TypeKind.void_)
			result.errType = proto.errorPayloadType;
		return result;
	}
	if (info.kind != creek.types.TypeKind.void_) {
		result.kind = ErrorDeferKind.predicateOnly;
		result.errType = retType;
	}
	return result;
}

private bool isPredicateErrorDeferBody(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId deferNode) @trusted {
	const rules = &state.grammar.rules;
	immutable stmtNode = creek.emit_types.findDirectChild(state, deferNode, rules.statement);
	if (stmtNode == ecrs.registry.invalidEntity) return false;
	immutable bodyNode = creek.emit_types.unwrapControlStatement(state, stmtNode);
	if (bodyNode == ecrs.registry.invalidEntity || parse.cst.syntaxNodeOf(*state.store, bodyNode).ruleId != rules.selectionStatement)
		return false;
	const raw = creek.emit_types.cstTrimmedText(state, bodyNode);
	if (!fp.string.startsWith(raw, "if")) return false;
	size_t stmtCount = 0;
	foreach (child; parse.cst.childrenOf(*state.store, bodyNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.statement)
			++stmtCount;
	}
	return stmtCount == 1;
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning function body for `error defer` (stopping at nested lambdas)
private ErrorDeferScan scanSubtreeErrorDefer(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	ErrorDeferScan scan;
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return scan;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.lambdaExpression) return scan;
	if (rule == rules.deferStatement) {
		if (creek.emit_types.findDirectChild(state, node, rules.errorDeferPrefix) != ecrs.registry.invalidEntity) {
			scan.found = true;
			scan.hasBinding = creek.emit_types.findDirectChild(state, node, rules.orErrorBind) != ecrs.registry.invalidEntity;
		}
		return scan;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable sub = scanSubtreeErrorDefer(state, child, depth + 1);
		if (sub.found) scan.found = true;
		if (sub.hasBinding) scan.hasBinding = true;
	}
	return scan;
}

private bool initErrorDeferSlotsIfNeeded(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bodyNode) @trusted {
	immutable scan = scanSubtreeErrorDefer(state, bodyNode);
	if (!scan.found) return true;
	const retInfo = classifyErrorDeferReturnType(state, state.currentReturnType);
	if (retInfo.kind == ErrorDeferKind.invalid) return true;

	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable boolDoir = creek.emit_state.emitTypeName(state, boolType);
	immutable boolPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, boolType));
	immutable failedSlot = creek.emit_state.emitUnaryCall(state, boolPtrDoir, "std.stack.allocate", boolDoir);
	if (failedSlot == doir.core.strings.refused || !storeBoolConstIntoSlot(state, failedSlot, 0))
		return creek.emit_state.failEmit(state, "out of memory allocating `error defer` status slot");
	state.errDeferFailedSlot = failedSlot;
	state.errDeferErrType = retInfo.errType;
	immutable needErrSlot = scan.hasBinding && retInfo.errType != creek.types.invalidType
		&& (retInfo.isResult || retInfo.kind == ErrorDeferKind.predicateOnly);
	if (needErrSlot) {
		immutable errDoir = creek.types.ensureDoirType(*state.types, retInfo.errType, state.typesBlock, *state.strings);
		immutable errPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, retInfo.errType), state.typesBlock, *state.strings);
		immutable errSlot = creek.emit_state.emitUnaryCall(state, errPtrDoir, "std.stack.allocate", errDoir);
		if (errSlot == doir.core.strings.refused)
			return creek.emit_state.failEmit(state, "out of memory allocating `error defer` payload slot");
		state.errDeferErrSlot = errSlot;
	}
	return true;
}

private bool storeBoolConstIntoSlot(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, ulong bitVal) {
	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable boolDoir = creek.emit_state.emitTypeName(state, boolType);
	immutable rtVal = creek.emit_state.emitRuntimeInteger(state, boolType, bitVal, creek.emit_state.SignKind.positive);
	if (rtVal == doir.core.strings.refused) return false;
	return creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", slotPtr, rtVal) != doir.core.strings.refused;
}

private bool validateErrorDeferSite(ref creek.emit_state.EmitState state, ecrs.registry.EntityId deferNode, ecrs.registry.EntityId errBindNode) @trusted {
	if (state.deducingReturnType) return true;
	const retInfo = classifyErrorDeferReturnType(state, state.currentReturnType);
	if (retInfo.kind == ErrorDeferKind.invalid)
		return creek.emit_state.failEmit(state, "`error defer` is not valid in a `void`-returning function");
	if (retInfo.kind == ErrorDeferKind.predicateOnly) {
		if (errBindNode == ecrs.registry.invalidEntity || !isPredicateErrorDeferBody(state, deferNode))
			return creek.emit_state.failEmit(state, "`error defer` on a non-error return type requires a return-value predicate, e.g. `error defer (auto rc) if (rc < 0) { ... }`, or an `operator error` return type");
		return true;
	}
	if (errBindNode != ecrs.registry.invalidEntity && (!retInfo.isResult || retInfo.errType == creek.types.invalidType))
		return creek.emit_state.failEmit(state, "`error defer (e)` error binding requires a `creek::Result(T, E)` or `operator error -> creek::Option(E)` return type with non-`void` error payload");
	return true;
}

/// Parses and validates an `or_error_bind` CST node (`(auto e)`, `(const auto e)`, `(Err e)`) against `errType`.
package bool parseErrorBindNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bindNode, creek.types.TypeId errType, ref const(char)[] nameOut, ref bool isConstOut, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable identNode = creek.emit_types.findDirectChild(state, bindNode, rules.identifier);
	if (identNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed error binding: expected identifier");
	nameOut = creek.emit_types.extractIdentifierText(state, identNode);
	immutable bindSpan = parse.cst.spanOf(*state.store, bindNode);
	immutable identSpan = parse.cst.spanOf(*state.store, identNode);
	const fullText = parse.cst.textOf(*state.store, state.cstRoot, bindNode);
	immutable prefixLen = identSpan.startByte > bindSpan.startByte ? identSpan.startByte - bindSpan.startByte : 0;
	if (prefixLen == 0 || prefixLen > fullText.length)
		return creek.emit_state.failEmit(state, "malformed error binding type");
	const(char)[] rawPrefix = fullText[0 .. prefixLen];
	if (rawPrefix.length > 0 && rawPrefix[0] == '(') rawPrefix = rawPrefix[1 .. $];
	size_t start = 0;
	while (start < rawPrefix.length && (rawPrefix[start] == ' ' || rawPrefix[start] == '\t' || rawPrefix[start] == '\n' || rawPrefix[start] == '\r')) ++start;
	size_t end = rawPrefix.length;
	while (end > start && (rawPrefix[end - 1] == ' ' || rawPrefix[end - 1] == '\t' || rawPrefix[end - 1] == '\n' || rawPrefix[end - 1] == '\r')) --end;
	const typeText = rawPrefix[start .. end];
	if (typeText == "auto") {
		isConstOut = false;
		return true;
	}
	if (fp.string.startsWith(typeText, "const") && typeText.length > 5 && (typeText[5] == ' ' || typeText[5] == '\t')) {
		size_t aStart = 5;
		while (aStart < typeText.length && (typeText[aStart] == ' ' || typeText[aStart] == '\t')) ++aStart;
		if (typeText[aStart .. $] == "auto") {
			isConstOut = true;
			return true;
		}
	}
	auto parsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, typeText, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
	if (!parsed.ok) return creek.emit_state.failEmit(state, "invalid type in error binding");
	immutable savedRoot = state.cstRoot;
	state.cstRoot = parsed.root;
	scope(exit) state.cstRoot = savedRoot;
	immutable tnNode = creek.emit_types.findDirectChild(state, parsed.root, rules.typeName);
	immutable resolvedType = creek.emit_types.resolveTypeName(state, tnNode, depth + 1);
	if (resolvedType == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "unresolved type in error binding");
	if (resolvedType != errType)
		return creek.emit_state.failEmit(state, "explicit error binding type does not match `Result` error payload type");
	immutable specNode = creek.emit_types.findDirectChild(state, tnNode, rules.specifierQualifierList);
	immutable spec = specNode != ecrs.registry.invalidEntity ? creek.emit_types.resolveDeclSpecifiers(state, specNode, depth + 1) : creek.emit_types.DeclSpecResult.init;
	isConstOut = spec.isConst && creek.types.typeOf(*state.types, resolvedType).kind != creek.types.TypeKind.pointer;
	return true;
}

private bool emitErrorDeferGuardBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId deferNode, ecrs.registry.EntityId errBindNode, size_t depth) @trusted {
	if (state.deducingReturnType || state.errDeferFailedSlot == doir.core.strings.unnamed)
		return true;
	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable boolDoir = creek.emit_state.emitTypeName(state, boolType);
	immutable failedBool = creek.emit_state.emitUnaryCall(state, boolDoir, "std.pointers.load", state.errDeferFailedSlot);
	immutable isErr = creek.emit_state.emitToU1(state, failedBool, boolType);
	immutable outerThen = creek.emit_state.freshName(state, "_ed_t_");
	immutable outerElse = creek.emit_state.freshName(state, "_ed_e_");
	immutable thenId = doir.core.builders.pushBlock(state.activeBlock, outerThen, doir.core.strings.intern(*state.strings, "block")).block;
	immutable elseId = doir.core.builders.pushBlock(state.activeBlock, outerElse, doir.core.strings.intern(*state.strings, "block")).block;
	if (thenId == ecrs.registry.invalidEntity || elseId == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `error defer` branch");

	immutable savedBlk = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = elseId;
	immutable elseOk = emitNothingBlockResult(state);
	state.activeBlock.block = thenId;
	state.blockTerminated = false;
	bool thenOk = emitErrorDeferBoundBody(state, deferNode, errBindNode, depth + 1);
	if (thenOk && !state.blockTerminated) thenOk = emitNothingBlockResult(state);
	state.activeBlock.block = savedBlk;
	state.blockTerminated = savedTerm;
	if (!elseOk || !thenOk) return false;
	immutable doir.core.strings.StringId[3] ifArgs = [isErr, outerThen, outerElse];
	return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) != ecrs.registry.invalidEntity;
}

private bool emitErrorDeferBoundBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId deferNode, ecrs.registry.EntityId errBindNode, size_t depth) @trusted {
	if (errBindNode == ecrs.registry.invalidEntity)
		return emitPlainDeferBody(state, deferNode, depth + 1);
	const(char)[] bindName;
	bool isConst = false;
	if (!parseErrorBindNode(state, errBindNode, state.errDeferErrType, bindName, isConst, depth + 1))
		return false;
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	immutable errDoir = creek.types.ensureDoirType(*state.types, state.errDeferErrType, state.typesBlock, *state.strings);
	immutable errPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, state.errDeferErrType), state.typesBlock, *state.strings);
	immutable loadedErr = creek.emit_state.emitUnaryCall(state, errDoir, "std.pointers.load", state.errDeferErrSlot);
	immutable localSlot = creek.emit_state.emitUnaryCall(state, errPtrDoir, "std.stack.allocate", errDoir);
	if (localSlot == doir.core.strings.refused
		|| creek.emit_state.emitBinaryCall(state, errDoir, "std.pointers.store", localSlot, loadedErr) == doir.core.strings.refused)
		return false;
	creek.emit_state.SymbolEntry sym;
	const nCopy = fp.string.clone(bindName);
	const dCopy = fp.string.clone(doir.core.strings.text(*state.strings, localSlot));
	if (nCopy.isNull || dCopy.isNull) {
		if (!nCopy.isNull) { auto owned = cast(fp.string.String) nCopy.get; fp.string.free(owned); }
		if (!dCopy.isNull) { auto owned = cast(fp.string.String) dCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory binding `error defer` error variable");
	}
	sym.name = cast(fp.string.String) nCopy.get;
	sym.doirName = cast(fp.string.String) dCopy.get;
	sym.typeId = state.errDeferErrType;
	sym.kind = creek.emit_state.SymbolKind.localSlot;
	sym.isConst = isConst;
	sym.doirMaterialized = true;
	if (creek.emit_state.registerSymbol(state, sym) is null) return false;
	return emitPlainDeferBody(state, deferNode, depth + 1);
}

/// Records whether returning `retVal` succeeds (leaving `error defer` disarmed) or fails (arming `error defer` and capturing the error payload).
package bool emitErrorDeferRecordReturn(ref creek.emit_state.EmitState state, doir.core.strings.StringId retVal, creek.types.TypeId retType) {
	if (state.errDeferFailedSlot == doir.core.strings.unnamed || state.deducingReturnType) return true;
	const retInfo = classifyErrorDeferReturnType(state, retType);
	if (retInfo.kind == ErrorDeferKind.invalid) return true;
	if (retInfo.kind == ErrorDeferKind.predicateOnly) {
		if (!storeBoolConstIntoSlot(state, state.errDeferFailedSlot, 1)) return false;
		if (state.errDeferErrSlot == doir.core.strings.unnamed) return true;
		immutable valDoir = creek.types.ensureDoirType(*state.types, retType, state.typesBlock, *state.strings);
		return creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", state.errDeferErrSlot, retVal) != doir.core.strings.refused;
	}
	immutable valDoir = creek.types.ensureDoirType(*state.types, retType, state.typesBlock, *state.strings);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, retType), state.typesBlock, *state.strings);
	immutable tmpSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", valDoir);
	if (tmpSlot == doir.core.strings.refused
		|| creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", tmpSlot, retVal) == doir.core.strings.refused)
		return false;
	if (retInfo.kind == ErrorDeferKind.customError)
		return emitErrorDeferRecordCustom(state, tmpSlot, retType, retInfo.proto);

	const info = &creek.types.typeOf(*state.types, retType);
	immutable tagType = info.fields[0].fieldType;
	immutable tagDoir = creek.emit_state.emitTypeName(state, tagType);
	immutable tagPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, tagType));
	immutable tagAddr = creek.emit_state.emitBinaryCall(state, tagPtrDoir, "std.types.field_pointer", tmpSlot, creek.emit_state.ensureFieldEntity(state, retType, 0));
	immutable loadedTag = creek.emit_state.emitUnaryCall(state, tagDoir, "std.pointers.load", tagAddr);
	immutable okTagVal = creek.emit_state.emitRuntimeInteger(state, tagType, cast(ulong) info.variants[retInfo.okIndex].tagValue, creek.emit_state.SignKind.positive);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable isErr = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_not_equal", loadedTag, okTagVal);
	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable boolDoir = creek.emit_state.emitTypeName(state, boolType);
	immutable errBool = creek.emit_state.emitUnaryCall(state, boolDoir, "std.numbers.widen", isErr);
	if (creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", state.errDeferFailedSlot, errBool) == doir.core.strings.refused)
		return false;
	if (state.errDeferErrSlot == doir.core.strings.unnamed || !retInfo.isResult)
		return true;
	return emitErrorDeferCapturePayload(state, tmpSlot, retType, retInfo.failIndex, isErr);
}

private bool emitErrorDeferRecordCustom(ref creek.emit_state.EmitState state, doir.core.strings.StringId tmpSlot, creek.types.TypeId retType, ref const creek.emit_operator.ErrorProtocolInfo proto) {
	auto recvVal = creek.emit_state.EmittedValue(tmpSlot, retType, true, false, true);
	recvVal.isConst = true;
	immutable probeVal = creek.emit_operator.emitErrorProtocolProbe(state, proto, recvVal, 0);
	if (!probeVal.valid) return false;
	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable boolDoir = creek.emit_state.emitTypeName(state, boolType);
	if (proto.probeKind == creek.emit_operator.ErrorProbeKind.bool_) {
		immutable isErr = creek.emit_state.emitToU1(state, probeVal.doirName, probeVal.typeId);
		immutable errBool = creek.emit_state.emitUnaryCall(state, boolDoir, "std.numbers.widen", isErr);
		return creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", state.errDeferFailedSlot, errBool) != doir.core.strings.refused;
	}
	immutable probeSlot = creek.emit_slice.materializeRecordSlot(state, probeVal);
	if (!probeSlot.valid) return false;
	immutable optShape = creek.emit_slice.classifyTryWrapper(*state.types, proto.probeReturnType);
	const optInfo = &creek.types.typeOf(*state.types, proto.probeReturnType);
	immutable tagType = optInfo.fields[0].fieldType;
	immutable tagDoir = creek.emit_state.emitTypeName(state, tagType);
	immutable tagPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, tagType));
	immutable tagAddr = creek.emit_state.emitBinaryCall(state, tagPtrDoir, "std.types.field_pointer", probeSlot.doirName, creek.emit_state.ensureFieldEntity(state, proto.probeReturnType, 0));
	immutable loadedTag = creek.emit_state.emitUnaryCall(state, tagDoir, "std.pointers.load", tagAddr);
	immutable valTagVal = creek.emit_state.emitRuntimeInteger(state, tagType, cast(ulong) optInfo.variants[optShape.okIdx].tagValue, creek.emit_state.SignKind.positive);
	immutable isErr = creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.integer.is_equal", loadedTag, valTagVal);
	immutable errBool = creek.emit_state.emitUnaryCall(state, boolDoir, "std.numbers.widen", isErr);
	if (creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", state.errDeferFailedSlot, errBool) == doir.core.strings.refused)
		return false;
	if (state.errDeferErrSlot == doir.core.strings.unnamed) return true;
	return emitErrorDeferCapturePayload(state, probeSlot.doirName, proto.probeReturnType, optShape.okIdx, isErr);
}

private bool emitErrorDeferCapturePayload(ref creek.emit_state.EmitState state, doir.core.strings.StringId tmpSlot, creek.types.TypeId retType, size_t failIdx, doir.core.strings.StringId isErr) {
	immutable capThen = creek.emit_state.freshName(state, "_edcap_t_");
	immutable capElse = creek.emit_state.freshName(state, "_edcap_e_");
	immutable thenId = doir.core.builders.pushBlock(state.activeBlock, capThen, doir.core.strings.intern(*state.strings, "block")).block;
	immutable elseId = doir.core.builders.pushBlock(state.activeBlock, capElse, doir.core.strings.intern(*state.strings, "block")).block;
	if (thenId == ecrs.registry.invalidEntity || elseId == ecrs.registry.invalidEntity)
		return false;

	immutable savedBlk = state.activeBlock.block;
	state.activeBlock.block = elseId;
	immutable elseOk = emitNothingBlockResult(state);
	state.activeBlock.block = thenId;
	const info = &creek.types.typeOf(*state.types, retType);
	immutable payUnionType = info.payloadUnionType;
	immutable errType = info.variants[failIdx].payloadType;
	immutable payFieldIdx = creek.types.findField(*state.types, payUnionType, fp.string.slice(info.variants[failIdx].payloadFieldName));
	immutable payUnionPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, payUnionType));
	immutable payUnionAddr = creek.emit_state.emitBinaryCall(state, payUnionPtrDoir, "std.types.field_pointer", tmpSlot, creek.emit_state.ensureFieldEntity(state, retType, 1));
	immutable errDoir = creek.emit_state.emitTypeName(state, errType);
	immutable errPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, errType));
	immutable errAddr = creek.emit_state.emitBinaryCall(state, errPtrDoir, "std.types.field_pointer", payUnionAddr, creek.emit_state.ensureFieldEntity(state, payUnionType, payFieldIdx));
	immutable errVal = creek.emit_state.emitUnaryCall(state, errDoir, "std.pointers.load", errAddr);
	immutable thenOk = creek.emit_state.emitBinaryCall(state, errDoir, "std.pointers.store", state.errDeferErrSlot, errVal) != doir.core.strings.refused
		&& emitNothingBlockResult(state);
	state.activeBlock.block = savedBlk;
	if (!elseOk || !thenOk) return false;
	immutable doir.core.strings.StringId[3] ifArgs = [isErr, capThen, capElse];
	return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) != ecrs.registry.invalidEntity;
}

private size_t resolveJumpTarget(ref const creek.emit_state.EmitState state, const(char)[] jumpLabel, bool isBreak) {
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
			if (kind == creek.emit_state.LoopKind.valueBlock) continue;
			return index - 1;
		}
		if (kind != creek.emit_state.LoopKind.switchStmt && kind != creek.emit_state.LoopKind.patternSwitch && kind != creek.emit_state.LoopKind.valueBlock)
			return index - 1;
	}
	return fp.pointer.notFound;
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating and storing a `break expr;` or `continue expr;` value
private bool storeYieldIntoSlot(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, doir.core.strings.StringId slotId, creek.types.TypeId targetType, size_t depth) {
	immutable bracedNode = creek.emit_init.findTargetBracedNode(state, exprNode);
	immutable savedExpected = state.expectedTargetType;
	state.expectedTargetType = targetType;
	immutable yieldedVal = bracedNode != ecrs.registry.invalidEntity
		? creek.emit_init.emitTargetBracedValue(state, targetType, bracedNode, depth + 1)
		: creek.emit_expr.emitExpression(state, exprNode, depth + 1);
	state.expectedTargetType = savedExpected;
	if (!yieldedVal.valid) return false;
	immutable conv = creek.emit_lambda.convertArgPreservingFnRef(state, yieldedVal, targetType, exprNode);
	if (conv == doir.core.strings.refused) return false;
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
