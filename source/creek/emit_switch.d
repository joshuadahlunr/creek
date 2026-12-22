/// Creek `=>` pattern `switch` and `comptime switch` lowering (`CK-SwitchExpr`, `CK-SwitchMix`, `CK-SwitchBreak`, `CK-SwitchExhaustive`, `CK-SwitchComptime`).
module creek.emit_switch;

static import creek.driver;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_init;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_reflect;
static import creek.emit_slice;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public types & entry points ---------------------------------------------

/// Position in which a `=>` `switch` appears.
enum SwitchContext : ubyte {
	statement = 0, /// Statement position (`void` permitted; non-enum switches need not be exhaustive).
	expression = 1, /// Expression position (must yield a unified value unless all arms diverge; must be exhaustive).
}

/// Evaluation stage selection for `emitSwitchExpr` and `inferSwitchExprType`.
enum SwitchStage : ubyte {
	autoDetect = 0, /// Inspect `node`'s leading token for `comptime` / `_Comptime`.
	forcedComptime = 1, /// Treat `node` as `comptime switch` (when wrapped inside a `comptime_statement`).
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning subtree for `comptime switch`
/// Returns true when the CST subtree rooted at `node` contains a `comptime switch` (`CK-SwitchComptime`).
///
/// Params:
///   state = Emitter state.
///   node = CST entity to scan.
///   depth = Recursion depth counter.
///
/// Returns: True if any descendant is a `comptime switch` expression.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!subtreeContainsComptimeSwitch(state, ecrs.registry.invalidEntity));
/// ---
bool subtreeContainsComptimeSwitch(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.switchExpression && isComptimeSwitchNode(state, node))
		return true;
	if (rule == rules.comptimeStatement && creek.emit_types.findDirectChild(state, node, rules.switchExpression) != ecrs.registry.invalidEntity)
		return true;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (subtreeContainsComptimeSwitch(state, child, depth + 1)) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a Creek `=>` `switch` or `comptime switch`
/// Lowers a `switch_expression` CST node in statement or expression position (`CK-SwitchExpr`, `CK-SwitchComptime`).
///
/// Params:
///   state = Emitter state.
///   node = `switch_expression` CST entity.
///   expectedType = Optional destination type hint (`invalidType` if unconstrained).
///   context = Whether the `switch` sits in statement or expression position.
///   depth = Recursion depth counter.
///   stage = Whether `comptime` was already consumed by an enclosing `comptime_statement`.
///
/// Returns: Emitted result value (`valid == true` on success).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitSwitchExpr(state, ecrs.registry.invalidEntity, creek.types.invalidType, SwitchContext.expression).valid);
/// ---
creek.emit_state.EmittedValue emitSwitchExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, SwitchContext context, size_t depth = 0, SwitchStage stage = SwitchStage.autoDetect) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek) {
		cast(void) creek.emit_state.failEmit(state, "`switch` with `=>` arms requires Creek dialect (CK-SwitchExpr)");
		return creek.emit_state.EmittedValue.init;
	}
	if (stage == SwitchStage.forcedComptime || isComptimeSwitchNode(state, node))
		return emitComptimeSwitch(state, node, expectedType, context, depth);
	return emitRuntimePatternSwitch(state, node, expectedType, context, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, inferring the result type of a `=>` `switch` or `comptime switch`
/// Infers the canonical result `TypeId` of a `switch_expression` CST node without emitting IR (`CK-SwitchExpr`).
///
/// Params:
///   state = Emitter state.
///   node = `switch_expression` CST entity.
///   depth = Recursion depth counter.
///   stage = Whether `comptime` was already consumed by an enclosing `comptime_statement`.
///
/// Returns: Unified non-diverging arm `TypeId`, `void` if all arms diverge, or `invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(inferSwitchExprType(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId inferSwitchExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0, SwitchStage stage = SwitchStage.autoDetect) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	if (stage == SwitchStage.forcedComptime || isComptimeSwitchNode(state, node))
		return inferComptimeSwitchType(state, node, depth);

	const rules = &state.grammar.rules;
	immutable scopedInit = creek.emit_types.findDirectChild(state, node, rules.scopedCondInit);
	immutable initNode = scopedInit != ecrs.registry.invalidEntity ? creek.emit_types.findDirectChild(state, scopedInit, rules.forInit) : ecrs.registry.invalidEntity;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.patternSwitchBody);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	bool pushedScope = false;
	if (initNode != ecrs.registry.invalidEntity) {
		if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
		pushedScope = true;
		creek.emit_types.registerSpeculativeInit(state, initNode, depth + 1);
	}
	scope(exit) { if (pushedScope) creek.emit_state.popScope(state); }

	immutable scrutType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, exprNode, depth + 1));
	immutable scrutIsConst = inferScrutineeIsConst(state, exprNode, depth + 1);
	fp.dynarray.DynamicArray!SwitchArmParts arms;
	scope(exit) fp.dynarray.free(arms);
	if (!collectPatternArms(state, bodyNode, arms, false)) return creek.types.invalidType;

	creek.types.TypeId unified = creek.types.invalidType;
	foreach (ref arm; fp.dynarray.slice(arms)) {
		immutable armType = inferOnePatternArmType(state, arm, scrutType, scrutIsConst, depth + 1);
		if (armType != creek.types.invalidType)
			unified = creek.emit_types.unifyBranchTypes(*state.types, unified, armType);
	}
	return unified != creek.types.invalidType ? unified : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a switch scrutinee expression is const-qualified
private bool inferScrutineeIsConst(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.unaryExpression) {
		const raw = creek.emit_types.cstTrimmedText(state, node);
		if (raw.length > 1 && raw[0] == '*') {
			foreach (child; parse.cst.childrenOf(*state.store, node)) {
				immutable ptrType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, child, depth + 1));
				if (ptrType == creek.types.invalidType) continue;
				const info = &creek.types.typeOf(*state.types, ptrType);
				return info.kind == creek.types.TypeKind.pointer
					&& (cast(ubyte) info.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
			}
		}
		return false;
	}
	if (rule == rules.identifier || rule == rules.qualifiedIdentifier) {
		const identText = creek.emit_types.extractIdentifierText(state, node);
		const sym = fp.string.contains(identText, "::")
			? creek.emit_ns.lookupQualifiedSymbol(state, identText)
			: creek.emit_state.lookupSymbol(state, identText);
		return sym !is null && sym.isConst;
	}
	ecrs.registry.EntityId singleChild = ecrs.registry.invalidEntity;
	size_t childCount = 0;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		singleChild = child;
		++childCount;
	}
	if (childCount == 1)
		return inferScrutineeIsConst(state, singleChild, depth + 1);
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, folding `comptime switch` or constant `=>` `switch` in constant expressions
/// Evaluates a `switch_expression` at compile time for `static_assert`, array bounds, and `comptime` variables (`CK-SwitchComptime`).
///
/// Params:
///   state = Emitter state.
///   node = `switch_expression` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Folded `ConstantValue`, or `ConstantKind.invalid` if not constant.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.emit_types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(evalConstantSwitch(state, ecrs.registry.invalidEntity).kind == creek.emit_types.ConstantKind.invalid);
/// ---
creek.emit_types.ConstantValue evalConstantSwitch(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	creek.emit_types.ConstantValue invalid;
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return invalid;
	const rules = &state.grammar.rules;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.patternSwitchBody);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return invalid;

	fp.dynarray.DynamicArray!SwitchArmParts arms;
	scope(exit) fp.dynarray.free(arms);
	if (!collectPatternArms(state, bodyNode, arms, true)) return invalid;

	ComptimeScrutinee scrutinee;
	scope(exit) freeComptimeScrutinee(scrutinee);
	if (!evalComptimeScrutinee(state, exprNode, scrutinee, depth + 1)) return invalid;

	size_t matchedIndex = fp.pointer.notFound;
	fp.dynarray.DynamicArray!ComptimeBinding bindings;
	scope(exit) freeComptimeBindings(bindings);
	if (!findMatchingComptimeArm(state, fp.dynarray.slice(arms), scrutinee, matchedIndex, bindings, depth + 1))
		return invalid;
	if (matchedIndex == fp.pointer.notFound) return invalid;

	if (!creek.emit_state.pushScope(state)) return invalid;
	scope(exit) creek.emit_state.popScope(state);
	if (!registerComptimeBindings(state, fp.dynarray.slice(bindings))) return invalid;
	immutable bodyExpr = unwrapArmBodyInner(state, arms[matchedIndex].bodyNode);
	return creek.emit_types.evaluateConstantExpr(state, bodyExpr, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating `comptime switch` in `comptime type` position
/// Evaluates a `comptime switch` whose arm bodies produce Creek `type` values (`CK-SwitchComptime`).
///
/// Params:
///   state = Emitter state.
///   node = `switch_expression` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Resolved canonical `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(evalTypeSwitchExpr(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId evalTypeSwitchExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	const rules = &state.grammar.rules;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.patternSwitchBody);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	fp.dynarray.DynamicArray!SwitchArmParts arms;
	scope(exit) fp.dynarray.free(arms);
	if (!collectPatternArms(state, bodyNode, arms, true)) return creek.types.invalidType;

	ComptimeScrutinee scrutinee;
	scope(exit) freeComptimeScrutinee(scrutinee);
	if (!evalComptimeScrutinee(state, exprNode, scrutinee, depth + 1)) return creek.types.invalidType;

	size_t matchedIndex = fp.pointer.notFound;
	fp.dynarray.DynamicArray!ComptimeBinding bindings;
	scope(exit) freeComptimeBindings(bindings);
	if (!findMatchingComptimeArm(state, fp.dynarray.slice(arms), scrutinee, matchedIndex, bindings, depth + 1))
		return creek.types.invalidType;
	if (matchedIndex == fp.pointer.notFound) {
		cast(void) creek.emit_state.failEmit(state, "non-exhaustive `constexpr switch`: no arm matched (CK-SwitchExhaustive)");
		return creek.types.invalidType;
	}
	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	if (!registerComptimeBindings(state, fp.dynarray.slice(bindings))) return creek.types.invalidType;
	immutable bodyExpr = unwrapArmBodyInner(state, arms[matchedIndex].bodyNode);
	return creek.emit_comptime.resolveTypeExpression(state, bodyExpr, depth + 1);
}

/// Evaluates a top-level or struct-member `constexpr switch` (`comptime_switch_top` / `comptime_member_switch`) and returns the matched arm body node.
/// Any comptime pattern bindings from the winning arm are registered in the caller's active scope.
///
/// Params:
///   state = Emitter state.
///   node = `comptime_switch_top` or `comptime_member_switch` CST entity.
///   armRule = Rule id for arm nodes (`comptimeTopSwitchArm` or `comptimeMemberSwitchArm`).
///   selectedOut = Receives the selected arm body CST entity, or `invalidEntity` if no arm matched.
///   depth = Recursion depth counter.
///
/// Returns: True on success (including no match), or false on diagnostic/allocation error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// static import parse.grammar;
/// creek.emit_state.EmitState state;
/// auto selected = ecrs.registry.invalidEntity;
/// assert(selectComptimeSpliceArm(state, ecrs.registry.invalidEntity, parse.grammar.invalidRule, selected));
/// assert(selected == ecrs.registry.invalidEntity);
/// ---
bool selectComptimeSpliceArm(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, parse.grammar.RuleId armRule, ref ecrs.registry.EntityId selectedOut, size_t depth = 0) @trusted {
	selectedOut = ecrs.registry.invalidEntity;
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	if (exprNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed `constexpr switch`");

	fp.dynarray.DynamicArray!SwitchArmParts arms;
	scope(exit) fp.dynarray.free(arms);
	if (!collectSpliceSwitchArms(state, node, armRule, arms)) return false;

	ComptimeScrutinee scrutinee;
	scope(exit) freeComptimeScrutinee(scrutinee);
	if (!evalComptimeScrutinee(state, exprNode, scrutinee, depth + 1)) return false;

	size_t matchedIndex = fp.pointer.notFound;
	fp.dynarray.DynamicArray!ComptimeBinding bindings;
	scope(exit) freeComptimeBindings(bindings);
	if (!findMatchingComptimeArm(state, fp.dynarray.slice(arms), scrutinee, matchedIndex, bindings, depth + 1))
		return false;
	if (matchedIndex == fp.pointer.notFound) return true;
	if (!registerComptimeBindings(state, fp.dynarray.slice(bindings))) return false;
	selectedOut = arms[matchedIndex].bodyNode;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `case pat [if (g)] = expr [&& g...]` condition check for `if`/`while (case ...)`
/// Evaluates `patCondNode`'s scrutinee and emits pattern dispatch jumping to `failLabel` on mismatch (or `matchLabel` on OR match).
package bool emitPatternCondCheck(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patCondNode, ref creek.emit_state.EmittedValue scrutOut, ref ecrs.registry.EntityId patListOut, doir.core.strings.StringId matchLabel, doir.core.strings.StringId failLabel, size_t depth) @trusted {
	if (patCondNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "malformed pattern condition");
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek)
		return creek.emit_state.failEmit(state, "`if`/`while (case ... = ...)` requires Creek dialect");
	ecrs.registry.EntityId scrutExpr = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) ignoredGuards;
	scope(exit) fp.dynarray.free(ignoredGuards);
	if (!extractPatternCondParts(state, patCondNode, patListOut, scrutExpr, ignoredGuards))
		return creek.emit_state.failEmit(state, "malformed `case` pattern condition");
	if (!emitRuntimeScrutinee(state, scrutExpr, scrutOut, depth + 1)) return false;
	fp.dynarray.DynamicArray!CoveredRange ignoredCov;
	scope(exit) fp.dynarray.free(ignoredCov);
	if (!validatePatternList(state, patListOut, scrutOut.typeId, false, ignoredCov, depth + 1).ok)
		return false;
	return emitPatternListDispatch(state, patListOut, scrutOut, matchLabel, failLabel, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating `if (guard)` and trailing `&& guard` clauses on `if`/`while (case ...)`
/// Evaluates any guard expressions attached to `patCondNode` with pattern variables already in scope, jumping to `failLabel` when false.
package bool emitPatternCondGuards(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patCondNode, doir.core.strings.StringId failLabel, size_t depth) @trusted {
	if (patCondNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	ecrs.registry.EntityId patList = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId scrutExpr = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) guards;
	scope(exit) fp.dynarray.free(guards);
	if (!extractPatternCondParts(state, patCondNode, patList, scrutExpr, guards)) return true;
	foreach (guardNode; fp.dynarray.slice(guards)) {
		if (!emitGuardCheck(state, guardNode, failLabel, depth + 1)) return false;
	}
	return true;
}

private bool extractPatternCondParts(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId patCondNode, ref ecrs.registry.EntityId patListOut, ref ecrs.registry.EntityId scrutExprOut, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) guardsOut) @trusted {
	const rules = &state.grammar.rules;
	patListOut = creek.emit_types.findDirectChild(state, patCondNode, rules.switchPatternList);
	if (patListOut == ecrs.registry.invalidEntity) return false;
	ecrs.registry.EntityId[2] exprs;
	size_t exprCount = 0;
	foreach (child; parse.cst.childrenOf(*state.store, patCondNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.expression && exprCount < 2)
			exprs[exprCount++] = child;
	}
	if (exprCount == 0) return false;
	if (exprCount == 2) {
		if (!fp.dynarray.pushBack(guardsOut, exprs[0])) return false;
		scrutExprOut = exprs[1];
	} else {
		scrutExprOut = exprs[0];
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, binding pattern variables for `if`/`while (case pat = expr)`
/// Binds pattern variables from `patListNode` against `scrutVal` into the caller's active scope.
package bool emitBindPatternVars(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patListNode, const creek.emit_state.EmittedValue scrutVal, size_t depth) @trusted {
	if (patListNode == ecrs.registry.invalidEntity) return true;
	return emitBindPatternListVars(state, patListNode, scrutVal, depth, PatternBindMutability.mutable_);
}

// bounded: `creek.emit_state.maxEmitDepth`, registering speculative pattern bindings for `if`/`while (case ...)` type inference
/// Speculatively registers bindings introduced by `patCondNode` in the active temporary scope.
package void registerPatternCondInference(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patCondNode, size_t depth) @trusted {
	if (patCondNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	ecrs.registry.EntityId patListNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId scrutExpr = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) ignoredGuards;
	scope(exit) fp.dynarray.free(ignoredGuards);
	if (!extractPatternCondParts(state, patCondNode, patListNode, scrutExpr, ignoredGuards)) return;
	immutable scrutType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, scrutExpr, depth + 1));
	if (scrutType != creek.types.invalidType)
		registerInferenceBindings(state, patListNode, scrutType, inferScrutineeIsConst(state, scrutExpr, depth + 1), depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, registering speculative bindings for `auto { .x, .y } = expr`
/// Speculatively registers struct destructuring bindings in the active temporary scope for type inference.
package void registerDestructuringInference(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth) @trusted {
	if (declNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	immutable structPat = creek.emit_types.findDirectChild(state, declNode, rules.structPattern);
	immutable exprNode = creek.emit_types.findDirectChild(state, declNode, rules.expression);
	if (structPat == ecrs.registry.invalidEntity || exprNode == ecrs.registry.invalidEntity) return;
	immutable rhsType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, exprNode, depth + 1));
	if (rhsType != creek.types.invalidType && creek.types.typeOf(*state.types, rhsType).kind == creek.types.TypeKind.record)
		registerStructPatternInference(state, structPat, rhsType, inferScrutineeIsConst(state, exprNode, depth + 1), depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, registering speculative struct pattern bindings from a resolved record type
/// Speculatively registers struct pattern bindings from `structPat` against resolved `recordType` in the active inference scope.
package void registerStructPatternInferencePublic(ref creek.emit_state.EmitState state, ecrs.registry.EntityId structPat, creek.types.TypeId recordType, size_t depth) @trusted {
	if (structPat == ecrs.registry.invalidEntity || recordType == creek.types.invalidType || depth >= creek.emit_state.maxEmitDepth) return;
	if (creek.types.typeOf(*state.types, recordType).kind == creek.types.TypeKind.record)
		registerStructPatternInference(state, structPat, recordType, false, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, binding an irrefutable struct destructuring pattern against an already-emitted record value
/// Validates and binds an irrefutable struct destructuring pattern `structPat` against already-emitted record value `rhsVal`.
package bool emitStructDestructuringValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId headerNode, ecrs.registry.EntityId structPat, creek.emit_state.EmittedValue rhsVal, size_t depth) @trusted {
	if (headerNode == ecrs.registry.invalidEntity || structPat == ecrs.registry.invalidEntity || !rhsVal.valid || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "malformed struct destructuring binding");
	DestructMutSpec mutSpec;
	if (!resolveDestructuringMutability(state, headerNode, structPat, mutSpec))
		return false;
	if (mutSpec.explicitConst) rhsVal.isConst = true;
	immutable validOut = validateStructPattern(state, structPat, rhsVal.typeId, false, depth + 1);
	if (!validOut.ok) return false;
	if (!validOut.flag)
		return creek.emit_state.failEmit(state, "refutable pattern in struct destructuring declaration; use `if (case ... = expr)` instead");
	return emitBindStructPatternVars(state, structPat, rhsVal, mutSpec.defaultMut, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `auto { .x, .y = b } = expr` struct destructuring declarations
/// Lowers a Creek `destructuring_declaration` (`[const|mutable] auto { .x, ... } = expr`).
package bool emitStructDestructuringDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth) @trusted {
	if (declNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "malformed struct destructuring declaration");
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek)
		return creek.emit_state.failEmit(state, "struct destructuring declaration requires Creek dialect");
	const rules = &state.grammar.rules;
	immutable structPat = creek.emit_types.findDirectChild(state, declNode, rules.structPattern);
	immutable exprNode = creek.emit_types.findDirectChild(state, declNode, rules.expression);
	if (structPat == ecrs.registry.invalidEntity || exprNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed struct destructuring declaration");

	creek.emit_state.EmittedValue rhsVal;
	immutable savedAllowDiv = state.allowDivergingOr;
	state.allowDivergingOr = true;
	immutable scrutOk = emitRuntimeScrutinee(state, exprNode, rhsVal, depth + 1);
	state.allowDivergingOr = savedAllowDiv;
	if (!scrutOk) return false;
	return emitStructDestructuringValue(state, declNode, structPat, rhsVal, depth);
}

private struct DestructMutSpec {
	PatternBindMutability defaultMut = PatternBindMutability.immutable_;
	bool explicitConst = false;
}

private bool resolveDestructuringMutability(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, ecrs.registry.EntityId structPat, ref DestructMutSpec specOut) @trusted {
	immutable declSpan = parse.cst.spanOf(*state.store, declNode);
	immutable patSpan = parse.cst.spanOf(*state.store, structPat);
	const fullText = parse.cst.textOf(*state.store, state.cstRoot, declNode);
	immutable prefixLen = patSpan.startByte > declSpan.startByte ? patSpan.startByte - declSpan.startByte : 0;
	const prefix = prefixLen <= fullText.length ? fullText[0 .. prefixLen] : "";
	immutable hasConst = hasKeywordToken(prefix, "const");
	specOut.explicitConst = hasConst;
	specOut.defaultMut = hasConst ? PatternBindMutability.immutable_ : PatternBindMutability.mutable_;
	return true;
}

private bool hasKeywordToken(const(char)[] text, const(char)[] kw) @safe {
	if (kw.length == 0 || text.length < kw.length) return false;
	for (size_t pos = 0; pos + kw.length <= text.length; ++pos) {
		if (text[pos .. pos + kw.length] != kw) continue;
		immutable leftOk = pos == 0 || !isIdentCharLocal(text[pos - 1]);
		immutable rightOk = pos + kw.length == text.length || !isIdentCharLocal(text[pos + kw.length]);
		if (leftOk && rightOk) return true;
	}
	return false;
}

private bool isIdentCharLocal(char byteChar) @safe {
	return (byteChar >= 'a' && byteChar <= 'z') || (byteChar >= 'A' && byteChar <= 'Z') || (byteChar >= '0' && byteChar <= '9') || byteChar == '_';
}

private bool collectSpliceSwitchArms(ref creek.emit_state.EmitState state, ecrs.registry.EntityId switchNode, parse.grammar.RuleId armRule, ref fp.dynarray.DynamicArray!SwitchArmParts armsOut) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, switchNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != armRule) continue;
		SwitchArmParts parts;
		parts.armNode = child;
		foreach (sub; parse.cst.childrenOf(*state.store, child)) {
			immutable subRule = parse.cst.syntaxNodeOf(*state.store, sub).ruleId;
			if (subRule == rules.switchPatternList) parts.patternListNode = sub;
			else if (subRule == rules.expression) parts.guardNode = sub;
			else if (subRule == rules.comptimeTopBlock || subRule == rules.externalDeclaration
				|| subRule == rules.comptimeMemberBlock || subRule == rules.memberDeclaration
				|| subRule == rules.comptimeEnumUnionBlock || subRule == rules.enumUnionMember)
				parts.bodyNode = sub;
		}
		parts.isDefault = parts.patternListNode == ecrs.registry.invalidEntity;
		if (!fp.dynarray.pushBack(armsOut, parts))
			return creek.emit_state.failEmit(state, "out of memory collecting `constexpr switch` arms");
	}
	return fp.dynarray.size(armsOut) > 0;
}


// --- internal data types -----------------------------------------------------

private struct SwitchArmParts {
	ecrs.registry.EntityId armNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId patternListNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId guardNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	bool isDefault = false;
}

private struct CoveredRange {
	long low = 0;
	long high = 0;
}

private enum ComptimeScrutKind : ubyte {
	invalid = 0,
	type_ = 1,
	integer = 2,
	floating = 3,
	string_ = 4,
}

private struct ComptimeScrutinee {
	ComptimeScrutKind kind = ComptimeScrutKind.invalid;
	creek.types.TypeId typeValue = creek.types.invalidType;
	creek.types.TypeId scrutType = creek.types.invalidType;
	creek.emit_types.ConstantValue constVal;
}

private struct FlagOutcome {
	bool ok = false;
	bool flag = false;
}

private enum PatternBindMutability : ubyte {
	immutable_ = 0,
	mutable_ = 1,
}

private struct PatternBindingMatch {
	bool matched = false;
	PatternBindMutability mutability = PatternBindMutability.mutable_;
	bool isPointerBind = false;
	bool isExplicitConst = false;
	const(char)[] name;
}

private bool isDottedOrQualifiedVariantText(const(char)[] text) @safe {
	return text.length > 0 && (text[0] == '.' || fp.string.contains(text, "::"));
}

private bool isCharSliceType(ref const creek.types.TypeTable types, creek.types.TypeId typeId) {
	if (typeId == creek.types.invalidType) return false;
	const info = creek.types.typeOf(types, typeId);
	if (info.kind != creek.types.TypeKind.slice || info.inner == creek.types.invalidType) return false;
	immutable innerKind = creek.types.typeOf(types, info.inner).kind;
	return innerKind == creek.types.TypeKind.char_ || innerKind == creek.types.TypeKind.schar || innerKind == creek.types.TypeKind.uchar;
}

private bool isCharPointerType(ref const creek.types.TypeTable types, creek.types.TypeId typeId) {
	if (typeId == creek.types.invalidType) return false;
	const info = creek.types.typeOf(types, typeId);
	if ((info.kind != creek.types.TypeKind.pointer && info.kind != creek.types.TypeKind.array) || info.inner == creek.types.invalidType)
		return false;
	immutable innerKind = creek.types.typeOf(types, info.inner).kind;
	return innerKind == creek.types.TypeKind.char_ || innerKind == creek.types.TypeKind.schar || innerKind == creek.types.TypeKind.uchar;
}

private struct RangeBoundsResult {
	bool ok = false;
	bool isExclusive = false;
	creek.emit_types.ConstantValue lowVal;
	creek.emit_types.ConstantValue highVal;
}

private void freeRangeBounds(ref RangeBoundsResult bounds) {
	creek.emit_types.freeConstantValue(bounds.lowVal);
	creek.emit_types.freeConstantValue(bounds.highVal);
	bounds = RangeBoundsResult.init;
}

private struct ComptimeBinding {
	fp.string.String name;
	creek.types.TypeId typeId = creek.types.invalidType;
	creek.emit_types.ConstantValue value;
}

private void freeComptimeScrutinee(ref ComptimeScrutinee scrutinee) {
	creek.emit_types.freeConstantValue(scrutinee.constVal);
	scrutinee = ComptimeScrutinee.init;
}

private void freeComptimeBindings(ref fp.dynarray.DynamicArray!ComptimeBinding bindings) {
	foreach (ref item; fp.dynarray.slice(bindings)) {
		fp.string.free(item.name);
		creek.emit_types.freeConstantValue(item.value);
	}
	fp.dynarray.free(bindings);
}


// --- arm extraction & basic syntax helpers -----------------------------------

private bool isComptimeSwitchNode(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	return fp.string.startsWith(raw, "constexpr");
}

private bool collectPatternArms(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bodyNode, ref fp.dynarray.DynamicArray!SwitchArmParts armsOut, bool reportErrors) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, bodyNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.switchMixedColonArm) {
			if (reportErrors)
				cast(void) creek.emit_state.failEmit(state, "cannot mix classic `:` and `=>` arms in the same `switch` (CK-SwitchMix)");
			return false;
		}
		if (childRule != rules.patternSwitchArm) continue;
		SwitchArmParts parts;
		parts.armNode = child;
		foreach (sub; parse.cst.childrenOf(*state.store, child)) {
			immutable subRule = parse.cst.syntaxNodeOf(*state.store, sub).ruleId;
			if (subRule == rules.switchPatternList) parts.patternListNode = sub;
			else if (subRule == rules.expression) parts.guardNode = sub;
			else if (subRule == rules.patternSwitchArmBody) parts.bodyNode = sub;
		}
		parts.isDefault = parts.patternListNode == ecrs.registry.invalidEntity;
		if (!fp.dynarray.pushBack(armsOut, parts)) {
			if (reportErrors) cast(void) creek.emit_state.failEmit(state, "out of memory collecting switch arms");
			return false;
		}
	}
	return fp.dynarray.size(armsOut) > 0;
}

private ecrs.registry.EntityId unwrapArmBodyInner(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId bodyNode) @trusted {
	if (bodyNode == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (state.grammar !is null && parse.cst.syntaxNodeOf(*state.store, bodyNode).ruleId == state.grammar.rules.structFieldPattern)
		return bodyNode;
	const kids = parse.cst.childrenOf(*state.store, bodyNode);
	return kids.length > 0 ? kids[0] : ecrs.registry.invalidEntity;
}

private void collectSwitchPatterns(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId patternListNode, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) patternsOut) @trusted {
	if (patternListNode == ecrs.registry.invalidEntity) return;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, patternListNode).ruleId == rules.structFieldPattern) {
		cast(void) fp.dynarray.pushBack(patternsOut, patternListNode);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, patternListNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.switchPattern)
			cast(void) fp.dynarray.pushBack(patternsOut, child);
	}
}

private bool isConstantIdentifierPattern(ref creek.emit_state.EmitState state, const(char)[] identText, creek.types.TypeId scrutType, ref creek.emit_types.ConstantValue constOut) {
	if (identText == "_" || identText.length == 0) return false;
	if (fp.string.contains(identText, "::")) {
		const found = creek.emit_state.lookupSymbol(state, identText);
		if (found !is null && (found.kind == creek.emit_state.SymbolKind.enumConstant || found.kind == creek.emit_state.SymbolKind.comptimeConstant || found.hasConstexprValue))
			return fillConstantFromSymbol(*found, constOut);
		return false;
	}
	const sym = creek.emit_state.lookupSymbol(state, identText);
	if (sym !is null && (sym.kind == creek.emit_state.SymbolKind.enumConstant || sym.kind == creek.emit_state.SymbolKind.comptimeConstant || sym.hasConstexprValue))
		return fillConstantFromSymbol(*sym, constOut);
	return lookupEnumMemberConstant(state, identText, scrutType, constOut);
}

private bool lookupEnumMemberConstant(ref const creek.emit_state.EmitState state, const(char)[] identText, creek.types.TypeId scrutType, ref creek.emit_types.ConstantValue constOut) {
	if (scrutType == creek.types.invalidType) return false;
	const enumInfo = &creek.types.typeOf(*state.types, scrutType);
	foreach (ref member; fp.dynarray.slice(enumInfo.enumMembers)) {
		if (fp.string.slice(member.name) == identText) {
			constOut.kind = creek.emit_types.ConstantKind.integer;
			constOut.typeId = scrutType;
			constOut.signedValue = member.value;
			return true;
		}
	}
	return false;
}

private bool fillConstantFromSymbol(ref const creek.emit_state.SymbolEntry sym, ref creek.emit_types.ConstantValue constOut) {
	constOut.typeId = sym.typeId;
	if (sym.hasStringConstant) {
		const copy = fp.string.clone(fp.string.slice(sym.comptimeStringVal));
		if (copy.isNull) return false;
		constOut.kind = creek.emit_types.ConstantKind.stringBytes;
		constOut.textValue = cast(fp.string.String) copy.get;
		return true;
	}
	if (sym.hasFloatConstant) {
		constOut.kind = creek.emit_types.ConstantKind.floating;
		constOut.floatValue = sym.floatConstantValue;
		return true;
	}
	constOut.kind = creek.emit_types.ConstantKind.integer;
	constOut.signedValue = sym.constantValue;
	constOut.isUnsigned = sym.isUnsignedConstant;
	return true;
}

private PatternBindingMatch matchBindingPattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patternNode, creek.types.TypeId scrutType) @trusted {
	const rules = &state.grammar.rules;
	immutable inner = unwrapArmBodyInner(state, patternNode);
	if (inner == ecrs.registry.invalidEntity) return PatternBindingMatch.init;
	immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
	if (innerRule == rules.typePattern && (scrutType == creek.types.invalidType || creek.types.typeOf(*state.types, scrutType).kind != creek.types.TypeKind.type_)) {
		const rawTp = creek.emit_types.cstTrimmedText(state, inner);
		if (fp.string.startsWith(rawTp, "const") && rawTp.length > 6 && (rawTp[5] == ' ' || rawTp[5] == '\t')) {
			const tail = trimSimpleIdent(rawTp[5 .. $]);
			if (tail.length > 0 && tail != "_" && isSimpleIdentifier(tail))
				return PatternBindingMatch(true, PatternBindMutability.immutable_, false, true, tail);
		}
		return PatternBindingMatch.init;
	}
	if (innerRule != rules.scalarPattern)
		return PatternBindingMatch.init;
	immutable directIdent = creek.emit_types.findDirectChild(state, inner, rules.identifier);
	if (directIdent != ecrs.registry.invalidEntity) {
		const rawScalar = creek.emit_types.cstTrimmedText(state, inner);
		if (rawScalar.length > 0 && rawScalar[0] == '.')
			return PatternBindingMatch.init;
		const bindName = creek.emit_types.extractIdentifierText(state, directIdent);
		if (bindName.length == 0 || bindName == "_") return PatternBindingMatch.init;
		immutable isExpConst = fp.string.startsWith(rawScalar, "const");
		immutable mut = isExpConst ? PatternBindMutability.immutable_ : PatternBindMutability.mutable_;
		if (fp.string.contains(rawScalar, "*"))
			return PatternBindingMatch(true, mut, true, isExpConst, bindName);
		return PatternBindingMatch(true, mut, false, isExpConst, bindName);
	}
	immutable atom = creek.emit_types.findDirectChild(state, inner, rules.patternConstAtom);
	if (atom == ecrs.registry.invalidEntity) return PatternBindingMatch.init;
	immutable qualNode = creek.emit_types.findDirectChild(state, atom, rules.qualifiedIdentifier);
	if (qualNode == ecrs.registry.invalidEntity) return PatternBindingMatch.init;
	const rawAtom = creek.emit_types.cstTrimmedText(state, atom);
	const identText = creek.emit_types.extractIdentifierText(state, qualNode);
	if (rawAtom != identText || identText == "_" || fp.string.contains(identText, "::")) return PatternBindingMatch.init;
	creek.emit_types.ConstantValue ignored;
	scope(exit) creek.emit_types.freeConstantValue(ignored);
	if (scrutType != creek.types.invalidType && creek.types.typeOf(*state.types, scrutType).isTaggedUnion
		&& creek.types.findTaggedVariant(*state.types, scrutType, identText) != fp.pointer.notFound)
		return PatternBindingMatch.init;
	if (isConstantIdentifierPattern(state, identText, scrutType, ignored)) return PatternBindingMatch.init;
	return PatternBindingMatch(true, PatternBindMutability.mutable_, false, false, identText);
}

private const(char)[] trimSimpleIdent(const(char)[] text) @safe {
	size_t start = 0;
	while (start < text.length && (text[start] == ' ' || text[start] == '\t')) ++start;
	size_t stop = text.length;
	while (stop > start && (text[stop - 1] == ' ' || text[stop - 1] == '\t')) --stop;
	return text[start .. stop];
}

private bool isSimpleIdentifier(const(char)[] text) @safe {
	if (text.length == 0 || !((text[0] >= 'a' && text[0] <= 'z') || (text[0] >= 'A' && text[0] <= 'Z') || text[0] == '_'))
		return false;
	foreach (character; text[1 .. $])
		if (!isIdentCharLocal(character)) return false;
	return true;
}

private bool isWildcardPattern(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId patternNode) @trusted {
	return creek.emit_types.cstTrimmedText(state, patternNode) == "_";
}


// --- comptime switch evaluation ----------------------------------------------

private bool evalComptimeScrutinee(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, ref ComptimeScrutinee scrutOut, size_t depth) @trusted {
	scrutOut = ComptimeScrutinee.init;
	const rawText = creek.emit_types.cstTrimmedText(state, exprNode);
	immutable maybeType = tryResolveComptimeTypeScrutinee(state, exprNode, rawText, depth + 1);
	if (maybeType != creek.types.invalidType) {
		scrutOut.kind = ComptimeScrutKind.type_;
		scrutOut.typeValue = maybeType;
		scrutOut.scrutType = creek.types.builtinType(*state.types, creek.types.TypeKind.type_);
		return true;
	}
	scrutOut.scrutType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, exprNode, depth + 1));
	scrutOut.constVal = creek.emit_types.evaluateComptimeOrFold(state, exprNode, scrutOut.scrutType, depth + 1);
	if (scrutOut.constVal.kind == creek.emit_types.ConstantKind.integer) {
		scrutOut.kind = ComptimeScrutKind.integer;
		return true;
	}
	if (scrutOut.constVal.kind == creek.emit_types.ConstantKind.floating) {
		scrutOut.kind = ComptimeScrutKind.floating;
		return true;
	}
	if (scrutOut.constVal.kind == creek.emit_types.ConstantKind.stringBytes) {
		scrutOut.kind = ComptimeScrutKind.string_;
		return true;
	}
	return creek.emit_state.failEmit(state, "`constexpr switch` scrutinee must evaluate at compile time (CK-SwitchComptime)");
}

private creek.types.TypeId tryResolveComptimeTypeScrutinee(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, const(char)[] rawText, size_t depth) @trusted {
	if (fp.string.startsWith(rawText, "type(") || fp.string.startsWith(rawText, "_Type("))
		return creek.emit_comptime.resolveTypeExpression(state, exprNode, depth);
	immutable reflType = creek.emit_reflect.tryResolveReflectionTypeExpr(state, exprNode);
	if (reflType != creek.types.invalidType) return reflType;
	const sym = creek.emit_state.lookupSymbol(state, rawText);
	if (sym !is null) {
		if (sym.comptimeTypeVal != creek.types.invalidType) return sym.comptimeTypeVal;
		if (sym.kind == creek.emit_state.SymbolKind.typeParam) return sym.typeId;
		return creek.types.invalidType;
	}
	immutable td = creek.emit_state.lookupTypedef(state, rawText);
	if (td != creek.types.invalidType) return td;
	immutable tag = creek.emit_state.lookupTag(state, rawText);
	if (tag != creek.types.invalidType) return tag;
	return creek.types.invalidType;
}

private bool findMatchingComptimeArm(ref creek.emit_state.EmitState state, const(SwitchArmParts)[] arms, ref const ComptimeScrutinee scrutinee, ref size_t matchedOut, ref fp.dynarray.DynamicArray!ComptimeBinding bindingsOut, size_t depth) @trusted {
	matchedOut = fp.pointer.notFound;
	foreach (armIndex, ref arm; arms) {
		fp.dynarray.DynamicArray!ComptimeBinding armBindings;
		bool matched = arm.isDefault;
		if (!matched) {
			immutable patOut = matchComptimePatternList(state, arm.patternListNode, scrutinee, armBindings, depth + 1);
			if (!patOut.ok) {
				freeComptimeBindings(armBindings);
				return false;
			}
			matched = patOut.flag;
		}
		if (matched && arm.guardNode != ecrs.registry.invalidEntity) {
			immutable guardOut = evalComptimeArmGuard(state, arm.guardNode, fp.dynarray.slice(armBindings), depth + 1);
			if (!guardOut.ok) {
				freeComptimeBindings(armBindings);
				return false;
			}
			matched = guardOut.flag;
		}
		if (matched) {
			matchedOut = armIndex;
			bindingsOut = armBindings;
			return true;
		}
		freeComptimeBindings(armBindings);
	}
	return true;
}

private FlagOutcome evalComptimeArmGuard(ref creek.emit_state.EmitState state, ecrs.registry.EntityId guardNode, const(ComptimeBinding)[] armBindings, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return FlagOutcome(false, false);
	scope(exit) creek.emit_state.popScope(state);
	if (!registerComptimeBindings(state, armBindings)) return FlagOutcome(false, false);
	auto guardVal = creek.emit_types.evaluateComptimeOrFold(state, guardNode, creek.types.builtinType(*state.types, creek.types.TypeKind.bool_), depth);
	scope(exit) creek.emit_types.freeConstantValue(guardVal);
	if (guardVal.kind != creek.emit_types.ConstantKind.integer) {
		cast(void) creek.emit_state.failEmit(state, "`constexpr switch` guard must evaluate to a compile-time integer/boolean");
		return FlagOutcome(false, false);
	}
	return FlagOutcome(true, guardVal.signedValue != 0);
}

private FlagOutcome matchComptimePatternList(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patternListNode, ref const ComptimeScrutinee scrutinee, ref fp.dynarray.DynamicArray!ComptimeBinding bindingsOut, size_t depth) @trusted {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) patterns;
	scope(exit) fp.dynarray.free(patterns);
	collectSwitchPatterns(state, patternListNode, patterns);
	immutable isOr = fp.dynarray.size(patterns) > 1;
	foreach (patNode; fp.dynarray.slice(patterns)) {
		immutable one = matchOneComptimePattern(state, patNode, scrutinee, isOr, bindingsOut, depth + 1);
		if (!one.ok) return FlagOutcome(false, false);
		if (one.flag) return FlagOutcome(true, true);
	}
	return FlagOutcome(true, false);
}

private FlagOutcome matchOneComptimePattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patNode, ref const ComptimeScrutinee scrutinee, bool isOr, ref fp.dynarray.DynamicArray!ComptimeBinding bindingsOut, size_t depth) @trusted {
	if (isWildcardPattern(state, patNode)) return FlagOutcome(true, true);
	const rules = &state.grammar.rules;
	immutable inner = unwrapArmBodyInner(state, patNode);
	if (inner == ecrs.registry.invalidEntity) return FlagOutcome(true, false);
	immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;

	if (scrutinee.kind == ComptimeScrutKind.type_) {
		immutable patType = resolveComptimePatternType(state, inner, depth + 1);
		if (patType == creek.types.invalidType) {
			cast(void) creek.emit_state.failEmit(state, "expected a type pattern in `constexpr switch` over a `type` value");
			return FlagOutcome(false, false);
		}
		return FlagOutcome(true, scrutinee.typeValue == patType);
	}
	if (innerRule == rules.typePattern) {
		cast(void) creek.emit_state.failEmit(state, "type pattern requires a `constexpr type` scrutinee");
		return FlagOutcome(false, false);
	}
	if (innerRule == rules.rangePattern)
		return matchComptimeRangePattern(state, inner, scrutinee, depth + 1);
	if (innerRule == rules.scalarPattern)
		return matchComptimeScalarPattern(state, patNode, inner, scrutinee, isOr, bindingsOut, depth + 1);
	cast(void) creek.emit_state.failEmit(state, "unsupported pattern in `constexpr switch`");
	return FlagOutcome(false, false);
}

private creek.types.TypeId resolveComptimePatternType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId inner, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
	if (innerRule == rules.typePattern) {
		foreach (child; parse.cst.childrenOf(*state.store, inner)) {
			immutable resolved = creek.emit_comptime.resolveTypeExpression(state, child, depth);
			if (resolved != creek.types.invalidType) return resolved;
		}
		return creek.types.invalidType;
	}
	return creek.emit_comptime.resolveTypeExpression(state, inner, depth);
}

private bool shouldUseUnsignedRangeCmp(ref const creek.emit_state.EmitState state, creek.types.TypeId scrutType, ref const creek.emit_types.ConstantValue lowVal, ref const creek.emit_types.ConstantValue highVal) {
	if (scrutType != creek.types.invalidType) {
		immutable kind = creek.types.typeOf(*state.types, scrutType).kind;
		if (creek.types.isIntegerKind(kind))
			return !creek.types.isSignedKind(kind);
	}
	return lowVal.isUnsigned || highVal.isUnsigned;
}

private FlagOutcome matchComptimeRangePattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeNode, ref const ComptimeScrutinee scrutinee, size_t depth) @trusted {
	auto bounds = evalRangeBounds(state, rangeNode, scrutinee.scrutType, depth);
	scope(exit) freeRangeBounds(bounds);
	if (!bounds.ok) return FlagOutcome(false, false);
	if (scrutinee.kind == ComptimeScrutKind.integer && bounds.lowVal.kind == creek.emit_types.ConstantKind.integer && bounds.highVal.kind == creek.emit_types.ConstantKind.integer) {
		immutable useUnsigned = shouldUseUnsignedRangeCmp(state, scrutinee.scrutType, bounds.lowVal, bounds.highVal);
		if (useUnsigned) {
			immutable scrutVal = cast(ulong) scrutinee.constVal.signedValue;
			immutable lowBound = cast(ulong) bounds.lowVal.signedValue;
			immutable highBound = cast(ulong) bounds.highVal.signedValue;
			return FlagOutcome(true, scrutVal >= lowBound && (bounds.isExclusive ? scrutVal < highBound : scrutVal <= highBound));
		}
		immutable matched = scrutinee.constVal.signedValue >= bounds.lowVal.signedValue
			&& (bounds.isExclusive ? scrutinee.constVal.signedValue < bounds.highVal.signedValue : scrutinee.constVal.signedValue <= bounds.highVal.signedValue);
		return FlagOutcome(true, matched);
	}
	if (scrutinee.kind == ComptimeScrutKind.floating) {
		immutable loD = bounds.lowVal.kind == creek.emit_types.ConstantKind.floating ? bounds.lowVal.floatValue : cast(double) bounds.lowVal.signedValue;
		immutable hiD = bounds.highVal.kind == creek.emit_types.ConstantKind.floating ? bounds.highVal.floatValue : cast(double) bounds.highVal.signedValue;
		immutable matched = scrutinee.constVal.floatValue >= loD && (bounds.isExclusive ? scrutinee.constVal.floatValue < hiD : scrutinee.constVal.floatValue <= hiD);
		return FlagOutcome(true, matched);
	}
	cast(void) creek.emit_state.failEmit(state, "range pattern requires numeric or character scrutinee");
	return FlagOutcome(false, false);
}

private FlagOutcome matchComptimeScalarPattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patNode, ecrs.registry.EntityId scalarNode, ref const ComptimeScrutinee scrutinee, bool isOr, ref fp.dynarray.DynamicArray!ComptimeBinding bindingsOut, size_t depth) @trusted {
	const binding = matchBindingPattern(state, patNode, scrutinee.scrutType);
	if (binding.matched) {
		if (isOr) {
			cast(void) creek.emit_state.failEmit(state, "pattern variable binding is not allowed inside an OR pattern (`|`)");
			return FlagOutcome(false, false);
		}
		ComptimeBinding bound;
		const copy = fp.string.clone(binding.name);
		if (copy.isNull) {
			cast(void) creek.emit_state.failEmit(state, "out of memory binding comptime switch variable");
			return FlagOutcome(false, false);
		}
		bound.name = cast(fp.string.String) copy.get;
		bound.typeId = scrutinee.scrutType;
		bound.value = cloneConstantValue(scrutinee.constVal);
		if (!fp.dynarray.pushBack(bindingsOut, bound)) {
			fp.string.free(bound.name);
			creek.emit_types.freeConstantValue(bound.value);
			cast(void) creek.emit_state.failEmit(state, "out of memory storing comptime switch binding");
			return FlagOutcome(false, false);
		}
		return FlagOutcome(true, true);
	}
	auto patVal = evalPatternAtom(state, scalarNode, scrutinee.scrutType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(patVal);
	if (patVal.kind == creek.emit_types.ConstantKind.invalid) {
		cast(void) creek.emit_state.failEmit(state, "pattern in `constexpr switch` must be a compile-time constant");
		return FlagOutcome(false, false);
	}
	if (scrutinee.kind == ComptimeScrutKind.string_) {
		if (patVal.kind != creek.emit_types.ConstantKind.stringBytes) {
			cast(void) creek.emit_state.failEmit(state, "`constexpr char[]` switch expects string literal patterns");
			return FlagOutcome(false, false);
		}
		return FlagOutcome(true, fp.string.slice(scrutinee.constVal.textValue) == fp.string.slice(patVal.textValue));
	}
	if (scrutinee.kind == ComptimeScrutKind.integer && patVal.kind == creek.emit_types.ConstantKind.integer)
		return FlagOutcome(true, scrutinee.constVal.signedValue == patVal.signedValue);
	if (scrutinee.kind == ComptimeScrutKind.floating) {
		immutable patD = patVal.kind == creek.emit_types.ConstantKind.floating ? patVal.floatValue : cast(double) patVal.signedValue;
		return FlagOutcome(true, scrutinee.constVal.floatValue == patD);
	}
	cast(void) creek.emit_state.failEmit(state, "incompatible pattern kind in `constexpr switch`");
	return FlagOutcome(false, false);
}

private creek.emit_types.ConstantValue cloneConstantValue(ref const creek.emit_types.ConstantValue source) {
	creek.emit_types.ConstantValue copy;
	copy.kind = source.kind;
	copy.signedValue = source.signedValue;
	copy.isUnsigned = source.isUnsigned;
	copy.floatValue = source.floatValue;
	if (source.kind == creek.emit_types.ConstantKind.stringBytes) {
		const sCopy = fp.string.clone(fp.string.slice(source.textValue));
		if (!sCopy.isNull) copy.textValue = cast(fp.string.String) sCopy.get;
	}
	return copy;
}

private bool registerComptimeBindings(ref creek.emit_state.EmitState state, const(ComptimeBinding)[] bindings) {
	foreach (ref item; bindings) {
		creek.emit_state.SymbolEntry sym;
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory registering comptime pattern binding");
		sym.name = cast(fp.string.String) copy.get;
		sym.typeId = item.typeId != creek.types.invalidType ? item.typeId : creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		sym.kind = creek.emit_state.SymbolKind.comptimeConstant;
		sym.isConst = true;
		if (item.value.kind == creek.emit_types.ConstantKind.stringBytes) {
			const sCopy = fp.string.clone(fp.string.slice(item.value.textValue));
			if (!sCopy.isNull) {
				sym.comptimeStringVal = cast(fp.string.String) sCopy.get;
				sym.hasStringConstant = true;
			}
		} else if (item.value.kind == creek.emit_types.ConstantKind.floating) {
			sym.hasFloatConstant = true;
			sym.floatConstantValue = item.value.floatValue;
		} else {
			sym.constantValue = item.value.signedValue;
			sym.isUnsignedConstant = item.value.isUnsigned;
		}
		if (creek.emit_state.registerLexicalSymbol(state, sym) is null) return false;
	}
	return true;
}

private creek.emit_state.EmittedValue emitComptimeSwitch(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, SwitchContext context, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.patternSwitchBody);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed `constexpr switch`");
		return creek.emit_state.EmittedValue.init;
	}
	fp.dynarray.DynamicArray!SwitchArmParts arms;
	scope(exit) fp.dynarray.free(arms);
	if (!collectPatternArms(state, bodyNode, arms, true)) return creek.emit_state.EmittedValue.init;

	ComptimeScrutinee scrutinee;
	scope(exit) freeComptimeScrutinee(scrutinee);
	if (!evalComptimeScrutinee(state, exprNode, scrutinee, depth + 1)) return creek.emit_state.EmittedValue.init;

	size_t matchedIndex = fp.pointer.notFound;
	fp.dynarray.DynamicArray!ComptimeBinding bindings;
	scope(exit) freeComptimeBindings(bindings);
	if (!findMatchingComptimeArm(state, fp.dynarray.slice(arms), scrutinee, matchedIndex, bindings, depth + 1))
		return creek.emit_state.EmittedValue.init;
	if (matchedIndex == fp.pointer.notFound) {
		if (context == SwitchContext.expression) {
			cast(void) creek.emit_state.failEmit(state, "non-exhaustive `constexpr switch`: no arm matched (CK-SwitchExhaustive)");
			return creek.emit_state.EmittedValue.init;
		}
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	}
	if (!creek.emit_state.pushScope(state)) return creek.emit_state.EmittedValue.init;
	scope(exit) creek.emit_state.popScope(state);
	if (!registerComptimeBindings(state, fp.dynarray.slice(bindings))) return creek.emit_state.EmittedValue.init;

	immutable innerBody = unwrapArmBodyInner(state, arms[matchedIndex].bodyNode);
	return emitSelectedArmDirect(state, innerBody, expectedType, context, depth + 1);
}

private creek.emit_state.EmittedValue emitSelectedArmDirect(ref creek.emit_state.EmitState state, ecrs.registry.EntityId innerBody, creek.types.TypeId expectedType, SwitchContext context, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable bodyRule = parse.cst.syntaxNodeOf(*state.store, innerBody).ruleId;
	if (bodyRule == rules.jumpStatement) {
		if (!creek.emit_stmt.emitStatementNode(state, innerBody, depth)) return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	}
	if (bodyRule == rules.blockExpression) {
		if (context == SwitchContext.expression)
			return creek.emit_stmt.emitBlockExprValue(state, innerBody, null, expectedType, depth);
		if (!creek.emit_stmt.emitStatementNode(state, innerBody, depth)) return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	}
	if (context == SwitchContext.expression)
		return creek.emit_expr.emitRvalue(state, innerBody, depth);
	immutable exprVal = creek.emit_expr.emitExpression(state, innerBody, depth);
	if (!exprVal.valid) return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
}

private creek.types.TypeId inferComptimeSwitchType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.patternSwitchBody);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!SwitchArmParts arms;
	scope(exit) fp.dynarray.free(arms);
	if (!collectPatternArms(state, bodyNode, arms, false)) return creek.types.invalidType;

	ComptimeScrutinee scrutinee;
	scope(exit) freeComptimeScrutinee(scrutinee);
	if (!evalComptimeScrutinee(state, exprNode, scrutinee, depth + 1)) return creek.types.invalidType;

	size_t matchedIndex = fp.pointer.notFound;
	fp.dynarray.DynamicArray!ComptimeBinding bindings;
	scope(exit) freeComptimeBindings(bindings);
	if (!findMatchingComptimeArm(state, fp.dynarray.slice(arms), scrutinee, matchedIndex, bindings, depth + 1))
		return creek.types.invalidType;
	if (matchedIndex == fp.pointer.notFound) return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);

	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	if (!registerComptimeBindings(state, fp.dynarray.slice(bindings))) return creek.types.invalidType;
	immutable innerBody = unwrapArmBodyInner(state, arms[matchedIndex].bodyNode);
	return inferArmBodyTypeDirect(state, innerBody, depth + 1);
}


// --- pattern validation, exhaustiveness, & type inference --------------------

// bounded: `creek.emit_state.maxEmitDepth`, evaluating scalar pattern atoms including unary `-`/`+`/`~`
private creek.emit_types.ConstantValue evalPatternAtom(ref creek.emit_state.EmitState state, ecrs.registry.EntityId atomOrScalarNode, creek.types.TypeId scrutType, size_t depth) @trusted {
	creek.emit_types.ConstantValue result;
	if (depth >= creek.emit_state.maxEmitDepth || atomOrScalarNode == ecrs.registry.invalidEntity) return result;
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId atomNode = atomOrScalarNode;
	if (parse.cst.syntaxNodeOf(*state.store, atomNode).ruleId == rules.scalarPattern) {
		const rawScalar = creek.emit_types.cstTrimmedText(state, atomNode);
		if (rawScalar.length > 1 && rawScalar[0] == '.') {
			immutable idChild = creek.emit_types.findDirectChild(state, atomNode, rules.identifier);
			if (idChild != ecrs.registry.invalidEntity && lookupEnumMemberConstant(state, creek.emit_types.extractIdentifierText(state, idChild), scrutType, result))
				return result;
			return result;
		}
		atomNode = creek.emit_types.findDirectChild(state, atomNode, rules.patternConstAtom);
	}
	if (atomNode == ecrs.registry.invalidEntity) return result;

	const rawText = creek.emit_types.cstTrimmedText(state, atomNode);
	if (rawText == "nullptr") {
		result.kind = creek.emit_types.ConstantKind.integer;
		result.signedValue = 0;
		return result;
	}
	if (rawText.length > 1 && (rawText[0] == '-' || rawText[0] == '+' || rawText[0] == '~')) {
		immutable nestedAtom = creek.emit_types.findDirectChild(state, atomNode, rules.patternConstAtom);
		if (nestedAtom != ecrs.registry.invalidEntity) {
			result = evalPatternAtom(state, nestedAtom, scrutType, depth + 1);
			if (rawText[0] == '-') {
				if (result.kind == creek.emit_types.ConstantKind.integer) {
					result.signedValue = -result.signedValue;
					result.isUnsigned = false;
				} else if (result.kind == creek.emit_types.ConstantKind.floating) {
					result.floatValue = -result.floatValue;
				}
			} else if (rawText[0] == '~' && result.kind == creek.emit_types.ConstantKind.integer) {
				result.signedValue = ~result.signedValue;
			}
			return result;
		}
	}
	if (isConstantIdentifierPattern(state, rawText, scrutType, result))
		return result;
	return creek.emit_types.evaluateConstantExpr(state, atomNode, depth + 1);
}

private RangeBoundsResult evalRangeBounds(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeNode, creek.types.TypeId scrutType, size_t depth) @trusted {
	RangeBoundsResult result;
	const rules = &state.grammar.rules;
	const rawRange = creek.emit_types.cstTrimmedText(state, rangeNode);
	if (!fp.string.contains(rawRange, "..<") && !fp.string.contains(rawRange, "..=") && fp.string.contains(rawRange, "..")) {
		cast(void) creek.emit_state.failEmit(state, "ambiguous range `..`; use `..<` (half-open) or `..=` (inclusive)");
		return result;
	}
	result.isExclusive = fp.string.contains(rawRange, "..<");
	ecrs.registry.EntityId lowNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId highNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, rangeNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.patternConstAtom) continue;
		if (lowNode == ecrs.registry.invalidEntity) lowNode = child;
		else highNode = child;
	}
	if (lowNode == ecrs.registry.invalidEntity || highNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed range pattern");
		return result;
	}
	result.lowVal = evalPatternAtom(state, lowNode, scrutType, depth + 1);
	result.highVal = evalPatternAtom(state, highNode, scrutType, depth + 1);
	if ((result.lowVal.kind != creek.emit_types.ConstantKind.integer && result.lowVal.kind != creek.emit_types.ConstantKind.floating)
		|| (result.highVal.kind != creek.emit_types.ConstantKind.integer && result.highVal.kind != creek.emit_types.ConstantKind.floating)) {
		freeRangeBounds(result);
		cast(void) creek.emit_state.failEmit(state, "range pattern bounds must be compile-time numeric constants");
		return result;
	}
	if (result.lowVal.kind == creek.emit_types.ConstantKind.integer && result.highVal.kind == creek.emit_types.ConstantKind.integer) {
		immutable useUnsigned = shouldUseUnsignedRangeCmp(state, scrutType, result.lowVal, result.highVal);
		immutable reversed = useUnsigned
			? ((result.isExclusive && cast(ulong) result.lowVal.signedValue >= cast(ulong) result.highVal.signedValue)
				|| (!result.isExclusive && cast(ulong) result.lowVal.signedValue > cast(ulong) result.highVal.signedValue))
			: ((result.isExclusive && result.lowVal.signedValue >= result.highVal.signedValue)
				|| (!result.isExclusive && result.lowVal.signedValue > result.highVal.signedValue));
		if (reversed) {
			freeRangeBounds(result);
			cast(void) creek.emit_state.failEmit(state, "empty or reversed range in `switch` pattern");
			return result;
		}
	} else {
		immutable loD = result.lowVal.kind == creek.emit_types.ConstantKind.floating ? result.lowVal.floatValue : cast(double) result.lowVal.signedValue;
		immutable hiD = result.highVal.kind == creek.emit_types.ConstantKind.floating ? result.highVal.floatValue : cast(double) result.highVal.signedValue;
		immutable validFloatRange = result.isExclusive ? (loD < hiD) : (loD <= hiD);
		if (!validFloatRange) {
			freeRangeBounds(result);
			cast(void) creek.emit_state.failEmit(state, "empty or reversed range in `switch` pattern");
			return result;
		}
	}
	result.ok = true;
	return result;
}

private FlagOutcome validateRuntimeArmsAndExhaustiveness(ref creek.emit_state.EmitState state, const(SwitchArmParts)[] arms, creek.types.TypeId scrutType, SwitchContext context, bool resultIsVoid, size_t depth) @trusted {
	bool hasCatchAll = false;
	bool hasUnguardedDefault = false;
	fp.dynarray.DynamicArray!CoveredRange covered;
	scope(exit) fp.dynarray.free(covered);

	foreach (ref arm; arms) {
		immutable unguarded = arm.guardNode == ecrs.registry.invalidEntity;
		if (arm.isDefault) {
			if (unguarded) {
				if (hasUnguardedDefault) {
					cast(void) creek.emit_state.failEmit(state, "duplicate `default` arm in `=>` `switch`");
					return FlagOutcome(false, false);
				}
				hasUnguardedDefault = true;
				hasCatchAll = true;
			}
			continue;
		}
		immutable armOut = validatePatternList(state, arm.patternListNode, scrutType, unguarded, covered, depth + 1);
		if (!armOut.ok) return FlagOutcome(false, false);
		if (unguarded && armOut.flag) hasCatchAll = true;
	}
	immutable domainExhaustive = hasCatchAll || isFiniteDomainCovered(state, scrutType, fp.dynarray.slice(covered))
		|| isTaggedUnionNestedExhaustive(state, scrutType, arms, fp.dynarray.slice(covered));
	if (!domainExhaustive) {
		const scrutInfo = &creek.types.typeOf(*state.types, scrutType);
		if (scrutInfo.isTaggedUnion) {
			cast(void) creek.emit_state.failEmit(state, "non-exhaustive `switch` on `enum union`: missing variant case or `default =>` arm (CK-SwitchExhaustive)");
			return FlagOutcome(false, false);
		}
		if (fp.dynarray.size(scrutInfo.enumMembers) > 0) {
			cast(void) creek.emit_state.failEmit(state, "non-exhaustive `switch` on enum: missing enumerator case or `default =>` arm (CK-SwitchExhaustive)");
			return FlagOutcome(false, false);
		}
		if (scrutInfo.kind == creek.types.TypeKind.bool_) {
			cast(void) creek.emit_state.failEmit(state, "non-exhaustive `switch` on `bool`: cover both `true` and `false` or add `default =>` (CK-SwitchExhaustive)");
			return FlagOutcome(false, false);
		}
		if (context == SwitchContext.expression && !resultIsVoid) {
			cast(void) creek.emit_state.failEmit(state, "non-exhaustive expression `switch`: add a `default =>` arm (CK-SwitchExhaustive)");
			return FlagOutcome(false, false);
		}
	}
	return FlagOutcome(true, domainExhaustive);
}

private bool isTaggedUnionNestedExhaustive(ref creek.emit_state.EmitState state, creek.types.TypeId scrutType, const(SwitchArmParts)[] arms, const(CoveredRange)[] covered) @trusted {
	if (scrutType == creek.types.invalidType || !creek.types.typeOf(*state.types, scrutType).isTaggedUnion)
		return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) unguardedLists;
	scope(exit) fp.dynarray.free(unguardedLists);
	foreach (ref arm; arms) {
		if (!arm.isDefault && arm.guardNode == ecrs.registry.invalidEntity && arm.patternListNode != ecrs.registry.invalidEntity)
			cast(void) fp.dynarray.pushBack(unguardedLists, arm.patternListNode);
	}
	return arePatternListsExhaustive(state, scrutType, fp.dynarray.slice(unguardedLists), covered, 0);
}

// bounded: `16`, recursive nested variant exhaustiveness check for `enum union` payloads
private bool arePatternListsExhaustive(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, const(ecrs.registry.EntityId)[] patLists, const(CoveredRange)[] preCovered, size_t depth) @trusted {
	if (depth >= 16 || targetType == creek.types.invalidType) return false;
	fp.dynarray.DynamicArray!CoveredRange localCovered;
	scope(exit) fp.dynarray.free(localCovered);
	const(CoveredRange)[] activeCovered = preCovered;
	if (depth > 0) {
		bool anyIrref = false;
		foreach (patList; patLists) {
			immutable one = validatePatternList(state, patList, targetType, true, localCovered, depth + 1);
			if (!one.ok) return false;
			if (one.flag) anyIrref = true;
		}
		if (anyIrref || isFiniteDomainCovered(state, targetType, fp.dynarray.slice(localCovered)))
			return true;
		activeCovered = fp.dynarray.slice(localCovered);
	}
	if (!creek.types.typeOf(*state.types, targetType).isTaggedUnion) return false;
	immutable variantCount = fp.dynarray.size(creek.types.typeOf(*state.types, targetType).variants);
	if (variantCount == 0) return false;
	foreach (variantIdx; 0 .. variantCount) {
		immutable tagVal = creek.types.typeOf(*state.types, targetType).variants[variantIdx].tagValue;
		if (valueInCoveredRanges(tagVal, activeCovered)) continue;
		immutable hasPay = creek.types.typeOf(*state.types, targetType).variants[variantIdx].hasPayload;
		immutable payType = creek.types.typeOf(*state.types, targetType).variants[variantIdx].payloadType;
		if (!hasPay) return false;
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) subLists;
		scope(exit) fp.dynarray.free(subLists);
		collectSubPatternsForVariant(state, targetType, variantIdx, patLists, subLists);
		if (fp.dynarray.size(subLists) == 0) return false;
		if (!arePatternListsExhaustive(state, payType, fp.dynarray.slice(subLists), null, depth + 1))
			return false;
	}
	return true;
}

private void collectSubPatternsForVariant(ref creek.emit_state.EmitState state, creek.types.TypeId unionType, size_t variantIdx, const(ecrs.registry.EntityId)[] patLists, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output) @trusted {
	const rules = &state.grammar.rules;
	foreach (patList; patLists) {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) patterns;
		scope(exit) fp.dynarray.free(patterns);
		collectSwitchPatterns(state, patList, patterns);
		foreach (patNode; fp.dynarray.slice(patterns)) {
			immutable inner = unwrapArmBodyInner(state, patNode);
			if (inner == ecrs.registry.invalidEntity || parse.cst.syntaxNodeOf(*state.store, inner).ruleId != rules.variantPattern)
				continue;
			immutable qualNode = creek.emit_types.findDirectChild(state, inner, rules.qualifiedIdentifier);
			if (resolveTaggedVariantIndex(state, unionType, creek.emit_types.extractIdentifierText(state, qualNode)) != variantIdx)
				continue;
			immutable subList = creek.emit_types.findDirectChild(state, inner, rules.switchPatternList);
			if (subList != ecrs.registry.invalidEntity)
				cast(void) fp.dynarray.pushBack(output, subList);
		}
	}
}

private bool isFiniteDomainCovered(ref const creek.emit_state.EmitState state, creek.types.TypeId scrutType, const(CoveredRange)[] covered) {
	if (scrutType == creek.types.invalidType) return false;
	const info = &creek.types.typeOf(*state.types, scrutType);
	if (info.kind == creek.types.TypeKind.bool_)
		return valueInCoveredRanges(0, covered) && valueInCoveredRanges(1, covered);
	if (info.isTaggedUnion) {
		if (fp.dynarray.size(info.variants) == 0) return false;
		foreach (ref variant; fp.dynarray.slice(info.variants))
			if (!valueInCoveredRanges(variant.tagValue, covered)) return false;
		return true;
	}
	if (fp.dynarray.size(info.enumMembers) == 0) return false;
	foreach (ref member; fp.dynarray.slice(info.enumMembers))
		if (!valueInCoveredRanges(member.value, covered)) return false;
	return true;
}

private bool valueInCoveredRanges(long target, const(CoveredRange)[] covered) @safe {
	foreach (ref range; covered)
		if (target >= range.low && target <= range.high) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, validating OR-pattern alternatives and collecting integer coverage
private FlagOutcome validatePatternList(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patternListNode, creek.types.TypeId targetType, bool recordCoverage, ref fp.dynarray.DynamicArray!CoveredRange covered, size_t depth, bool insideOr = false) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return FlagOutcome(true, false);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) patterns;
	scope(exit) fp.dynarray.free(patterns);
	collectSwitchPatterns(state, patternListNode, patterns);
	immutable isOr = insideOr || fp.dynarray.size(patterns) > 1;
	bool anyIrref = false;
	foreach (patNode; fp.dynarray.slice(patterns)) {
		immutable one = validateSinglePattern(state, patNode, targetType, isOr, recordCoverage, covered, depth + 1);
		if (!one.ok) return FlagOutcome(false, false);
		if (one.flag) anyIrref = true;
	}
	return FlagOutcome(true, anyIrref);
}

private enum UnitPatternStatus : ubyte {
	notHandled = 0,
	matched = 1,
	failed = 2,
}

private UnitPatternStatus validateTaggedUnitPattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId inner, creek.types.TypeId targetType, bool recordCoverage, ref fp.dynarray.DynamicArray!CoveredRange covered) @trusted {
	if (targetType == creek.types.invalidType || !creek.types.typeOf(*state.types, targetType).isTaggedUnion)
		return UnitPatternStatus.notHandled;
	const rawUnit = creek.emit_types.cstTrimmedText(state, inner);
	immutable unitIdx = resolveTaggedVariantIndex(state, targetType, rawUnit);
	if (unitIdx != fp.pointer.notFound) {
		if (!isDottedOrQualifiedVariantText(rawUnit)) {
			cast(void) creek.emit_state.failEmit(state, "enum union variant pattern requires a leading `.` (e.g. `.None`) or qualified type name");
			return UnitPatternStatus.failed;
		}
		const variant = &creek.types.typeOf(*state.types, targetType).variants[unitIdx];
		if (variant.hasPayload) {
			cast(void) creek.emit_state.failEmit(state, "payload variant pattern requires `(sub_pattern)` such as `.Value(x)` or `.Value(_)`");
			return UnitPatternStatus.failed;
		}
		if (recordCoverage)
			cast(void) fp.dynarray.pushBack(covered, CoveredRange(variant.tagValue, variant.tagValue));
		return UnitPatternStatus.matched;
	}
	if (rawUnit.length > 1 && rawUnit[0] == '.') {
		cast(void) creek.emit_state.failEmit(state, "unknown variant name in `enum union` pattern");
		return UnitPatternStatus.failed;
	}
	return UnitPatternStatus.notHandled;
}

private bool rejectBarePlainEnumInArrowSwitch(ref creek.emit_state.EmitState state, ecrs.registry.EntityId inner, creek.types.TypeId targetType) @trusted {
	if (targetType == creek.types.invalidType) return true;
	const tInfo = &creek.types.typeOf(*state.types, targetType);
	if (tInfo.isTaggedUnion || fp.dynarray.size(tInfo.enumMembers) == 0) return true;
	const rawCheckText = creek.emit_types.cstTrimmedText(state, inner);
	if (isDottedOrQualifiedVariantText(rawCheckText) || !isSimpleIdentifier(rawCheckText)) return true;
	foreach (ref em; fp.dynarray.slice(tInfo.enumMembers)) {
		if (fp.string.slice(em.name) == rawCheckText)
			return creek.emit_state.failEmit(state, "`enum` pattern in `=>` `switch` requires a leading `.` (e.g. `.RED`) or qualified name");
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, validating a literal, `nullptr`, string, or enum constant pattern against `targetType`
private FlagOutcome validateScalarPattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId inner, creek.types.TypeId targetType, bool recordCoverage, ref fp.dynarray.DynamicArray!CoveredRange covered, size_t depth) @trusted {
	const rawText = creek.emit_types.cstTrimmedText(state, inner);
	immutable targetKind = creek.types.typeOf(*state.types, targetType).kind;
	if (rawText == "nullptr") {
		if (targetKind != creek.types.TypeKind.pointer) {
			cast(void) creek.emit_state.failEmit(state, "`nullptr` pattern requires a pointer scrutinee");
			return FlagOutcome(false, false);
		}
		return FlagOutcome(true, false);
	}
	auto folded = evalPatternAtom(state, inner, targetType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.stringBytes) {
		if (isCharSliceType(*state.types, targetType)) return FlagOutcome(true, false);
		const message = isCharPointerType(*state.types, targetType)
			? "string literal pattern in `switch` requires a `const char[]` slice; use `switch (creek::from_cstr(s))` for C strings"
			: "string literal pattern requires `constexpr switch` over `constexpr char[]` or a runtime `char[]` slice scrutinee";
		cast(void) creek.emit_state.failEmit(state, message);
		return FlagOutcome(false, false);
	}
	if (folded.kind == creek.emit_types.ConstantKind.invalid) {
		cast(void) creek.emit_state.failEmit(state, "non-constant pattern in `=>` `switch`");
		return FlagOutcome(false, false);
	}
	immutable targetIsScoped = targetType != creek.types.invalidType && creek.types.typeOf(*state.types, targetType).isScopedEnum;
	immutable patIsScoped = folded.typeId != creek.types.invalidType && creek.types.typeOf(*state.types, folded.typeId).isScopedEnum;
	if ((targetIsScoped || patIsScoped) && folded.typeId != targetType) {
		cast(void) creek.emit_state.failEmit(state, "cannot match `enum struct` across incompatible types; use `.Member` or `Type::Member`");
		return FlagOutcome(false, false);
	}
	if (targetKind == creek.types.TypeKind.record) {
		cast(void) creek.emit_state.failEmit(state, "scalar pattern cannot match a struct or union value; use `{ .field = ... }`");
		return FlagOutcome(false, false);
	}
	if (recordCoverage && folded.kind == creek.emit_types.ConstantKind.integer && creek.types.isIntegerKind(targetKind))
		cast(void) fp.dynarray.pushBack(covered, CoveredRange(folded.signedValue, folded.signedValue));
	return FlagOutcome(true, false);
}

// bounded: `creek.emit_state.maxEmitDepth`, validating one pattern against `targetType`
private FlagOutcome validateSinglePattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patNode, creek.types.TypeId targetType, bool isOr, bool recordCoverage, ref fp.dynarray.DynamicArray!CoveredRange covered, size_t depth) @trusted {
	if (isWildcardPattern(state, patNode)) return FlagOutcome(true, true);
	const rules = &state.grammar.rules;
	immutable inner = unwrapArmBodyInner(state, patNode);
	if (inner == ecrs.registry.invalidEntity) return FlagOutcome(true, false);
	immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;

	if (innerRule == rules.typePattern) {
		const tpBind = matchBindingPattern(state, patNode, targetType);
		if (!tpBind.matched) {
			cast(void) creek.emit_state.failEmit(state, "type pattern is only valid in `constexpr switch` over a `type`");
			return FlagOutcome(false, false);
		}
		if (isOr) {
			cast(void) creek.emit_state.failEmit(state, "pattern variable binding is not allowed inside an OR pattern (`|`)");
			return FlagOutcome(false, false);
		}
		return FlagOutcome(true, true);
	}
	if (innerRule == rules.structPattern) return validateStructPattern(state, inner, targetType, isOr, depth + 1);
	if (innerRule == rules.variantPattern) return validateVariantPattern(state, inner, targetType, isOr, recordCoverage, covered, depth + 1);
	if (innerRule == rules.rangePattern) return FlagOutcome(validateRangePattern(state, inner, targetType, recordCoverage, covered, depth + 1), false);

	immutable unitStatus = validateTaggedUnitPattern(state, inner, targetType, recordCoverage, covered);
	if (unitStatus == UnitPatternStatus.matched) return FlagOutcome(true, false);
	if (unitStatus == UnitPatternStatus.failed) return FlagOutcome(false, false);
	if (!rejectBarePlainEnumInArrowSwitch(state, inner, targetType)) return FlagOutcome(false, false);

	const binding = matchBindingPattern(state, patNode, targetType);
	if (binding.matched) {
		if (isOr) {
			cast(void) creek.emit_state.failEmit(state, "pattern variable binding is not allowed inside an OR pattern (`|`)");
			return FlagOutcome(false, false);
		}
		return FlagOutcome(true, true);
	}
	return validateScalarPattern(state, inner, targetType, recordCoverage, covered, depth);
}

private bool validateRangePattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeNode, creek.types.TypeId targetType, bool recordCoverage, ref fp.dynarray.DynamicArray!CoveredRange covered, size_t depth) @trusted {
	immutable targetKind = creek.types.typeOf(*state.types, targetType).kind;
	if (!creek.types.isIntegerKind(targetKind) && !creek.types.isFloatKind(targetKind))
		return creek.emit_state.failEmit(state, "range pattern requires an integer, character, enum, or floating-point scrutinee");
	auto bounds = evalRangeBounds(state, rangeNode, targetType, depth);
	scope(exit) freeRangeBounds(bounds);
	if (!bounds.ok) return false;
	if (recordCoverage && bounds.lowVal.kind == creek.emit_types.ConstantKind.integer && bounds.highVal.kind == creek.emit_types.ConstantKind.integer && creek.types.isIntegerKind(targetKind)) {
		immutable useUnsigned = shouldUseUnsignedRangeCmp(state, targetType, bounds.lowVal, bounds.highVal);
		if (!useUnsigned || (cast(ulong) bounds.lowVal.signedValue <= cast(ulong) long.max && cast(ulong) bounds.highVal.signedValue <= cast(ulong) long.max)) {
			immutable inclusiveHigh = bounds.isExclusive ? bounds.highVal.signedValue - 1 : bounds.highVal.signedValue;
			cast(void) fp.dynarray.pushBack(covered, CoveredRange(bounds.lowVal.signedValue, inclusiveHigh));
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, validating `{ .field = pat, .shorthand }` patterns
private FlagOutcome validateStructPattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId structPatNode, creek.types.TypeId targetType, bool isOr, size_t depth) @trusted {
	if (creek.types.typeOf(*state.types, targetType).kind != creek.types.TypeKind.record) {
		cast(void) creek.emit_state.failEmit(state, "struct destructuring pattern requires a struct or union scrutinee");
		return FlagOutcome(false, false);
	}
	const rules = &state.grammar.rules;
	bool allIrref = true;
	fp.dynarray.DynamicArray!CoveredRange ignoredCov;
	scope(exit) fp.dynarray.free(ignoredCov);
	foreach (child; parse.cst.childrenOf(*state.store, structPatNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.structFieldPattern) continue;
		immutable identNode = creek.emit_types.findDirectChild(state, child, rules.identifier);
		const fieldName = creek.emit_types.extractIdentifierText(state, identNode);
		immutable path = creek.types.resolvePromotedField(*state.types, targetType, fieldName);
		if (path.status == creek.types.FieldLookupStatus.ambiguous) {
			cast(void) creek.emit_state.failEmit(state, "ambiguous field in struct pattern across sibling `using` fields (CK-UsingField)");
			return FlagOutcome(false, false);
		}
		if (path.status != creek.types.FieldLookupStatus.found) {
			cast(void) creek.emit_state.failEmit(state, "unknown field in struct pattern");
			return FlagOutcome(false, false);
		}
		immutable subPatList = creek.emit_types.findDirectChild(state, child, rules.switchPatternList);
		if (subPatList == ecrs.registry.invalidEntity) {
			if (isOr) {
				cast(void) creek.emit_state.failEmit(state, "shorthand field binding is not allowed inside an OR pattern (`|`)");
				return FlagOutcome(false, false);
			}
			continue;
		}
		immutable fieldType = creek.types.typeOf(*state.types, path.leafRecordId).fields[path.leafFieldIndex].fieldType;
		immutable subOut = validatePatternList(state, subPatList, fieldType, false, ignoredCov, depth + 1, isOr);
		if (!subOut.ok) return FlagOutcome(false, false);
		if (!subOut.flag) allIrref = false;
	}
	return FlagOutcome(true, allIrref);
}

private size_t resolveTaggedVariantIndex(ref creek.emit_state.EmitState state, creek.types.TypeId unionType, const(char)[] rawName) {
	if (unionType == creek.types.invalidType || !creek.types.typeOf(*state.types, unionType).isTaggedUnion || rawName.length == 0)
		return fp.pointer.notFound;
	immutable hasLeadingDot = rawName.length > 1 && rawName[0] == '.';
	const cleanName = hasLeadingDot ? rawName[1 .. $] : rawName;
	immutable direct = creek.types.findTaggedVariant(*state.types, unionType, cleanName);
	if (direct != fp.pointer.notFound) return direct;
	if (const sym = creek.emit_state.lookupSymbol(state, cleanName)) {
		if (sym.kind == creek.emit_state.SymbolKind.taggedVariantCtor && sym.typeId == unionType)
			return cast(size_t) sym.constantValue;
	}
	size_t lastSep = fp.pointer.notFound;
	for (size_t pos = 0; pos + 1 < cleanName.length; ++pos) {
		if (cleanName[pos] == ':' && cleanName[pos + 1] == ':') lastSep = pos + 2;
	}
	if (lastSep != fp.pointer.notFound && lastSep < cleanName.length) {
		const typePrefix = cleanName[0 .. lastSep - 2];
		immutable resolvedTypedef = creek.emit_state.lookupTypedef(state, typePrefix);
		immutable resolvedType = resolvedTypedef != creek.types.invalidType
			? resolvedTypedef
			: creek.emit_state.lookupTag(state, typePrefix);
		if (resolvedType == unionType)
			return creek.types.findTaggedVariant(*state.types, unionType, cleanName[lastSep .. $]);
	}
	return fp.pointer.notFound;
}

// bounded: `creek.emit_state.maxEmitDepth`, validating `.Variant(...)` or `.Variant { ... }` against an `enum union`
private FlagOutcome validateVariantPattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId variantPatNode, creek.types.TypeId targetType, bool isOr, bool recordCoverage, ref fp.dynarray.DynamicArray!CoveredRange covered, size_t depth) @trusted {
	if (targetType == creek.types.invalidType || !creek.types.typeOf(*state.types, targetType).isTaggedUnion) {
		cast(void) creek.emit_state.failEmit(state, "variant destructuring pattern requires an `enum union` scrutinee");
		return FlagOutcome(false, false);
	}
	const rawVarText = creek.emit_types.cstTrimmedText(state, variantPatNode);
	if (!isDottedOrQualifiedVariantText(rawVarText)) {
		cast(void) creek.emit_state.failEmit(state, "enum union variant pattern requires a leading `.` (e.g. `.Value(...)`) or qualified type name");
		return FlagOutcome(false, false);
	}
	const rules = &state.grammar.rules;
	immutable qualNode = creek.emit_types.findDirectChild(state, variantPatNode, rules.qualifiedIdentifier);
	immutable variantIdx = resolveTaggedVariantIndex(state, targetType, creek.emit_types.extractIdentifierText(state, qualNode));
	if (variantIdx == fp.pointer.notFound) {
		cast(void) creek.emit_state.failEmit(state, "unknown variant name in `enum union` pattern");
		return FlagOutcome(false, false);
	}
	const vInfo = &creek.types.typeOf(*state.types, targetType).variants[variantIdx];
	immutable hasPay = vInfo.hasPayload;
	immutable payType = vInfo.payloadType;
	immutable isTuple = vInfo.isTuplePayload;
	immutable isVoidPay = vInfo.isVoidPayload;
	immutable tagValue = vInfo.tagValue;
	immutable structPat = creek.emit_types.findDirectChild(state, variantPatNode, rules.structPattern);
	immutable subList = creek.emit_types.findDirectChild(state, variantPatNode, rules.switchPatternList);

	if (!hasPay) {
		if (!isVoidPay) {
			cast(void) creek.emit_state.failEmit(state, "unit variant in `enum union` does not carry a payload");
			return FlagOutcome(false, false);
		}
		if (subList == ecrs.registry.invalidEntity) {
			cast(void) creek.emit_state.failEmit(state, "`void`-payload variant pattern expects `(_)` or a single binding identifier");
			return FlagOutcome(false, false);
		}
		return validateVoidVariantPattern(state, subList, tagValue, isOr, recordCoverage, covered);
	}
	if (isTuple) {
		if (structPat == ecrs.registry.invalidEntity) {
			cast(void) creek.emit_state.failEmit(state, "inline-struct `enum union` variant pattern requires braces (e.g. `.Rect { .w, .h }`)");
			return FlagOutcome(false, false);
		}
		immutable spOut = validateStructPattern(state, structPat, payType, isOr, depth + 1);
		if (!spOut.ok) return FlagOutcome(false, false);
		if (recordCoverage && spOut.flag)
			cast(void) fp.dynarray.pushBack(covered, CoveredRange(tagValue, tagValue));
		return FlagOutcome(true, false);
	}
	if (subList == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "single-payload `enum union` variant pattern requires parentheses (e.g. `.Value(x)`)");
		return FlagOutcome(false, false);
	}
	fp.dynarray.DynamicArray!CoveredRange subCov;
	scope(exit) fp.dynarray.free(subCov);
	immutable subOut = validatePatternList(state, subList, payType, false, subCov, depth + 1, isOr);
	if (!subOut.ok) return FlagOutcome(false, false);
	if (recordCoverage && subOut.flag)
		cast(void) fp.dynarray.pushBack(covered, CoveredRange(tagValue, tagValue));
	return FlagOutcome(true, false);
}

private FlagOutcome validateVoidVariantPattern(ref creek.emit_state.EmitState state, ecrs.registry.EntityId subList, long tagValue, bool isOr, bool recordCoverage, ref fp.dynarray.DynamicArray!CoveredRange covered) @trusted {
	immutable subPat = extractSingleVoidSubPattern(state, subList);
	if (subPat == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "`void`-payload variant pattern expects `_` or a single binding identifier");
		return FlagOutcome(false, false);
	}
	if (!isWildcardPattern(state, subPat)) {
		const vBind = matchBindingPattern(state, subPat, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
		if (!vBind.matched || vBind.isPointerBind) {
			cast(void) creek.emit_state.failEmit(state, "`void`-payload variant pattern only supports `_` or a value binding identifier");
			return FlagOutcome(false, false);
		}
		if (isOr) {
			cast(void) creek.emit_state.failEmit(state, "pattern variable binding is not allowed inside an OR pattern (`|`)");
			return FlagOutcome(false, false);
		}
	}
	if (recordCoverage)
		cast(void) fp.dynarray.pushBack(covered, CoveredRange(tagValue, tagValue));
	return FlagOutcome(true, false);
}

private creek.types.TypeId inferOnePatternArmType(ref creek.emit_state.EmitState state, ref const SwitchArmParts arm, creek.types.TypeId scrutType, bool scrutIsConst, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	if (!arm.isDefault && scrutType != creek.types.invalidType)
		registerInferenceBindings(state, arm.patternListNode, scrutType, scrutIsConst, depth + 1);
	immutable innerBody = unwrapArmBodyInner(state, arm.bodyNode);
	return inferArmBodyTypeDirect(state, innerBody, depth + 1);
}

private creek.types.TypeId inferArmBodyTypeDirect(ref creek.emit_state.EmitState state, ecrs.registry.EntityId innerBody, size_t depth) @trusted {
	if (innerBody == ecrs.registry.invalidEntity) return creek.types.invalidType;
	const rules = &state.grammar.rules;
	immutable bodyRule = parse.cst.syntaxNodeOf(*state.store, innerBody).ruleId;
	if (bodyRule == rules.jumpStatement || bodyRule == rules.targetBracedInitializer
		|| bodyRule == rules.blockExpression || bodyRule == rules.selectionStatement
		|| bodyRule == rules.iterationStatement || creek.emit_types.exprAlwaysDiverges(state, innerBody))
		return creek.types.invalidType;
	return creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, innerBody, depth + 1));
}

// bounded: `creek.emit_state.maxEmitDepth`, registering pattern variable types in a temporary scope for type inference
private void registerInferenceBindings(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patternListNode, creek.types.TypeId targetType, bool targetIsConst, size_t depth) @trusted {
	if (patternListNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) patterns;
	scope(exit) fp.dynarray.free(patterns);
	collectSwitchPatterns(state, patternListNode, patterns);
	if (fp.dynarray.size(patterns) != 1) return;
	immutable patNode = patterns[0];
	const binding = matchBindingPattern(state, patNode, targetType);
	if (binding.matched) {
		immutable ptrIsConst = binding.isExplicitConst || targetIsConst || binding.mutability == PatternBindMutability.immutable_;
		immutable inferType = binding.isPointerBind
			? creek.types.makePointer(*state.types, targetType, ptrIsConst ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none)
			: targetType;
		registerFakeInferenceSymbol(state, binding.name, inferType, binding.mutability);
		return;
	}
	const rules = &state.grammar.rules;
	immutable inner = unwrapArmBodyInner(state, patNode);
	if (inner == ecrs.registry.invalidEntity) return;
	immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
	if (innerRule == rules.variantPattern && targetType != creek.types.invalidType && creek.types.typeOf(*state.types, targetType).isTaggedUnion) {
		immutable qualNode = creek.emit_types.findDirectChild(state, inner, rules.qualifiedIdentifier);
		immutable variantIdx = resolveTaggedVariantIndex(state, targetType, creek.emit_types.extractIdentifierText(state, qualNode));
		if (variantIdx != fp.pointer.notFound) {
			const vInfo = &creek.types.typeOf(*state.types, targetType).variants[variantIdx];
			if (vInfo.isVoidPayload) {
				immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
				immutable subList = creek.emit_types.findDirectChild(state, inner, rules.switchPatternList);
				if (subList != ecrs.registry.invalidEntity)
					registerInferenceBindings(state, subList, voidType, targetIsConst, depth + 1);
				return;
			}
			if (vInfo.hasPayload) {
				if (vInfo.isTuplePayload) {
					immutable structPat = creek.emit_types.findDirectChild(state, inner, rules.structPattern);
					if (structPat != ecrs.registry.invalidEntity)
						registerStructPatternInference(state, structPat, vInfo.payloadType, targetIsConst, depth);
				} else {
					immutable subList = creek.emit_types.findDirectChild(state, inner, rules.switchPatternList);
					if (subList != ecrs.registry.invalidEntity)
						registerInferenceBindings(state, subList, vInfo.payloadType, targetIsConst, depth + 1);
				}
			}
		}
		return;
	}
	if (innerRule != rules.structPattern)
		return;
	registerStructPatternInference(state, inner, targetType, targetIsConst, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, registering struct pattern fields in speculative inference scope
private void registerStructPatternInference(ref creek.emit_state.EmitState state, ecrs.registry.EntityId structPatNode, creek.types.TypeId targetType, bool targetIsConst, size_t depth) @trusted {
	if (creek.types.typeOf(*state.types, targetType).kind != creek.types.TypeKind.record) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, structPatNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.structFieldPattern) continue;
		immutable identNode = creek.emit_types.findDirectChild(state, child, rules.identifier);
		const fieldName = creek.emit_types.extractIdentifierText(state, identNode);
		immutable path = creek.types.resolvePromotedField(*state.types, targetType, fieldName);
		if (path.status != creek.types.FieldLookupStatus.found) continue;
		immutable fieldType = creek.types.typeOf(*state.types, path.leafRecordId).fields[path.leafFieldIndex].fieldType;
		immutable subPatList = creek.emit_types.findDirectChild(state, child, rules.switchPatternList);
		if (subPatList == ecrs.registry.invalidEntity)
			registerFakeInferenceSymbol(state, fieldName, fieldType, PatternBindMutability.mutable_);
		else
			registerInferenceBindings(state, subPatList, fieldType, targetIsConst, depth + 1);
	}
}

private void registerFakeInferenceSymbol(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId varType, PatternBindMutability mutability) {
	creek.emit_state.SymbolEntry sym;
	const copy = fp.string.clone(nameSlice);
	if (copy.isNull) return;
	sym.name = cast(fp.string.String) copy.get;
	sym.typeId = varType;
	sym.kind = creek.emit_state.SymbolKind.localSlot;
	sym.isConst = mutability == PatternBindMutability.immutable_;
	cast(void) creek.emit_state.registerSymbol(state, sym);
}


// --- runtime pattern switch emission -----------------------------------------

private creek.emit_state.EmittedValue emitRuntimePatternSwitch(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, SwitchContext context, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable scopedInit = creek.emit_types.findDirectChild(state, node, rules.scopedCondInit);
	immutable initNode = scopedInit != ecrs.registry.invalidEntity ? creek.emit_types.findDirectChild(state, scopedInit, rules.forInit) : ecrs.registry.invalidEntity;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.patternSwitchBody);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed `=>` `switch`");
		return creek.emit_state.EmittedValue.init;
	}
	bool pushedScope = false;
	if (initNode != ecrs.registry.invalidEntity) {
		if (!creek.emit_state.pushScope(state)) return creek.emit_state.EmittedValue.init;
		pushedScope = true;
		if (!creek.emit_stmt.emitForInitNode(state, initNode, depth + 1)) {
			creek.emit_state.popScope(state);
			return creek.emit_state.EmittedValue.init;
		}
	}
	scope(exit) { if (pushedScope) creek.emit_state.popScope(state); }

	fp.dynarray.DynamicArray!SwitchArmParts arms;
	scope(exit) fp.dynarray.free(arms);
	if (!collectPatternArms(state, bodyNode, arms, true)) return creek.emit_state.EmittedValue.init;

	creek.emit_state.EmittedValue scrutVal;
	if (!emitRuntimeScrutinee(state, exprNode, scrutVal, depth + 1))
		return creek.emit_state.EmittedValue.init;

	creek.types.TypeId resultType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	if (context == SwitchContext.expression) {
		immutable savedExp = state.expectedTargetType;
		if (expectedType != creek.types.invalidType) state.expectedTargetType = expectedType;
		resultType = inferSwitchExprType(state, node, depth);
		state.expectedTargetType = savedExp;
		if (resultType == creek.types.invalidType)
			resultType = expectedType != creek.types.invalidType ? expectedType : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	}
	immutable resultIsVoid = creek.types.typeOf(*state.types, resultType).kind == creek.types.TypeKind.void_;

	immutable validOut = validateRuntimeArmsAndExhaustiveness(state, fp.dynarray.slice(arms), scrutVal.typeId, context, resultIsVoid, depth + 1);
	if (!validOut.ok)
		return creek.emit_state.EmittedValue.init;

	doir.core.strings.StringId resultSlot = doir.core.strings.unnamed;
	if (context == SwitchContext.expression && !resultIsVoid) {
		immutable resDoir = creek.types.ensureDoirType(*state.types, resultType, state.typesBlock, *state.strings);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, resultType), state.typesBlock, *state.strings);
		resultSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", resDoir);
		if (resultSlot == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	}

	return emitRuntimeSwitchDispatch(state, fp.dynarray.slice(arms), scrutVal, resultType, resultSlot, context, resultIsVoid, validOut.flag, depth);
}

private bool emitRuntimeScrutinee(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, ref creek.emit_state.EmittedValue scrutOut, size_t depth) @trusted {
	immutable raw = creek.emit_expr.emitExpression(state, exprNode, depth);
	if (!raw.valid) return false;
	immutable decayed = creek.emit_types.decayType(*state.types, raw.typeId);
	if (creek.types.typeOf(*state.types, decayed).kind == creek.types.TypeKind.record) {
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, decayed), state.typesBlock, *state.strings);
		if (raw.isLvalue) {
			immutable typedPtr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.reinterpret_bits", raw.doirName);
			if (typedPtr == doir.core.strings.refused) return false;
			scrutOut = raw;
			scrutOut.doirName = typedPtr;
			scrutOut.typeId = decayed;
			return true;
		}
		immutable rval = creek.emit_expr.toRvalue(state, raw);
		if (!rval.valid) return false;
		immutable recDoir = creek.types.ensureDoirType(*state.types, decayed, state.typesBlock, *state.strings);
		immutable slot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", recDoir);
		if (slot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", slot, rval.doirName) == doir.core.strings.refused)
			return false;
		scrutOut = creek.emit_state.EmittedValue(slot, decayed, true, false, true);
		scrutOut.isConst = true;
		return true;
	}
	if (raw.isLvalue) {
		scrutOut = raw;
		return true;
	}
	scrutOut = creek.emit_expr.toRvalue(state, raw);
	return scrutOut.valid;
}

private creek.emit_state.EmittedValue emitRuntimeSwitchDispatch(ref creek.emit_state.EmitState state, const(SwitchArmParts)[] arms, const creek.emit_state.EmittedValue scrutVal, creek.types.TypeId resultType, doir.core.strings.StringId resultSlot, SwitchContext context, bool resultIsVoid, bool isExhaustive, size_t depth) @trusted {
	immutable endLabel = creek.emit_state.freshName(state, "_psw_end_");
	creek.emit_state.LoopTargets switchTarget;
	switchTarget.breakLabel = endLabel;
	switchTarget.continueLabel = doir.core.strings.refused;
	switchTarget.kind = creek.emit_state.LoopKind.patternSwitch;
	if (!creek.emit_state.pushLoopTarget(state, switchTarget))
		return creek.emit_state.EmittedValue.init;
	scope(exit) creek.emit_state.popLoopTarget(state);

	bool allArmsDiverged = isExhaustive;
	foreach (ref arm; arms) {
		immutable bodyLabel = creek.emit_state.freshName(state, "_psw_body_");
		immutable nextLabel = creek.emit_state.freshName(state, "_psw_next_");
		if (!arm.isDefault) {
			if (!emitPatternListDispatch(state, arm.patternListNode, scrutVal, bodyLabel, nextLabel, depth + 1))
				return creek.emit_state.EmittedValue.init;
		}
		emitPlaceLabelLocal(state, bodyLabel);
		state.blockTerminated = false;

		immutable armOut = emitIsolatedArmBlock(state, arm, scrutVal, resultType, resultSlot, context, resultIsVoid, nextLabel, endLabel, depth + 1);
		if (!armOut.ok) return creek.emit_state.EmittedValue.init;
		if (!armOut.flag) allArmsDiverged = false;

		emitPlaceLabelLocal(state, nextLabel);
		state.blockTerminated = false;
	}

	emitPlaceLabelLocal(state, endLabel);
	if (allArmsDiverged && context == SwitchContext.statement) {
		if (!creek.emit_state.emitUnreachableTerminator(state))
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, resultType, false, true, true);
	}
	state.blockTerminated = false;
	if (context == SwitchContext.expression && !resultIsVoid) {
		immutable resDoir = creek.types.ensureDoirType(*state.types, resultType, state.typesBlock, *state.strings);
		immutable loaded = creek.emit_state.emitUnaryCall(state, resDoir, "std.pointers.load", resultSlot);
		return creek.emit_state.EmittedValue(loaded, resultType, false, false, loaded != doir.core.strings.refused);
	}
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, resultType, false, true, true);
}

private FlagOutcome emitIsolatedArmBlock(ref creek.emit_state.EmitState state, ref const SwitchArmParts arm, const creek.emit_state.EmittedValue scrutVal, creek.types.TypeId resultType, doir.core.strings.StringId resultSlot, SwitchContext context, bool resultIsVoid, doir.core.strings.StringId nextLabel, doir.core.strings.StringId endLabel, size_t depth) @trusted {
	immutable armBlkName = creek.emit_state.freshName(state, "_psw_arm_");
	immutable armBlkId = doir.core.builders.pushBlock(state.activeBlock, armBlkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (armBlkId == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating `=>` `switch` arm block");
		return FlagOutcome(false, false);
	}

	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = armBlkId;
	state.blockTerminated = false;
	if (!creek.emit_state.pushScope(state)) {
		state.activeBlock.block = savedBlock;
		state.blockTerminated = savedTerm;
		return FlagOutcome(false, false);
	}

	bool ok = true;
	bool diverged = false;
	if (!arm.isDefault)
		ok = emitBindPatternListVars(state, arm.patternListNode, scrutVal, depth + 1, PatternBindMutability.mutable_);
	if (ok && arm.guardNode != ecrs.registry.invalidEntity)
		ok = emitGuardCheck(state, arm.guardNode, nextLabel, depth + 1);
	if (ok) {
		immutable bodyOut = emitArmBodyAndYield(state, arm.bodyNode, resultType, resultSlot, context, resultIsVoid, endLabel, depth + 1);
		ok = bodyOut.ok;
		diverged = bodyOut.flag;
	}

	creek.emit_state.popScope(state);
	state.activeBlock.block = savedBlock;
	state.blockTerminated = savedTerm;
	if (!ok) return FlagOutcome(false, false);

	immutable doir.core.strings.StringId[1] runArgs = [armBlkName];
	immutable emitted = doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.run_block"), runArgs[]) != ecrs.registry.invalidEntity;
	return FlagOutcome(emitted, diverged);
}

private bool emitGuardCheck(ref creek.emit_state.EmitState state, ecrs.registry.EntityId guardNode, doir.core.strings.StringId nextLabel, size_t depth) @trusted {
	immutable condVal = creek.emit_expr.emitRvalue(state, guardNode, depth);
	if (!condVal.valid) return false;
	immutable condFlag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable negated = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", condFlag);
	return creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", negated, nextLabel) != doir.core.strings.refused;
}

private FlagOutcome emitArmBodyAndYield(ref creek.emit_state.EmitState state, ecrs.registry.EntityId armBodyNode, creek.types.TypeId resultType, doir.core.strings.StringId resultSlot, SwitchContext context, bool resultIsVoid, doir.core.strings.StringId endLabel, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable inner = unwrapArmBodyInner(state, armBodyNode);
	if (inner == ecrs.registry.invalidEntity) {
		emitJumpToLocal(state, endLabel);
		return FlagOutcome(true, false);
	}
	immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
	if (innerRule == rules.jumpStatement) {
		if (!creek.emit_stmt.emitStatementNode(state, inner, depth)) return FlagOutcome(false, false);
		immutable didDiverge = state.blockTerminated;
		if (!state.blockTerminated) emitJumpToLocal(state, endLabel);
		return FlagOutcome(true, didDiverge);
	}
	if (context == SwitchContext.expression && !resultIsVoid) {
		if (innerRule == rules.blockExpression) {
			if (!creek.emit_types.blockAlwaysDiverges(state, inner)) {
				cast(void) creek.emit_state.failEmit(state, "plain block in value-producing `switch` arm cannot yield a value; use `lbl: { ... break lbl val; }` or an expression");
				return FlagOutcome(false, false);
			}
			if (!creek.emit_stmt.emitStatementNode(state, inner, depth)) return FlagOutcome(false, false);
			return FlagOutcome(true, state.blockTerminated);
		}
		if (innerRule == rules.selectionStatement || innerRule == rules.iterationStatement) {
			cast(void) creek.emit_state.failEmit(state, "statement cannot yield a value in a non-void `switch` expression arm");
			return FlagOutcome(false, false);
		}
		immutable savedArmExpected = state.expectedTargetType;
		state.expectedTargetType = resultType;
		immutable armVal = innerRule == rules.targetBracedInitializer
			? creek.emit_init.emitTargetBracedValue(state, resultType, inner, depth)
			: creek.emit_expr.emitRvalue(state, inner, depth);
		state.expectedTargetType = savedArmExpected;
		if (!armVal.valid) return FlagOutcome(false, false);
		if (state.blockTerminated) return FlagOutcome(true, true);
		if (!armVal.isVoid) {
			immutable converted = creek.emit_lambda.convertArgPreservingFnRef(state, armVal, resultType, inner);
			if (converted == doir.core.strings.refused) return FlagOutcome(false, false);
			immutable resDoir = creek.types.ensureDoirType(*state.types, resultType, state.typesBlock, *state.strings);
			if (creek.emit_state.emitBinaryCall(state, resDoir, "std.pointers.store", resultSlot, converted) == doir.core.strings.refused)
				return FlagOutcome(false, false);
		}
		emitJumpToLocal(state, endLabel);
		return FlagOutcome(true, false);
	}
	if (innerRule == rules.targetBracedInitializer) {
		if (creek.emit_types.cstTrimmedText(state, inner) != "{}") {
			cast(void) creek.emit_state.failEmit(state, "braced initializer requires a non-void `switch` expression target type");
			return FlagOutcome(false, false);
		}
		emitJumpToLocal(state, endLabel);
		return FlagOutcome(true, false);
	}
	if (innerRule == rules.blockExpression || innerRule == rules.selectionStatement || innerRule == rules.iterationStatement) {
		if (!creek.emit_stmt.emitStatementNode(state, inner, depth)) return FlagOutcome(false, false);
	} else {
		if (!creek.emit_expr.emitExpression(state, inner, depth).valid) return FlagOutcome(false, false);
	}
	if (state.blockTerminated) return FlagOutcome(true, true);
	emitJumpToLocal(state, endLabel);
	return FlagOutcome(true, false);
}


// --- runtime pattern testing & variable binding ------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, emitting OR-pattern dispatch jumping to `bodyLabel` on match or `failLabel` on mismatch
private bool emitPatternListDispatch(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patternListNode, const creek.emit_state.EmittedValue targetVal, doir.core.strings.StringId bodyLabel, doir.core.strings.StringId failLabel, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) patterns;
	scope(exit) fp.dynarray.free(patterns);
	collectSwitchPatterns(state, patternListNode, patterns);
	if (fp.dynarray.size(patterns) == 1)
		return emitSinglePatternJumpOnFail(state, patterns[0], targetVal, failLabel, depth + 1);
	foreach (patNode; fp.dynarray.slice(patterns)) {
		immutable altNext = creek.emit_state.freshName(state, "_psw_or_");
		if (!emitSinglePatternJumpOnFail(state, patNode, targetVal, altNext, depth + 1)) return false;
		emitJumpToLocal(state, bodyLabel);
		emitPlaceLabelLocal(state, altNext);
		state.blockTerminated = false;
	}
	emitJumpToLocal(state, failLabel);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting checks that fall through on match and jump to `failLabel` on mismatch
private bool emitSinglePatternJumpOnFail(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patNode, const creek.emit_state.EmittedValue targetVal, doir.core.strings.StringId failLabel, size_t depth) @trusted {
	if (isWildcardPattern(state, patNode)) return true;
	if (matchBindingPattern(state, patNode, targetVal.typeId).matched) return true;

	const rules = &state.grammar.rules;
	immutable inner = unwrapArmBodyInner(state, patNode);
	if (inner == ecrs.registry.invalidEntity) return true;
	immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;

	if (innerRule == rules.structPattern)
		return emitStructPatternCheck(state, inner, targetVal, failLabel, depth + 1);
	if (innerRule == rules.variantPattern)
		return emitVariantPatternCheck(state, inner, targetVal, failLabel, depth + 1);
	if (innerRule == rules.rangePattern)
		return emitRangePatternCheck(state, inner, targetVal, failLabel, depth + 1);
	if (targetVal.typeId != creek.types.invalidType && creek.types.typeOf(*state.types, targetVal.typeId).isTaggedUnion) {
		immutable unitIdx = resolveTaggedVariantIndex(state, targetVal.typeId, creek.emit_types.cstTrimmedText(state, inner));
		if (unitIdx != fp.pointer.notFound)
			return emitTaggedUnionTagCheck(state, targetVal, unitIdx, failLabel);
	}
	return emitScalarPatternCheck(state, inner, targetVal, failLabel, depth + 1);
}

private bool emitTaggedUnionTagCheck(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue unionVal, size_t variantIdx, doir.core.strings.StringId failLabel) @trusted {
	immutable unionType = unionVal.typeId;
	const info = &creek.types.typeOf(*state.types, unionType);
	immutable tagType = info.fields[0].fieldType;
	immutable tagValue = info.variants[variantIdx].tagValue;
	immutable tagDoir = creek.emit_state.emitTypeName(state, tagType);
	immutable tagPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, tagType));
	immutable tagFieldEnt = creek.emit_state.ensureFieldEntity(state, unionType, 0);
	immutable tagAddr = creek.emit_state.emitBinaryCall(state, tagPtrDoir, "std.types.field_pointer", unionVal.doirName, tagFieldEnt);
	immutable loadedTag = creek.emit_state.emitUnaryCall(state, tagDoir, "std.pointers.load", tagAddr);
	immutable expectedTag = emitTypedIntConst(state, tagType, tagValue, !creek.types.isSignedKind(creek.types.typeOf(*state.types, tagType).kind));
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable notEq = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_not_equal", loadedTag, expectedTag);
	return creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notEq, failLabel) != doir.core.strings.refused;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking `enum union` tag and nested payload sub-patterns
private bool emitVariantPatternCheck(ref creek.emit_state.EmitState state, ecrs.registry.EntityId variantPatNode, const creek.emit_state.EmittedValue unionVal, doir.core.strings.StringId failLabel, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable qualNode = creek.emit_types.findDirectChild(state, variantPatNode, rules.qualifiedIdentifier);
	immutable variantIdx = resolveTaggedVariantIndex(state, unionVal.typeId, creek.emit_types.extractIdentifierText(state, qualNode));
	if (variantIdx == fp.pointer.notFound) return false;
	if (!emitTaggedUnionTagCheck(state, unionVal, variantIdx, failLabel)) return false;
	if (creek.types.typeOf(*state.types, unionVal.typeId).variants[variantIdx].isVoidPayload)
		return true;
	immutable payloadVal = creek.emit_slice.projectTaggedPayloadLvalue(state, unionVal, variantIdx);
	if (!payloadVal.valid) return false;
	if (creek.types.typeOf(*state.types, unionVal.typeId).variants[variantIdx].isTuplePayload) {
		immutable structPat = creek.emit_types.findDirectChild(state, variantPatNode, rules.structPattern);
		return structPat != ecrs.registry.invalidEntity && emitStructPatternCheck(state, structPat, payloadVal, failLabel, depth + 1);
	}
	immutable subList = creek.emit_types.findDirectChild(state, variantPatNode, rules.switchPatternList);
	immutable subOk = creek.emit_state.freshName(state, "_psw_var_");
	if (subList == ecrs.registry.invalidEntity || !emitPatternListDispatch(state, subList, payloadVal, subOk, failLabel, depth + 1)) return false;
	emitPlaceLabelLocal(state, subOk);
	state.blockTerminated = false;
	return true;
}

private bool emitScalarPatternCheck(ref creek.emit_state.EmitState state, ecrs.registry.EntityId scalarNode, const creek.emit_state.EmittedValue targetVal, doir.core.strings.StringId failLabel, size_t depth) @trusted {
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	if (isCharSliceType(*state.types, targetVal.typeId)) {
		immutable patStrVal = creek.emit_expr.emitExpression(state, scalarNode, depth + 1);
		if (!patStrVal.valid) return false;
		immutable eqVal = creek.emit_slice.emitSliceEquality(state, creek.emit_slice.SliceCompareKind.equal, targetVal, patStrVal, depth + 1);
		if (!eqVal.valid) return false;
		immutable eqU1 = creek.emit_state.emitToU1(state, eqVal.doirName, eqVal.typeId);
		immutable notEq = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", eqU1);
		return creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notEq, failLabel) != doir.core.strings.refused;
	}
	immutable rval = creek.emit_expr.toRvalue(state, targetVal);
	if (!rval.valid) return false;
	immutable targetKind = creek.types.typeOf(*state.types, rval.typeId).kind;

	if (creek.emit_types.cstTrimmedText(state, scalarNode) == "nullptr") {
		immutable isNull = creek.emit_state.emitUnaryCall(state, u1Doir, "std.pointers.is_null", rval.doirName);
		immutable notNull = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", isNull);
		return creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notNull, failLabel) != doir.core.strings.refused;
	}
	auto folded = evalPatternAtom(state, scalarNode, rval.typeId, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (creek.types.isFloatKind(targetKind)) {
		immutable patVal = folded.kind == creek.emit_types.ConstantKind.floating ? folded.floatValue : cast(double) folded.signedValue;
		immutable patFloat = creek.emit_state.emitRuntimeFloat(state, rval.typeId, patVal);
		immutable notEq = creek.emit_state.emitBinaryCall(state, u1Doir, "std.float.is_not_equal", rval.doirName, patFloat);
		return creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notEq, failLabel) != doir.core.strings.refused;
	}
	immutable patInt = emitTypedIntConst(state, rval.typeId, folded.signedValue, folded.isUnsigned);
	immutable notEq = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_not_equal", rval.doirName, patInt);
	return creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notEq, failLabel) != doir.core.strings.refused;
}

private bool emitRangePatternCheck(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeNode, const creek.emit_state.EmittedValue targetVal, doir.core.strings.StringId failLabel, size_t depth) @trusted {
	immutable rval = creek.emit_expr.toRvalue(state, targetVal);
	if (!rval.valid) return false;
	auto bounds = evalRangeBounds(state, rangeNode, rval.typeId, depth);
	scope(exit) freeRangeBounds(bounds);
	if (!bounds.ok) return false;

	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable targetKind = creek.types.typeOf(*state.types, rval.typeId).kind;
	if (creek.types.isFloatKind(targetKind)) {
		immutable loF = creek.emit_state.emitRuntimeFloat(state, rval.typeId, bounds.lowVal.kind == creek.emit_types.ConstantKind.floating ? bounds.lowVal.floatValue : cast(double) bounds.lowVal.signedValue);
		immutable hiF = creek.emit_state.emitRuntimeFloat(state, rval.typeId, bounds.highVal.kind == creek.emit_types.ConstantKind.floating ? bounds.highVal.floatValue : cast(double) bounds.highVal.signedValue);
		immutable geLo = creek.emit_state.emitBinaryCall(state, u1Doir, "std.float.is_greater_equal", rval.doirName, loF);
		immutable failLo = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", geLo);
		if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", failLo, failLabel) == doir.core.strings.refused) return false;
		immutable inHi = creek.emit_state.emitBinaryCall(state, u1Doir, bounds.isExclusive ? "std.float.is_less" : "std.float.is_less_equal", rval.doirName, hiF);
		immutable failHi = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", inHi);
		return creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", failHi, failLabel) != doir.core.strings.refused;
	}
	immutable loI = emitTypedIntConst(state, rval.typeId, bounds.lowVal.signedValue, bounds.lowVal.isUnsigned);
	immutable hiI = emitTypedIntConst(state, rval.typeId, bounds.highVal.signedValue, bounds.highVal.isUnsigned);
	immutable tooLow = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_less", rval.doirName, loI);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", tooLow, failLabel) == doir.core.strings.refused) return false;
	immutable tooHigh = creek.emit_state.emitBinaryCall(state, u1Doir, bounds.isExclusive ? "std.integer.is_greater_equal" : "std.integer.is_greater", rval.doirName, hiI);
	return creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", tooHigh, failLabel) != doir.core.strings.refused;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking every `.field = sub_pattern` in a struct destructuring pattern
private bool emitStructPatternCheck(ref creek.emit_state.EmitState state, ecrs.registry.EntityId structPatNode, const creek.emit_state.EmittedValue recordVal, doir.core.strings.StringId failLabel, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, structPatNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.structFieldPattern) continue;
		immutable subPatList = creek.emit_types.findDirectChild(state, child, rules.switchPatternList);
		if (subPatList == ecrs.registry.invalidEntity) continue;
		immutable identNode = creek.emit_types.findDirectChild(state, child, rules.identifier);
		const fieldName = creek.emit_types.extractIdentifierText(state, identNode);
		immutable path = creek.types.resolvePromotedField(*state.types, recordVal.typeId, fieldName);
		immutable fieldVal = creek.emit_expr.emitProjectUsingPath(state, recordVal, recordVal.typeId, path.steps[0 .. path.stepCount], creek.emit_ns.MemberAccessKind.dot, creek.emit_expr.ProjectionTarget.leafField);
		if (!fieldVal.valid) return false;
		immutable subOk = creek.emit_state.freshName(state, "_psw_fld_");
		if (!emitPatternListDispatch(state, subPatList, fieldVal, subOk, failLabel, depth + 1)) return false;
		emitPlaceLabelLocal(state, subOk);
		state.blockTerminated = false;
	}
	return true;
}

private ecrs.registry.EntityId extractSingleVoidSubPattern(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId subPatList) @trusted {
	if (subPatList == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) subPats;
	scope(exit) fp.dynarray.free(subPats);
	collectSwitchPatterns(state, subPatList, subPats);
	return fp.dynarray.size(subPats) == 1 ? subPats[0] : ecrs.registry.invalidEntity;
}

private bool bindVoidVariantPatternVar(ref creek.emit_state.EmitState state, ecrs.registry.EntityId variantPatNode) @trusted {
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable subList = creek.emit_types.findDirectChild(state, variantPatNode, state.grammar.rules.switchPatternList);
	if (subList == ecrs.registry.invalidEntity) return true;
	immutable subPat = extractSingleVoidSubPattern(state, subList);
	if (subPat == ecrs.registry.invalidEntity || isWildcardPattern(state, subPat)) return true;
	const vBind = matchBindingPattern(state, subPat, voidType);
	if (!vBind.matched) return true;
	creek.emit_state.SymbolEntry sym;
	const nCopy = fp.string.clone(vBind.name);
	const dCopy = fp.string.clone("std.nothing");
	if (nCopy.isNull || dCopy.isNull) {
		if (!nCopy.isNull) { auto owned = cast(fp.string.String) nCopy.get; fp.string.free(owned); }
		if (!dCopy.isNull) { auto owned = cast(fp.string.String) dCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering `void` pattern variable");
	}
	sym.name = cast(fp.string.String) nCopy.get;
	sym.doirName = cast(fp.string.String) dCopy.get;
	sym.typeId = voidType;
	sym.kind = creek.emit_state.SymbolKind.ssaValue;
	sym.isConst = true;
	return creek.emit_state.registerSymbol(state, sym) !is null;
}

// bounded: `creek.emit_state.maxEmitDepth`, binding pattern variables into the active arm scope
private bool emitBindPatternListVars(ref creek.emit_state.EmitState state, ecrs.registry.EntityId patternListNode, const creek.emit_state.EmittedValue targetVal, size_t depth, PatternBindMutability defaultMut = PatternBindMutability.mutable_) @trusted {
	if (patternListNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) patterns;
	scope(exit) fp.dynarray.free(patterns);
	collectSwitchPatterns(state, patternListNode, patterns);
	if (fp.dynarray.size(patterns) != 1) return true;
	immutable patNode = patterns[0];
	const binding = matchBindingPattern(state, patNode, targetVal.typeId);
	if (binding.matched) {
		immutable effMut = binding.isExplicitConst ? PatternBindMutability.immutable_ : defaultMut;
		return binding.isPointerBind
			? bindOnePointerPatternVar(state, binding.name, targetVal, effMut, binding.isExplicitConst)
			: bindOnePatternVar(state, binding.name, targetVal, effMut);
	}

	const rules = &state.grammar.rules;
	immutable inner = unwrapArmBodyInner(state, patNode);
	if (inner == ecrs.registry.invalidEntity) return true;
	immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
	if (innerRule == rules.variantPattern) {
		immutable qualNode = creek.emit_types.findDirectChild(state, inner, rules.qualifiedIdentifier);
		immutable variantIdx = resolveTaggedVariantIndex(state, targetVal.typeId, creek.emit_types.extractIdentifierText(state, qualNode));
		if (variantIdx == fp.pointer.notFound) return true;
		if (creek.types.typeOf(*state.types, targetVal.typeId).variants[variantIdx].isVoidPayload)
			return bindVoidVariantPatternVar(state, inner);
		immutable payloadVal = creek.emit_slice.projectTaggedPayloadLvalue(state, targetVal, variantIdx);
		if (!payloadVal.valid) return false;
		if (creek.types.typeOf(*state.types, targetVal.typeId).variants[variantIdx].isTuplePayload) {
			immutable structPat = creek.emit_types.findDirectChild(state, inner, rules.structPattern);
			return structPat != ecrs.registry.invalidEntity && emitBindStructPatternVars(state, structPat, payloadVal, defaultMut, depth);
		}
		immutable subList = creek.emit_types.findDirectChild(state, inner, rules.switchPatternList);
		return subList != ecrs.registry.invalidEntity && emitBindPatternListVars(state, subList, payloadVal, depth + 1, defaultMut);
	}
	if (innerRule != rules.structPattern)
		return true;
	return emitBindStructPatternVars(state, inner, targetVal, defaultMut, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, binding fields from a `{ .x, .y = pat }` struct pattern
private bool emitBindStructPatternVars(ref creek.emit_state.EmitState state, ecrs.registry.EntityId structPatNode, const creek.emit_state.EmittedValue targetVal, PatternBindMutability defaultMut, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, structPatNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.structFieldPattern) continue;
		immutable identNode = creek.emit_types.findDirectChild(state, child, rules.identifier);
		const fieldName = creek.emit_types.extractIdentifierText(state, identNode);
		immutable path = creek.types.resolvePromotedField(*state.types, targetVal.typeId, fieldName);
		immutable fieldVal = creek.emit_expr.emitProjectUsingPath(state, targetVal, targetVal.typeId, path.steps[0 .. path.stepCount], creek.emit_ns.MemberAccessKind.dot, creek.emit_expr.ProjectionTarget.leafField);
		if (!fieldVal.valid) return false;
		immutable subPatList = creek.emit_types.findDirectChild(state, child, rules.switchPatternList);
		if (subPatList == ecrs.registry.invalidEntity) {
			if (!bindOnePatternVar(state, fieldName, fieldVal, defaultMut)) return false;
		} else {
			if (!emitBindPatternListVars(state, subPatList, fieldVal, depth + 1, defaultMut)) return false;
		}
	}
	return true;
}

private bool bindOnePointerPatternVar(ref creek.emit_state.EmitState state, const(char)[] nameSlice, const creek.emit_state.EmittedValue sourceVal, PatternBindMutability mutability, bool isExplicitConst) @trusted {
	if (!sourceVal.isLvalue)
		return creek.emit_state.failEmit(state, "pointer pattern `*name` requires an addressable lvalue scrutinee");
	immutable pointeeConst = isExplicitConst || sourceVal.isConst || mutability == PatternBindMutability.immutable_;
	immutable ptrQuals = pointeeConst ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none;
	immutable ptrType = creek.types.makePointer(*state.types, sourceVal.typeId, ptrQuals);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable ptrPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, ptrType), state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, ptrPtrDoir, "std.stack.allocate", ptrDoir);
	if (slot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, ptrDoir, "std.pointers.store", slot, sourceVal.doirName) == doir.core.strings.refused)
		return false;

	creek.emit_state.SymbolEntry sym;
	const nameCopy = fp.string.clone(nameSlice);
	const doirCopy = fp.string.clone(doir.core.strings.text(*state.strings, slot));
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering pointer pattern variable");
	}
	sym.name = cast(fp.string.String) nameCopy.get;
	sym.doirName = cast(fp.string.String) doirCopy.get;
	sym.typeId = ptrType;
	sym.kind = creek.emit_state.SymbolKind.localSlot;
	sym.isConst = mutability == PatternBindMutability.immutable_;
	return creek.emit_state.registerSymbol(state, sym) !is null;
}

private bool bindOnePatternVar(ref creek.emit_state.EmitState state, const(char)[] nameSlice, const creek.emit_state.EmittedValue sourceVal, PatternBindMutability mutability) @trusted {
	immutable rval = creek.emit_expr.toRvalue(state, sourceVal);
	if (!rval.valid) return false;
	immutable valDoir = creek.types.ensureDoirType(*state.types, rval.typeId, state.typesBlock, *state.strings);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, rval.typeId), state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", valDoir);
	if (slot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slot, rval.doirName) == doir.core.strings.refused)
		return false;

	creek.emit_state.SymbolEntry sym;
	const nameCopy = fp.string.clone(nameSlice);
	const doirCopy = fp.string.clone(doir.core.strings.text(*state.strings, slot));
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering pattern variable");
	}
	sym.name = cast(fp.string.String) nameCopy.get;
	sym.doirName = cast(fp.string.String) doirCopy.get;
	sym.typeId = rval.typeId;
	sym.kind = creek.emit_state.SymbolKind.localSlot;
	sym.isConst = mutability == PatternBindMutability.immutable_;
	return creek.emit_state.registerSymbol(state, sym) !is null;
}


// --- low-level DOIR helpers --------------------------------------------------

private doir.core.strings.StringId emitTypedIntConst(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, long signedValue, bool isUnsigned) {
	immutable isNeg = !isUnsigned && signedValue < 0 && creek.types.isSignedKind(creek.types.typeOf(*state.types, targetType).kind);
	immutable magnitude = isNeg ? (0UL - cast(ulong) signedValue) : cast(ulong) signedValue;
	return creek.emit_state.emitRuntimeInteger(state, targetType, magnitude, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
}

private void emitPlaceLabelLocal(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelName) {
	immutable lblDoir = doir.core.strings.intern(*state.strings, "std.label");
	immutable callee = doir.core.strings.intern(*state.strings, "std.place_label");
	cast(void) doir.core.builders.pushCall(state.activeBlock, labelName, lblDoir, callee, null);
}

private void emitJumpToLocal(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelName) {
	cast(void) creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to", labelName);
	state.blockTerminated = true;
}


// --- unit tests --------------------------------------------------------------

@system unittest {
	static import creek.syntax.grammar;
	static import ecrs.context;

	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek), "creek grammar loads");

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "type table initializes");
	auto root = doir.core.builders.createRoot(store);

	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "emit state initializes");

	auto parsed = creek.syntax.grammar.parseInto(grammar, store, "constexpr switch (2) { case 1..=3 => 42;\n default => 0;\n }", creek.syntax.grammar.GrammarEntry.standaloneExpression);
	assert(parsed.ok, "comptime switch expression parses");
	state.cstRoot = parsed.root;
	immutable swNode = creek.emit_types.findDirectChild(state, parsed.root, grammar.rules.switchExpression);
	assert(swNode == ecrs.registry.invalidEntity || isComptimeSwitchNode(state, swNode), "comptime switch recognized");
	auto folded = creek.emit_types.evaluateConstantExpr(state, parsed.root);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	assert(folded.kind == creek.emit_types.ConstantKind.integer, "comptime switch folds to integer");
	assert(folded.signedValue == 42, "comptime switch selects matching range arm");
}
