/// Speculative `compiles(...)` and `compiles { ... }` clause evaluation for Creek and strict C23 (`_Compiles`).
/// Evaluates to an `int` compile-time constant (`1` if the code inside compiles cleanly, `0` otherwise) with full rollback of Creek emitter state, type table, and ECRS blocks, and lowers to DOIR `std.compiles` inside parameterized functions and function bodies.
module creek.emit_compiles;

static import creek.comptime_eval;
static import creek.driver;
static import creek.emit_comptime;
static import creek.emit_expr;
static import creek.emit_ns;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import parse.cst;

@nogc nothrow:


// --- public entry points -----------------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, constant-expression folding of `compiles(...)` / `compiles { ... }`
/// Evaluates a `compiles_expression` CST node as a compile-time `int` constant (`1` or `0`).
/// Inside parameterized functions (`state.inParameterizedFn`), returns `ConstantKind.invalid` when the probe depends on unbound generic parameters so `comptime if` lowers it through DOIR `std.compiles` per specialization.
///
/// Params:
///   state = Active emitter state.
///   node = `compiles_expression` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Integer `ConstantValue` (`1` or `0`), or `ConstantKind.invalid` to defer to DOIR specialization.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.emit_state;
/// static import creek.emit_types;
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
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "compiles(1 + 2)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// auto folded = creek.emit_types.evaluateConstantExpr(state, parsed.root);
/// scope(exit) creek.emit_types.freeConstantValue(folded);
/// assert(folded.kind == creek.emit_types.ConstantKind.integer);
/// assert(folded.signedValue == 1);
/// ---
creek.emit_types.ConstantValue evaluateCompilesConstant(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	creek.emit_types.ConstantValue empty;
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity)
		return makeIntConstant(state, 0);

	immutable payload = extractProbePayload(state, node);
	if (payload.node == ecrs.registry.invalidEntity) return makeIntConstant(state, 0);

	ProbeSnapshot snapshot;
	if (!beginProbeSnapshot(state, snapshot)) return makeIntConstant(state, 0);
	scope(exit) rollbackProbeSnapshot(state, snapshot, RollbackMode.full);

	auto probeBlock = doir.core.builders.createRoot(*state.store);
	if (probeBlock.block == ecrs.registry.invalidEntity) return makeIntConstant(state, 0);

	immutable outcome = lowerProbePayload(state, payload, probeBlock, depth + 1);
	if (outcome == PayloadOutcome.failed) return makeIntConstant(state, 0);
	if (outcome == PayloadOutcome.typeValid) return makeIntConstant(state, 1);

	if (state.inParameterizedFn && probeNeedsSpecialization(state, payload.node))
		return empty;

	if (probeNeedsDoirValidation(state, payload.node) && state.mode != creek.emit_state.EmitMode.headerModule && !state.inComptimeExpr) {
		immutable probeScope = snapshot.savedInFunction
			? creek.comptime_eval.CompilesProbeScope.functionBody
			: creek.comptime_eval.CompilesProbeScope.fileScope;
		immutable doirPassed = creek.comptime_eval.evaluateDoirCompilesBlock(state, probeBlock.block, probeScope);
		return makeIntConstant(state, doirPassed ? 1 : 0);
	}
	return makeIntConstant(state, 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, expression lowering of `compiles(...)` / `compiles { ... }`
/// Lowers a `compiles_expression` CST node into DOIR IR producing an `int` value (`1` or `0`).
/// Inside functions, valid lowered probes are emitted as `std.compiles(probe_block)` so DOIR validates both concrete and per-specialization semantics with full rollback; probes rejected by Creek's frontend fold immediately to `0`.
///
/// Params:
///   state = Active emitter state.
///   node = `compiles_expression` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: `EmittedValue` of C type `int`.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.emit_expr;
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
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "compiles(no_such_var)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// immutable emitted = creek.emit_expr.emitRvalue(state, parsed.root);
/// assert(emitted.valid);
/// ---
creek.emit_state.EmittedValue emitCompilesExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity)
		return emitIntLiteralResult(state, intId, 0);

	immutable payload = extractProbePayload(state, node);
	if (payload.node == ecrs.registry.invalidEntity)
		return emitIntLiteralResult(state, intId, 0);

	ProbeSnapshot snapshot;
	if (!beginProbeSnapshot(state, snapshot))
		return emitIntLiteralResult(state, intId, 0);

	immutable probeName = creek.emit_state.freshName(state, "_cmp_blk_");
	immutable blockTypeId = doir.core.strings.intern(*state.strings, "block");
	auto probeBlock = doir.core.builders.pushBlock(state.activeBlock, probeName, blockTypeId);
	if (probeBlock.block == ecrs.registry.invalidEntity) {
		rollbackProbeSnapshot(state, snapshot, RollbackMode.full);
		return emitIntLiteralResult(state, intId, 0);
	}

	immutable outcome = lowerProbePayload(state, payload, probeBlock, depth + 1);
	if (outcome == PayloadOutcome.failed) {
		rollbackProbeSnapshot(state, snapshot, RollbackMode.full);
		return emitIntLiteralResult(state, intId, 0);
	}
	if (outcome == PayloadOutcome.typeValid) {
		rollbackProbeSnapshot(state, snapshot, RollbackMode.full);
		return emitIntLiteralResult(state, intId, 1);
	}

	if (!state.blockTerminated) {
		immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
		cast(void) doir.core.builders.pushCall(probeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.block_result"), nothingArgs[]);
	}
	rollbackProbeSnapshot(state, snapshot, RollbackMode.keepProbeIr);
	return emitStdCompilesCall(state, intId, probeName);
}


// --- payload classification and speculative lowering -------------------------

private enum PayloadKind : ubyte {
	invalid,
	block_,
	typeArg,
	typeName,
	expression_,
}

private enum PayloadOutcome : ubyte {
	failed,
	typeValid,
	irEmitted,
}

private enum RollbackMode : ubyte {
	full,
	keepProbeIr,
}

private struct ProbePayload {
	PayloadKind kind = PayloadKind.invalid;
	ecrs.registry.EntityId node = ecrs.registry.invalidEntity;
}

private ProbePayload extractProbePayload(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockExpression) return ProbePayload(PayloadKind.block_, child);
		if (rule == rules.typeArgument) return ProbePayload(PayloadKind.typeArg, child);
		if (rule == rules.typeName) return ProbePayload(PayloadKind.typeName, child);
		if (rule == rules.expression) return ProbePayload(PayloadKind.expression_, child);
	}
	return ProbePayload.init;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a probe payload into `probeBlock`
private PayloadOutcome lowerProbePayload(ref creek.emit_state.EmitState state, ProbePayload payload, doir.core.builders.BlockBuilder probeBlock, size_t depth) @trusted {
	state.activeBlock = probeBlock;
	state.blockTerminated = false;
	state.failed = false;
	state.unresolvedType = false;
	fp.string.free(state.errorMessage);
	state.errorMessage = fp.string.String.init;

	if (payload.kind == PayloadKind.typeArg) {
		immutable resolved = creek.emit_comptime.resolveTypeExpression(state, payload.node, depth);
		return (resolved != creek.types.invalidType && !state.failed) ? PayloadOutcome.typeValid : PayloadOutcome.failed;
	}
	if (payload.kind == PayloadKind.typeName) {
		immutable resolved = creek.emit_types.resolveTypeName(state, payload.node, depth);
		return (resolved != creek.types.invalidType && !state.failed) ? PayloadOutcome.typeValid : PayloadOutcome.failed;
	}
	if (payload.kind == PayloadKind.expression_)
		return lowerExpressionPayload(state, payload.node, depth);
	return lowerBlockPayload(state, payload.node, depth);
}

private PayloadOutcome lowerExpressionPayload(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, size_t depth) @trusted {
	const trimmed = creek.emit_types.cstTrimmedText(state, exprNode);
	if (isBareQualifiedIdentifier(trimmed)) {
		if (creek.emit_state.lookupSymbol(state, trimmed) is null) {
			if (creek.emit_state.lookupTypedef(state, trimmed) != creek.types.invalidType
				|| creek.emit_ns.lookupDoirPassthroughType(state, trimmed) != creek.types.invalidType)
				return PayloadOutcome.typeValid;
		}
	}
	immutable ctorCheck = tryProbeTypeCtorExpr(state, exprNode, trimmed, depth);
	if (ctorCheck != PayloadOutcome.irEmitted) return ctorCheck;

	immutable savedInFn = state.inFunction;
	if (!state.inFunction) state.inFunction = true;
	scope(exit) state.inFunction = savedInFn;

	immutable emitted = creek.emit_expr.emitExpression(state, exprNode, depth);
	if (!emitted.valid || state.failed) return PayloadOutcome.failed;
	return PayloadOutcome.irEmitted;
}

private PayloadOutcome tryProbeTypeCtorExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, const(char)[] trimmed, size_t depth) @trusted {
	size_t parenPos = fp.pointer.notFound;
	foreach (index, character; trimmed) {
		if (character == '(') { parenPos = index; break; }
	}
	if (parenPos == fp.pointer.notFound || parenPos == 0 || trimmed[$ - 1] != ')')
		return PayloadOutcome.irEmitted;
	const head = trimmed[0 .. parenPos];
	if (!isBareQualifiedIdentifier(head)) return PayloadOutcome.irEmitted;
	const sym = creek.emit_state.lookupSymbol(state, head);
	if (sym is null || sym.kind != creek.emit_state.SymbolKind.typeConstructor)
		return PayloadOutcome.irEmitted;
	immutable resolved = creek.emit_comptime.resolveTypeExpression(state, exprNode, depth + 1);
	return (resolved != creek.types.invalidType && !state.failed) ? PayloadOutcome.typeValid : PayloadOutcome.failed;
}

private PayloadOutcome lowerBlockPayload(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth) @trusted {
	immutable savedInFn = state.inFunction;
	if (!state.inFunction) state.inFunction = true;
	scope(exit) state.inFunction = savedInFn;

	if (state.grammar.dialect != creek.driver.Dialect.creek) {
		if (!creek.emit_stmt.emitStatementNode(state, blockNode, depth) || state.failed)
			return PayloadOutcome.failed;
		return PayloadOutcome.irEmitted;
	}
	immutable emitted = creek.emit_stmt.emitBlockExprValue(state, blockNode, null, creek.types.invalidType, depth);
	if (!emitted.valid || state.failed) return PayloadOutcome.failed;
	return PayloadOutcome.irEmitted;
}


// --- Creek sandbox snapshot and rollback -------------------------------------

private struct TypeEntrySnap {
	bool doirEmitted = false;
	size_t typeNamespace = 0;
	ecrs.registry.EntityId doirBlock = ecrs.registry.invalidEntity;
}

private struct ExistingScopeSnap {
	size_t symbolsLen = 0;
	size_t typedefsLen = 0;
	size_t tagsLen = 0;
	size_t nsAliasesLen = 0;
	size_t usingBindingsLen = 0;
	size_t deferCount = 0;
	size_t vlaCount = 0;
}

private struct ExistingNamespaceSnap {
	size_t symbolsLen = 0;
	size_t typedefsLen = 0;
	size_t tagsLen = 0;
	size_t aliasesLen = 0;
	size_t usingBindingsLen = 0;
	size_t doirBlockLen = 0;
	ecrs.registry.EntityId doirBlock = ecrs.registry.invalidEntity;
}

private struct ExistingOverloadSetSnap {
	size_t membersLen = 0;
	size_t ownerBlockLen = 0;
	ecrs.registry.EntityId ownerBlock = ecrs.registry.invalidEntity;
}

private struct RaiiLocalFlagsSnap {
	bool hasDeferDestroy = false;
	bool destroyedOnCurrentPath = false;
	bool transferredOut = false;
	bool warned = false;
}

private struct ProbeSnapshot {
	ecrs.registry.EntityId savedActiveBlock = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId savedCstRoot = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId savedActiveFunctionEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId savedStdlibCstRoot = ecrs.registry.invalidEntity;
	size_t savedRootLen = 0;
	size_t savedTypesLen = 0;
	size_t savedActiveLen = 0;
	size_t savedScopeDepth = 0;
	size_t savedTypeEntries = 0;
	uint savedNextSyntheticId = 1;
	size_t savedFieldEntities = 0;
	size_t savedLoopStack = 0;
	size_t savedGotoLabels = 0;
	size_t savedPendingGotos = 0;
	size_t savedSwitchStack = 0;
	size_t savedMaterializedExterns = 0;
	size_t savedTypeCtorInstances = 0;
	size_t savedTemplateFnInstances = 0;
	size_t savedOverloadSets = 0;
	size_t savedLambdaTemplates = 0;
	size_t savedLambdaSiteCache = 0;
	size_t savedFnRefCache = 0;
	size_t savedFnRefThunks = 0;
	size_t savedFnParamDefaultSets = 0;
	size_t savedUnittests = 0;
	size_t savedNamespaces = 0;
	size_t savedCurrentNamespace = 0;
	size_t savedDeferLoopFloor = 0;
	size_t savedComptimeScopeFloor = 0;
	size_t savedLambdaScopeFloor = 0;
	size_t savedCurrentFnLambdaCount = 0;
	size_t savedCurrentFuncDepth = 0;
	size_t savedFuncBodyScopeDepth = 0;
	uint savedNextTempId = 1;
	uint savedNextScopeId = 1;
	uint savedNextDeferId = 1;
	uint savedActiveDeferId = 0;
	uint savedCurrentFnInstanceId = 0;
	uint savedNextFnInstanceId = 1;
	doir.core.strings.StringId savedCurrentCtorSelfParam = doir.core.strings.unnamed;
	doir.core.strings.StringId savedErrDeferFailedSlot = doir.core.strings.unnamed;
	doir.core.strings.StringId savedErrDeferErrSlot = doir.core.strings.unnamed;
	creek.types.TypeId savedCurrentReturnType = creek.types.invalidType;
	creek.types.TypeId savedDeducedReturnType = creek.types.invalidType;
	creek.types.TypeId savedExpectedTargetType = creek.types.invalidType;
	creek.types.TypeId savedErrDeferErrType = creek.types.invalidType;
	fp.string.String savedErrorMessage;
	fp.string.String savedWarningText;
	size_t savedRaiiLocals = 0;
	size_t savedPendingCallDtors = 0;
	fp.dynarray.DynamicArray!TypeEntrySnap savedTypeEntrySnaps;
	fp.dynarray.DynamicArray!ExistingScopeSnap savedScopeSnaps;
	fp.dynarray.DynamicArray!ExistingNamespaceSnap savedNamespaceSnaps;
	fp.dynarray.DynamicArray!ExistingOverloadSetSnap savedOverloadSetSnaps;
	fp.dynarray.DynamicArray!RaiiLocalFlagsSnap savedRaiiFlags;
	fp.dynarray.DynamicArray!bool savedLambdaSiteEmitted;
	fp.dynarray.DynamicArray!bool savedSymbolMaterialized;
	bool savedInFunction = false;
	bool savedInParameterizedFn = false;
	bool savedInComptimeExpr = false;
	bool savedEmitPureComptime = false;
	bool savedBlockTerminated = false;
	bool savedHasLibcHandle = false;
	bool savedSawMain = false;
	ubyte savedMainParamCount = 0;
	bool savedUnresolvedType = false;
	bool savedForbidExtern = false;
	bool savedStdlibLoaded = false;
	bool savedInDeferBody = false;
	bool savedSuppressRaiiTempWarning = false;
	bool savedHasPendingCxxTemplate = false;
	bool savedPendingCxxTemplateExplicit = false;
	bool savedCurrentGlobalInitInline = false;
	bool savedInLambda = false;
	bool savedLastInitBindsLocal = false;
	bool savedInTypeBody = false;
	bool savedInExportedScope = false;
	bool savedDeducingReturnType = false;
	bool savedSawValueReturn = false;
	bool savedSawVoidReturn = false;
	bool savedDiscardingExprValue = false;
	bool savedAllowDivergingOr = false;
	bool savedFailed = false;
}

private void freeProbeSnapshotArrays(ref ProbeSnapshot snapshot) {
	fp.dynarray.free(snapshot.savedTypeEntrySnaps);
	fp.dynarray.free(snapshot.savedScopeSnaps);
	fp.dynarray.free(snapshot.savedNamespaceSnaps);
	fp.dynarray.free(snapshot.savedOverloadSetSnaps);
	fp.dynarray.free(snapshot.savedRaiiFlags);
	fp.dynarray.free(snapshot.savedLambdaSiteEmitted);
	fp.dynarray.free(snapshot.savedSymbolMaterialized);
}

private bool captureSnapshotArrays(ref const creek.emit_state.EmitState state, ref ProbeSnapshot snapshot) @trusted {
	foreach (ref typeEntry; fp.dynarray.slice(state.types.entries))
		if (!fp.dynarray.pushBack(snapshot.savedTypeEntrySnaps, TypeEntrySnap(typeEntry.doirEmitted, typeEntry.typeNamespace, typeEntry.doirBlock)))
			return false;
	foreach (ref frame; fp.dynarray.slice(state.scopes))
		if (!fp.dynarray.pushBack(snapshot.savedScopeSnaps, ExistingScopeSnap(fp.dynarray.size(frame.symbols), fp.dynarray.size(frame.typedefs), fp.dynarray.size(frame.tags), fp.dynarray.size(frame.nsAliases), fp.dynarray.size(frame.usingBindings), frame.deferCount, frame.vlaCount)))
			return false;
	foreach (ref nsEntry; fp.dynarray.slice(state.namespaces))
		if (!fp.dynarray.pushBack(snapshot.savedNamespaceSnaps, ExistingNamespaceSnap(fp.dynarray.size(nsEntry.symbols), fp.dynarray.size(nsEntry.typedefs), fp.dynarray.size(nsEntry.tags), fp.dynarray.size(nsEntry.aliases), fp.dynarray.size(nsEntry.usingBindings), blockLength(*state.store, nsEntry.doirBlock), nsEntry.doirBlock)))
			return false;
	foreach (ref ovSet; fp.dynarray.slice(state.overloadSets))
		if (!fp.dynarray.pushBack(snapshot.savedOverloadSetSnaps, ExistingOverloadSetSnap(fp.dynarray.size(ovSet.members), blockLength(*state.store, ovSet.ownerBlock), ovSet.ownerBlock)))
			return false;
	foreach (ref item; fp.dynarray.slice(state.raiiLocals))
		if (!fp.dynarray.pushBack(snapshot.savedRaiiFlags, RaiiLocalFlagsSnap(item.hasDeferDestroy, item.destroyedOnCurrentPath, item.transferredOut, item.warned)))
			return false;
	foreach (ref site; fp.dynarray.slice(state.lambdaSiteCache))
		if (!fp.dynarray.pushBack(snapshot.savedLambdaSiteEmitted, site.operatorEmitted))
			return false;
	return captureMaterializedFlags(state, snapshot.savedSymbolMaterialized);
}

private bool beginProbeSnapshot(ref creek.emit_state.EmitState state, ref ProbeSnapshot snapshot) @trusted {
	snapshot.savedActiveBlock = state.activeBlock.block;
	snapshot.savedCstRoot = state.cstRoot;
	snapshot.savedActiveFunctionEntity = state.activeFunctionEntity;
	snapshot.savedStdlibCstRoot = state.stdlibCstRoot;
	snapshot.savedRootLen = blockLength(*state.store, state.rootBlock.block);
	snapshot.savedTypesLen = blockLength(*state.store, state.typesBlock.block);
	snapshot.savedActiveLen = blockLength(*state.store, state.activeBlock.block);
	snapshot.savedScopeDepth = fp.dynarray.size(state.scopes);
	snapshot.savedTypeEntries = fp.dynarray.size(state.types.entries);
	snapshot.savedNextSyntheticId = state.types.nextSyntheticId;
	snapshot.savedFieldEntities = fp.dynarray.size(state.fieldEntities);
	snapshot.savedLoopStack = fp.dynarray.size(state.loopStack);
	snapshot.savedGotoLabels = fp.dynarray.size(state.gotoLabels);
	snapshot.savedPendingGotos = fp.dynarray.size(state.pendingGotos);
	snapshot.savedSwitchStack = fp.dynarray.size(state.switchStack);
	snapshot.savedMaterializedExterns = fp.dynarray.size(state.materializedExterns);
	snapshot.savedTypeCtorInstances = fp.dynarray.size(state.typeCtorInstances);
	snapshot.savedTemplateFnInstances = fp.dynarray.size(state.templateFnInstances);
	snapshot.savedOverloadSets = fp.dynarray.size(state.overloadSets);
	snapshot.savedLambdaTemplates = fp.dynarray.size(state.lambdaTemplates);
	snapshot.savedLambdaSiteCache = fp.dynarray.size(state.lambdaSiteCache);
	snapshot.savedFnRefCache = fp.dynarray.size(state.fnRefCache);
	snapshot.savedFnRefThunks = fp.dynarray.size(state.fnRefThunks);
	snapshot.savedFnParamDefaultSets = fp.dynarray.size(state.fnParamDefaultSets);
	snapshot.savedUnittests = fp.dynarray.size(state.unittests);
	snapshot.savedNamespaces = fp.dynarray.size(state.namespaces);
	snapshot.savedCurrentNamespace = state.currentNamespace;
	snapshot.savedRaiiLocals = fp.dynarray.size(state.raiiLocals);
	snapshot.savedPendingCallDtors = fp.dynarray.size(state.pendingCallDtors);
	saveScalarFlags(state, snapshot);

	if (!captureSnapshotArrays(state, snapshot) || !creek.emit_state.pushScope(state)) {
		freeProbeSnapshotArrays(snapshot);
		return false;
	}
	snapshot.savedErrorMessage = state.errorMessage;
	state.errorMessage = fp.string.String.init;
	snapshot.savedWarningText = state.warningText;
	state.warningText = fp.string.String.init;
	return true;
}

private void saveScalarFlags(ref const creek.emit_state.EmitState state, ref ProbeSnapshot snapshot) {
	snapshot.savedDeferLoopFloor = state.deferLoopFloor;
	snapshot.savedComptimeScopeFloor = state.comptimeScopeFloor;
	snapshot.savedLambdaScopeFloor = state.lambdaScopeFloor;
	snapshot.savedCurrentFnLambdaCount = state.currentFnLambdaCount;
	snapshot.savedCurrentFuncDepth = state.currentFuncDepth;
	snapshot.savedFuncBodyScopeDepth = state.funcBodyScopeDepth;
	snapshot.savedNextTempId = state.nextTempId;
	snapshot.savedNextScopeId = state.nextScopeId;
	snapshot.savedNextDeferId = state.nextDeferId;
	snapshot.savedActiveDeferId = state.activeDeferId;
	snapshot.savedCurrentFnInstanceId = state.currentFnInstanceId;
	snapshot.savedNextFnInstanceId = state.nextFnInstanceId;
	snapshot.savedCurrentCtorSelfParam = state.currentCtorSelfParam;
	snapshot.savedErrDeferFailedSlot = state.errDeferFailedSlot;
	snapshot.savedErrDeferErrSlot = state.errDeferErrSlot;
	snapshot.savedCurrentReturnType = state.currentReturnType;
	snapshot.savedDeducedReturnType = state.deducedReturnType;
	snapshot.savedExpectedTargetType = state.expectedTargetType;
	snapshot.savedErrDeferErrType = state.errDeferErrType;
	snapshot.savedInFunction = state.inFunction;
	snapshot.savedInParameterizedFn = state.inParameterizedFn;
	snapshot.savedInComptimeExpr = state.inComptimeExpr;
	snapshot.savedEmitPureComptime = state.emitPureComptime;
	snapshot.savedBlockTerminated = state.blockTerminated;
	snapshot.savedHasLibcHandle = state.hasLibcHandle;
	snapshot.savedSawMain = state.sawMain;
	snapshot.savedMainParamCount = state.mainParamCount;
	snapshot.savedUnresolvedType = state.unresolvedType;
	snapshot.savedForbidExtern = state.forbidExternMaterialization;
	snapshot.savedStdlibLoaded = state.stdlibLoaded;
	snapshot.savedInDeferBody = state.inDeferBody;
	snapshot.savedSuppressRaiiTempWarning = state.suppressRaiiTempWarning;
	snapshot.savedHasPendingCxxTemplate = state.hasPendingCxxTemplate;
	snapshot.savedPendingCxxTemplateExplicit = state.pendingCxxTemplateExplicit;
	snapshot.savedCurrentGlobalInitInline = state.currentGlobalInitInline;
	snapshot.savedInLambda = state.inLambda;
	snapshot.savedLastInitBindsLocal = state.lastInitBindsLocal;
	snapshot.savedInTypeBody = state.inTypeBody;
	snapshot.savedInExportedScope = state.inExportedScope;
	snapshot.savedDeducingReturnType = state.deducingReturnType;
	snapshot.savedSawValueReturn = state.sawValueReturn;
	snapshot.savedSawVoidReturn = state.sawVoidReturn;
	snapshot.savedDiscardingExprValue = state.discardingExprValue;
	snapshot.savedAllowDivergingOr = state.allowDivergingOr;
	snapshot.savedFailed = state.failed;
}

private void restoreTransientScalarFlags(ref creek.emit_state.EmitState state, ref const ProbeSnapshot snapshot) {
	state.activeBlock.block = snapshot.savedActiveBlock;
	state.cstRoot = snapshot.savedCstRoot;
	state.activeFunctionEntity = snapshot.savedActiveFunctionEntity;
	state.currentNamespace = snapshot.savedCurrentNamespace;
	state.deferLoopFloor = snapshot.savedDeferLoopFloor;
	state.comptimeScopeFloor = snapshot.savedComptimeScopeFloor;
	state.lambdaScopeFloor = snapshot.savedLambdaScopeFloor;
	state.currentFuncDepth = snapshot.savedCurrentFuncDepth;
	state.funcBodyScopeDepth = snapshot.savedFuncBodyScopeDepth;
	state.activeDeferId = snapshot.savedActiveDeferId;
	state.currentFnInstanceId = snapshot.savedCurrentFnInstanceId;
	state.currentCtorSelfParam = snapshot.savedCurrentCtorSelfParam;
	state.errDeferFailedSlot = snapshot.savedErrDeferFailedSlot;
	state.errDeferErrSlot = snapshot.savedErrDeferErrSlot;
	state.currentReturnType = snapshot.savedCurrentReturnType;
	state.deducedReturnType = snapshot.savedDeducedReturnType;
	state.expectedTargetType = snapshot.savedExpectedTargetType;
	state.errDeferErrType = snapshot.savedErrDeferErrType;
	state.inFunction = snapshot.savedInFunction;
	state.inParameterizedFn = snapshot.savedInParameterizedFn;
	state.inComptimeExpr = snapshot.savedInComptimeExpr;
	state.emitPureComptime = snapshot.savedEmitPureComptime;
	state.blockTerminated = snapshot.savedBlockTerminated;
	state.unresolvedType = snapshot.savedUnresolvedType;
	state.forbidExternMaterialization = snapshot.savedForbidExtern;
	state.inDeferBody = snapshot.savedInDeferBody;
	state.suppressRaiiTempWarning = snapshot.savedSuppressRaiiTempWarning;
	state.hasPendingCxxTemplate = snapshot.savedHasPendingCxxTemplate;
	state.pendingCxxTemplateExplicit = snapshot.savedPendingCxxTemplateExplicit;
	state.currentGlobalInitInline = snapshot.savedCurrentGlobalInitInline;
	state.inLambda = snapshot.savedInLambda;
	state.lastInitBindsLocal = snapshot.savedLastInitBindsLocal;
	state.inTypeBody = snapshot.savedInTypeBody;
	state.inExportedScope = snapshot.savedInExportedScope;
	state.deducingReturnType = snapshot.savedDeducingReturnType;
	state.sawValueReturn = snapshot.savedSawValueReturn;
	state.sawVoidReturn = snapshot.savedSawVoidReturn;
	state.discardingExprValue = snapshot.savedDiscardingExprValue;
	state.allowDivergingOr = snapshot.savedAllowDivergingOr;
	state.failed = snapshot.savedFailed;
}

private void rollbackProbeSnapshot(ref creek.emit_state.EmitState state, ref ProbeSnapshot snapshot, RollbackMode mode) @trusted {
	while (fp.dynarray.size(state.scopes) > snapshot.savedScopeDepth)
		creek.emit_state.popScope(state);
	foreach (index, ref snap; fp.dynarray.slice(snapshot.savedScopeSnaps)) {
		if (index >= fp.dynarray.size(state.scopes)) break;
		state.scopes[index].deferCount = snap.deferCount;
		state.scopes[index].vlaCount = snap.vlaCount;
	}
	truncateLoopAndControlStacks(state, snapshot);

	fp.string.free(state.errorMessage);
	state.errorMessage = snapshot.savedErrorMessage;
	snapshot.savedErrorMessage = fp.string.String.init;
	fp.string.free(state.warningText);
	state.warningText = snapshot.savedWarningText;
	snapshot.savedWarningText = fp.string.String.init;
	restoreRaiiLocals(state, snapshot);
	restoreTransientScalarFlags(state, snapshot);

	if (mode == RollbackMode.full)
		rollbackPersistentEmitState(state, snapshot);

	freeProbeSnapshotArrays(snapshot);
}

private void restoreRaiiLocals(ref creek.emit_state.EmitState state, ref const ProbeSnapshot snapshot) {
	if (fp.dynarray.size(state.pendingCallDtors) > snapshot.savedPendingCallDtors)
		cast(void) fp.dynarray.removeLast(state.pendingCallDtors, fp.dynarray.size(state.pendingCallDtors) - snapshot.savedPendingCallDtors);
	auto raiiSlice = fp.dynarray.slice(state.raiiLocals);
	if (raiiSlice.length > snapshot.savedRaiiLocals) {
		foreach (ref item; raiiSlice[snapshot.savedRaiiLocals .. $])
			fp.string.free(item.name);
		cast(void) fp.dynarray.removeLast(state.raiiLocals, raiiSlice.length - snapshot.savedRaiiLocals);
	}
	auto kept = fp.dynarray.slice(state.raiiLocals);
	foreach (index, ref snap; fp.dynarray.slice(snapshot.savedRaiiFlags)) {
		if (index >= kept.length) break;
		kept[index].hasDeferDestroy = snap.hasDeferDestroy;
		kept[index].destroyedOnCurrentPath = snap.destroyedOnCurrentPath;
		kept[index].transferredOut = snap.transferredOut;
		kept[index].warned = snap.warned;
	}
}

private void rollbackPersistentEmitState(ref creek.emit_state.EmitState state, ref ProbeSnapshot snapshot) @trusted {
	truncateBlock(*state.store, state.activeBlock.block, snapshot.savedActiveLen);
	truncateBlock(*state.store, state.typesBlock.block, snapshot.savedTypesLen);
	truncateBlock(*state.store, state.rootBlock.block, snapshot.savedRootLen);
	truncateTypeTable(*state.types, snapshot.savedTypeEntries, snapshot.savedNextSyntheticId, fp.dynarray.slice(snapshot.savedTypeEntrySnaps));
	truncateExistingScopes(state, fp.dynarray.slice(snapshot.savedScopeSnaps));
	truncateNamespaces(state, snapshot.savedNamespaces, fp.dynarray.slice(snapshot.savedNamespaceSnaps));
	truncateOverloadSets(state, snapshot.savedOverloadSets, fp.dynarray.slice(snapshot.savedOverloadSetSnaps));
	restoreMaterializedFlags(state, fp.dynarray.slice(snapshot.savedSymbolMaterialized));

	if (fp.dynarray.size(state.fieldEntities) > snapshot.savedFieldEntities)
		cast(void) fp.dynarray.removeLast(state.fieldEntities, fp.dynarray.size(state.fieldEntities) - snapshot.savedFieldEntities);
	truncateStringArray(state.materializedExterns, snapshot.savedMaterializedExterns);
	truncateTypeCtorInstances(state.typeCtorInstances, snapshot.savedTypeCtorInstances);
	truncateTemplateFnInstances(state.templateFnInstances, snapshot.savedTemplateFnInstances);
	truncateLambdaCaches(state, snapshot);
	truncateFnParamDefaultSets(state.fnParamDefaultSets, snapshot.savedFnParamDefaultSets);
	truncateUnittests(state.unittests, snapshot.savedUnittests);
	state.currentFnLambdaCount = snapshot.savedCurrentFnLambdaCount;
	state.nextFnInstanceId = snapshot.savedNextFnInstanceId;
	state.nextTempId = snapshot.savedNextTempId;
	state.nextScopeId = snapshot.savedNextScopeId;
	state.nextDeferId = snapshot.savedNextDeferId;
	state.hasLibcHandle = snapshot.savedHasLibcHandle;
	state.sawMain = snapshot.savedSawMain;
	state.mainParamCount = snapshot.savedMainParamCount;
	state.stdlibLoaded = snapshot.savedStdlibLoaded;
	state.stdlibCstRoot = snapshot.savedStdlibCstRoot;
}

private void truncateLoopAndControlStacks(ref creek.emit_state.EmitState state, ref const ProbeSnapshot snapshot) {
	while (fp.dynarray.size(state.loopStack) > snapshot.savedLoopStack)
		creek.emit_state.popLoopTarget(state);
	auto labels = fp.dynarray.slice(state.gotoLabels);
	if (labels.length > snapshot.savedGotoLabels) {
		foreach (ref entry; labels[snapshot.savedGotoLabels .. $]) {
			fp.string.free(entry.name);
			fp.dynarray.free(entry.scopeChain);
		}
		cast(void) fp.dynarray.removeLast(state.gotoLabels, labels.length - snapshot.savedGotoLabels);
	}
	auto pending = fp.dynarray.slice(state.pendingGotos);
	if (pending.length > snapshot.savedPendingGotos) {
		foreach (ref entry; pending[snapshot.savedPendingGotos .. $]) {
			fp.string.free(entry.targetName);
			fp.dynarray.free(entry.scopeChain);
		}
		cast(void) fp.dynarray.removeLast(state.pendingGotos, pending.length - snapshot.savedPendingGotos);
	}
	auto switches = fp.dynarray.slice(state.switchStack);
	if (switches.length > snapshot.savedSwitchStack) {
		foreach (ref frame; switches[snapshot.savedSwitchStack .. $])
			fp.dynarray.free(frame.bindings);
		cast(void) fp.dynarray.removeLast(state.switchStack, switches.length - snapshot.savedSwitchStack);
	}
}


// --- small helpers -----------------------------------------------------------

private creek.emit_types.ConstantValue makeIntConstant(ref creek.emit_state.EmitState state, long value) {
	creek.emit_types.ConstantValue result;
	result.kind = creek.emit_types.ConstantKind.integer;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	result.signedValue = value;
	return result;
}

private creek.emit_state.EmittedValue emitIntLiteralResult(ref creek.emit_state.EmitState state, creek.types.TypeId intId, ulong value) {
	immutable name = creek.emit_state.emitRuntimeInteger(state, intId, value, creek.emit_state.SignKind.positive);
	return creek.emit_state.EmittedValue(name, intId, false, false, name != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitStdCompilesCall(ref creek.emit_state.EmitState state, creek.types.TypeId intId, doir.core.strings.StringId probeName) {
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable flagName = creek.emit_state.emitUnaryCall(state, u1Doir, "std.compiles", probeName);
	if (flagName == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable widened = creek.emit_state.emitUnaryCall(state, intDoir, "std.numbers.widen", flagName);
	if (widened == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (state.emitPureComptime)
		return creek.emit_state.EmittedValue(widened, intId, false, false, true);
	immutable runtimeVal = creek.emit_state.emitUnaryCall(state, intDoir, "std.comptime_to_runtime", widened);
	return creek.emit_state.EmittedValue(runtimeVal, intId, false, false, runtimeVal != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning probe subtree for `typeParam` or `comptimeParam` references
private bool probeNeedsSpecialization(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.qualifiedIdentifier || rule == rules.typedefOrTypeCall) {
		const text = creek.emit_types.extractIdentifierText(state, node);
		immutable savedFailed = state.failed;
		if (const sym = creek.emit_state.lookupSymbol(state, text)) {
			state.failed = savedFailed;
			if (sym.kind == creek.emit_state.SymbolKind.typeParam || sym.kind == creek.emit_state.SymbolKind.comptimeParam)
				return true;
			if (sym.typeId != creek.types.invalidType && creek.types.containsTypeParam(*state.types, sym.typeId))
				return true;
		}
		state.failed = savedFailed;
		immutable td = creek.emit_state.lookupTypedef(state, text);
		state.failed = savedFailed;
		if (td != creek.types.invalidType && creek.types.containsTypeParam(*state.types, td))
			return true;
	}
	if (rule == rules.languageBlock) return true;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (probeNeedsSpecialization(state, child, depth + 1)) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, detecting DOIR passthrough, `language "doir"`, or `comptime` inside a concrete probe
private bool probeNeedsDoirValidation(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const raw = creek.emit_types.cstTrimmedText(state, node);
	if (fp.string.contains(raw, "doir::") || fp.string.contains(raw, "language") || fp.string.contains(raw, "_Language"))
		return true;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.qualifiedIdentifier) {
		immutable savedFailed = state.failed;
		const sym = creek.emit_state.lookupSymbol(state, creek.emit_types.extractIdentifierText(state, node));
		state.failed = savedFailed;
		if (sym !is null && sym.kind == creek.emit_state.SymbolKind.doirSymbol) return true;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (probeNeedsDoirValidation(state, child, depth + 1)) return true;
	return false;
}

private bool isBareQualifiedIdentifier(const(char)[] text) @safe {
	if (text.length == 0) return false;
	foreach (index, character; text) {
		immutable isAlpha = (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z') || character == '_';
		immutable isDigit = character >= '0' && character <= '9';
		if (character == ':') continue;
		if (index == 0 && !isAlpha) return false;
		if (!isAlpha && !isDigit) return false;
	}
	return true;
}

private size_t blockLength(ref const ecrs.context.Context store, ecrs.registry.EntityId blockEntity) {
	if (blockEntity == ecrs.registry.invalidEntity) return 0;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	return block is null ? 0 : fp.dynarray.size(block.related);
}

private void truncateBlock(ref ecrs.context.Context store, ecrs.registry.EntityId blockEntity, size_t savedLength) {
	if (blockEntity == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, blockEntity)) return;
	auto block = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, blockEntity);
	immutable current = fp.dynarray.size(block.related);
	if (current > savedLength)
		cast(void) fp.dynarray.removeLast(block.related, current - savedLength);
}

private void truncateTypeTable(ref creek.types.TypeTable table, size_t savedLength, uint savedSyntheticId, const(TypeEntrySnap)[] savedSnaps) {
	auto entries = fp.dynarray.slice(table.entries);
	foreach (index; 0 .. savedLength) {
		if (index >= entries.length || index >= savedSnaps.length) break;
		entries[index].doirEmitted = savedSnaps[index].doirEmitted;
		entries[index].typeNamespace = savedSnaps[index].typeNamespace;
		entries[index].doirBlock = savedSnaps[index].doirBlock;
	}
	if (entries.length > savedLength)
		creek.types.truncateEntries(table, savedLength);
	table.nextSyntheticId = savedSyntheticId;
}

private void truncateSymbolArray(ref fp.dynarray.DynamicArray!(creek.emit_state.SymbolEntry) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $])
			creek.emit_state.freeSymbolEntry(item);
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}

private void truncateTypedefArray(ref fp.dynarray.DynamicArray!(creek.emit_state.TypedefEntry) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $])
			fp.string.free(item.name);
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}

private void truncateTagArray(ref fp.dynarray.DynamicArray!(creek.emit_state.TagEntry) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $])
			fp.string.free(item.name);
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}

private void truncateAliasArray(ref fp.dynarray.DynamicArray!(creek.emit_state.NamespaceAlias) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $])
			fp.string.free(item.aliasName);
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}

private void truncateUsingArray(ref fp.dynarray.DynamicArray!(creek.emit_state.UsingBinding) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $])
			fp.string.free(item.name);
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}

private void truncateExistingScopes(ref creek.emit_state.EmitState state, const(ExistingScopeSnap)[] snaps) {
	auto frames = fp.dynarray.slice(state.scopes);
	foreach (index, ref snap; snaps) {
		if (index >= frames.length) break;
		creek.emit_state.removeIndexedTail(fp.dynarray.slice(frames[index].symbols), frames[index].symbolIndex, snap.symbolsLen);
		creek.emit_state.removeIndexedTail(fp.dynarray.slice(frames[index].typedefs), frames[index].typedefIndex, snap.typedefsLen);
		creek.emit_state.removeIndexedTail(fp.dynarray.slice(frames[index].tags), frames[index].tagIndex, snap.tagsLen);
		truncateSymbolArray(frames[index].symbols, snap.symbolsLen);
		truncateTypedefArray(frames[index].typedefs, snap.typedefsLen);
		truncateTagArray(frames[index].tags, snap.tagsLen);
		truncateAliasArray(frames[index].nsAliases, snap.nsAliasesLen);
		truncateUsingArray(frames[index].usingBindings, snap.usingBindingsLen);
	}
}

private void truncateNamespaces(ref creek.emit_state.EmitState state, size_t savedLength, const(ExistingNamespaceSnap)[] snaps) @trusted {
	auto entries = fp.dynarray.slice(state.namespaces);
	if (entries.length > savedLength) {
		foreach (ref nsEntry; entries[savedLength .. $])
			creek.emit_state.freeNamespaceEntry(nsEntry);
		cast(void) fp.dynarray.removeLast(state.namespaces, entries.length - savedLength);
	}
	auto kept = fp.dynarray.slice(state.namespaces);
	foreach (index, ref snap; snaps) {
		if (index >= kept.length) break;
		truncateBlock(*state.store, snap.doirBlock, snap.doirBlockLen);
		kept[index].doirBlock = snap.doirBlock;
		creek.emit_state.removeIndexedTail(fp.dynarray.slice(kept[index].symbols), kept[index].symbolIndex, snap.symbolsLen);
		creek.emit_state.removeIndexedTail(fp.dynarray.slice(kept[index].typedefs), kept[index].typedefIndex, snap.typedefsLen);
		creek.emit_state.removeIndexedTail(fp.dynarray.slice(kept[index].tags), kept[index].tagIndex, snap.tagsLen);
		truncateSymbolArray(kept[index].symbols, snap.symbolsLen);
		truncateTypedefArray(kept[index].typedefs, snap.typedefsLen);
		truncateTagArray(kept[index].tags, snap.tagsLen);
		truncateAliasArray(kept[index].aliases, snap.aliasesLen);
		truncateUsingArray(kept[index].usingBindings, snap.usingBindingsLen);
	}
}

private void truncateOverloadSets(ref creek.emit_state.EmitState state, size_t savedLength, const(ExistingOverloadSetSnap)[] snaps) @trusted {
	auto sets = fp.dynarray.slice(state.overloadSets);
	if (sets.length > savedLength) {
		foreach (ref ovSet; sets[savedLength .. $]) {
			fp.string.free(ovSet.name);
			fp.string.free(ovSet.doirName);
			foreach (ref member; fp.dynarray.slice(ovSet.members))
				creek.emit_state.freeSymbolEntry(member);
			fp.dynarray.free(ovSet.members);
		}
		cast(void) fp.dynarray.removeLast(state.overloadSets, sets.length - savedLength);
	}
	auto kept = fp.dynarray.slice(state.overloadSets);
	foreach (index, ref snap; snaps) {
		if (index >= kept.length) break;
		truncateBlock(*state.store, snap.ownerBlock, snap.ownerBlockLen);
		truncateSymbolArray(kept[index].members, snap.membersLen);
	}
}

private void truncateTemplateFnInstances(ref fp.dynarray.DynamicArray!(creek.emit_state.TemplateFnInstance) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $]) {
			fp.string.free(item.specKey);
			fp.string.free(item.doirName);
		}
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}

private void truncateLambdaCaches(ref creek.emit_state.EmitState state, ref const ProbeSnapshot snapshot) {
	auto tmpls = fp.dynarray.slice(state.lambdaTemplates);
	if (tmpls.length > snapshot.savedLambdaTemplates) {
		foreach (ref tmpl; tmpls[snapshot.savedLambdaTemplates .. $]) {
			fp.string.free(tmpl.selfName);
			foreach (ref cap; fp.dynarray.slice(tmpl.captures)) fp.string.free(cap.name);
			fp.dynarray.free(tmpl.captures);
		}
		cast(void) fp.dynarray.removeLast(state.lambdaTemplates, tmpls.length - snapshot.savedLambdaTemplates);
	}
	auto sites = fp.dynarray.slice(state.lambdaSiteCache);
	if (sites.length > snapshot.savedLambdaSiteCache) {
		foreach (ref site; sites[snapshot.savedLambdaSiteCache .. $]) {
			foreach (ref cap; fp.dynarray.slice(site.captures)) fp.string.free(cap.name);
			fp.dynarray.free(site.captures);
			fp.dynarray.free(site.initExprNodes);
		}
		cast(void) fp.dynarray.removeLast(state.lambdaSiteCache, sites.length - snapshot.savedLambdaSiteCache);
	}
	auto keptSites = fp.dynarray.slice(state.lambdaSiteCache);
	foreach (index, wasEmitted; fp.dynarray.slice(snapshot.savedLambdaSiteEmitted))
		if (index < keptSites.length) keptSites[index].operatorEmitted = wasEmitted;
	if (fp.dynarray.size(state.fnRefCache) > snapshot.savedFnRefCache)
		cast(void) fp.dynarray.removeLast(state.fnRefCache, fp.dynarray.size(state.fnRefCache) - snapshot.savedFnRefCache);
	auto thunks = fp.dynarray.slice(state.fnRefThunks);
	if (thunks.length > snapshot.savedFnRefThunks) {
		foreach (ref item; thunks[snapshot.savedFnRefThunks .. $]) {
			fp.string.free(item.key);
			fp.string.free(item.thunkDoirName);
		}
		cast(void) fp.dynarray.removeLast(state.fnRefThunks, thunks.length - snapshot.savedFnRefThunks);
	}
}

private void truncateFnParamDefaultSets(ref fp.dynarray.DynamicArray!(fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo)) sets, size_t savedLength) {
	auto slice = fp.dynarray.slice(sets);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $])
			fp.dynarray.free(item);
		cast(void) fp.dynarray.removeLast(sets, slice.length - savedLength);
	}
}

private bool captureMaterializedFlags(ref const creek.emit_state.EmitState state, ref fp.dynarray.DynamicArray!bool flags) {
	foreach (ref scopeFrame; fp.dynarray.slice(state.scopes))
		foreach (ref sym; fp.dynarray.slice(scopeFrame.symbols))
			if (!fp.dynarray.pushBack(flags, sym.doirMaterialized)) return false;
	foreach (ref nsEntry; fp.dynarray.slice(state.namespaces))
		foreach (ref sym; fp.dynarray.slice(nsEntry.symbols))
			if (!fp.dynarray.pushBack(flags, sym.doirMaterialized)) return false;
	return true;
}

private void restoreMaterializedFlags(ref creek.emit_state.EmitState state, const(bool)[] flags) {
	size_t cursor = 0;
	foreach (ref scopeFrame; fp.dynarray.slice(state.scopes))
		foreach (ref sym; fp.dynarray.slice(scopeFrame.symbols))
			if (cursor < flags.length) sym.doirMaterialized = flags[cursor++];
	foreach (ref nsEntry; fp.dynarray.slice(state.namespaces))
		foreach (ref sym; fp.dynarray.slice(nsEntry.symbols))
			if (cursor < flags.length) sym.doirMaterialized = flags[cursor++];
}

private void truncateStringArray(ref fp.dynarray.DynamicArray!(fp.string.String) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $])
			fp.string.free(item);
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}

private void truncateTypeCtorInstances(ref fp.dynarray.DynamicArray!(creek.emit_state.TypeCtorInstance) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $]) {
			fp.string.free(item.ctorName);
			fp.dynarray.free(item.argTypes);
			fp.dynarray.free(item.argValues);
		}
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}

private void truncateUnittests(ref fp.dynarray.DynamicArray!(creek.emit_state.UnittestRecord) items, size_t savedLength) {
	auto slice = fp.dynarray.slice(items);
	if (slice.length > savedLength) {
		foreach (ref item; slice[savedLength .. $]) {
			fp.string.free(item.displayName);
			fp.string.free(item.runnerDoirName);
		}
		cast(void) fp.dynarray.removeLast(items, slice.length - savedLength);
	}
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Compiles clauses evaluate valid and invalid expressions/blocks cleanly and roll back all state.
	static import creek.driver;
	static import creek.syntax.grammar;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek), "creek grammar loads");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "types initialize");
	auto root = doir.core.builders.createRoot(store);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "emit state initializes");

	auto setup = creek.syntax.grammar.parseInto(grammar, store, "struct Point { int x; int y; }; int add2(int a, int b) { return a + b; }\n");
	assert(setup.ok, "setup parses");
	state.cstRoot = setup.root;
	assert(creek.emit_stmt.emitTranslationUnit(state, setup.root), "setup emits");

	static immutable string[8] probes = [
		"compiles(1 + 2)",
		"compiles(no_such_var + 1)",
		"compiles(struct Point)",
		"compiles { struct Point p; p.x; }",
		"compiles { struct Point p; p.z; }",
		"compiles(add2(1, 2))",
		"compiles(add2(1))",
		"compiles { struct Point a; struct Point b; a + b; }",
	];
	immutable long[8] expected = [1, 0, 1, 1, 0, 1, 0, 0];
	foreach (index, source; probes) {
		auto parsed = creek.syntax.grammar.parseInto(grammar, store, source, creek.syntax.grammar.GrammarEntry.standaloneExpression);
		assert(parsed.ok, "probe parses");
		state.cstRoot = parsed.root;
		auto folded = creek.emit_types.evaluateConstantExpr(state, parsed.root);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		assert(folded.kind == creek.emit_types.ConstantKind.integer, "compiles folds to integer");
		assert(folded.signedValue == expected[index], "compiles result matches expected 0/1");
		assert(!state.failed, "compiles never leaves emitter failed");
	}
}

@system unittest {
	// Speculative `compiles` probes creating structs, enum unions, lambdas, template instances, and overloads roll back every persistent cache.
	static import creek.driver;
	static import creek.syntax.grammar;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek), "creek grammar loads");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "types initialize");
	auto root = doir.core.builders.createRoot(store);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "emit state initializes");

	auto setup = creek.syntax.grammar.parseInto(grammar, store, "int to_int(auto x) { return (int) x; }\nint ov(int a) { return a; }\nint ov(double a) { return (int) a; }\n");
	assert(setup.ok, "setup parses");
	state.cstRoot = setup.root;
	assert(creek.emit_stmt.emitTranslationUnit(state, setup.root), "setup emits");

	immutable typesBefore = fp.dynarray.size(types.entries);
	immutable nsBefore = fp.dynarray.size(state.namespaces);
	immutable tmplBefore = fp.dynarray.size(state.templateFnInstances);
	immutable lamSiteBefore = fp.dynarray.size(state.lambdaSiteCache);
	immutable lamTmplBefore = fp.dynarray.size(state.lambdaTemplates);
	immutable fnRefBefore = fp.dynarray.size(state.fnRefCache);
	immutable ovBefore = fp.dynarray.size(state.overloadSets);
	immutable defBefore = fp.dynarray.size(state.fnParamDefaultSets);

	static immutable string[6] rollbackProbes = [
		"compiles { enum union ProbeU { A(int v); B; }; ProbeU u = .A(1); u; }",
		"compiles { auto lam = [](int x) { return x + 1; }; lam(2); }",
		"compiles { auto glam = [](auto x) { return x; }; glam(3); }",
		"compiles { to_int(42); }",
		"compiles { auto s = creek::overload_set(ov); s(1); }",
		"compiles { creek::FunctionReference(int(int)) f = [](int x) { return x; }; f(1); }",
	];
	foreach (source; rollbackProbes) {
		auto parsed = creek.syntax.grammar.parseInto(grammar, store, source, creek.syntax.grammar.GrammarEntry.standaloneExpression);
		assert(parsed.ok, "rollback probe parses");
		state.cstRoot = parsed.root;
		auto folded = creek.emit_types.evaluateConstantExpr(state, parsed.root);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		assert(folded.kind == creek.emit_types.ConstantKind.integer, "rollback probe folds to int");
		assert(folded.signedValue == 1, "rollback probe succeeds");
		assert(fp.dynarray.size(types.entries) == typesBefore, "type table rolled back");
		assert(fp.dynarray.size(state.namespaces) == nsBefore, "namespaces rolled back");
		assert(fp.dynarray.size(state.templateFnInstances) == tmplBefore, "template instances rolled back");
		assert(fp.dynarray.size(state.lambdaSiteCache) == lamSiteBefore, "lambda site cache rolled back");
		assert(fp.dynarray.size(state.lambdaTemplates) == lamTmplBefore, "lambda templates rolled back");
		assert(fp.dynarray.size(state.fnRefCache) == fnRefBefore, "fn_ref cache rolled back");
		assert(fp.dynarray.size(state.overloadSets) == ovBefore, "overload sets rolled back");
		assert(fp.dynarray.size(state.fnParamDefaultSets) == defBefore, "default sets rolled back");
	}
}
