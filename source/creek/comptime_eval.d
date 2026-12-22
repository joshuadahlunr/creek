/// Mid-frontend DOIR comptime evaluator (`CK-MidComptime`, `H-Det`).
/// Evaluates Creek `comptime` expressions, `comptime { ... }` blocks, `comptime if`/`for`/`while` conditions, `compiles(...)` probes, and compile-time function calls directly in the shared ECRS store over a lazily cached `doir.build.openSharedBase` session (`evaluateScratch`, zero text roundtrip).
module creek.comptime_eval;

static import creek.driver;
static import creek.emit_expr;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
static import creek.types;
static import doir.build;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import doir.query;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import parse.cst;

@nogc nothrow:


// --- persistent shared-base session ------------------------------------------

private struct ComptimeSession {
	void* rawBacking = null;
	doir.query.QueryEngine* engine = null;
	doir.query.QueryEngine ownedEngine;
	bool ownsEngine = false;
	doir.build.Build build;
}

private struct BorrowedParent {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId originalParent = ecrs.registry.invalidEntity;
}


// --- public entry points -----------------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, lowering a Creek expression or `comptime { ... }` block into a live DOIR scratch evaluation
/// Evaluates `node` (an expression or `block_expression`) at compile time directly in the shared ECRS store via `doir.build.evaluateScratch` (`CK-MidComptime`).
/// Respects `state.comptimeHost` (`auto_`, `jit`, or `mizu`) for `H-Det` parity and reuses one `openSharedBase` lower tower across all compile-time evaluations in `state`.
///
/// Params:
///   state = Active emitter state containing previously lowered types and functions.
///   node = CST entity for an expression or `block_expression`.
///   expectedType = Optional expected result `TypeId` (`invalidType` to infer from `node`).
///   depth = Recursion depth counter.
///
/// Returns: Folded `ConstantValue` (`integer` or `floating`), or `ConstantKind.invalid` on error.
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
/// auto result = evaluateComptimeNode(state, ecrs.registry.invalidEntity, creek.types.invalidType);
/// assert(result.kind == creek.emit_types.ConstantKind.invalid);
/// ---
creek.emit_types.ConstantValue evaluateComptimeNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, size_t depth = 0) @trusted {
	creek.emit_types.ConstantValue empty;
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return empty;

	creek.types.TypeId resultType = resolveProbeType(state, node, expectedType, depth + 1);
	if (resultType == creek.types.invalidType) return empty;
	immutable resultKind = creek.types.typeOf(*state.types, resultType).kind;
	immutable isVoidResult = resultKind == creek.types.TypeKind.void_;
	if (!isVoidResult && !creek.types.isIntegerKind(resultKind) && !creek.types.isFloatKind(resultKind)
		&& resultKind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "constexpr evaluation requires a scalar, pointer, or void result type");
		return empty;
	}

	auto scratchBlock = doir.core.builders.createRoot(*state.store);
	if (scratchBlock.block == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating comptime probe block");
		return empty;
	}
	scope(exit) removeEntitySubtree(*state.store, scratchBlock.block, 0);

	ecrs.registry.EntityId targetDecl = ecrs.registry.invalidEntity;
	if (!emitProbeFunctionInto(state, scratchBlock, node, resultType, isVoidResult, depth + 1, targetDecl))
		return empty;

	return runLiveScratchProbe(state, scratchBlock.block, targetDecl, resultType, isVoidResult);
}

/// Enclosing scope kind for `evaluateDoirCompilesBlock`.
enum CompilesProbeScope : ubyte {
	fileScope, /// `compiles` clause evaluated outside any function body.
	functionBody, /// `compiles` clause evaluated inside a function body (declare active local slots).
}

/// Evaluates whether a detached DOIR `probeBlock` compiles cleanly via DOIR's `std.compiles` (`C-Compiles`) directly in the shared ECRS store.
/// When `probeScope` is `CompilesProbeScope.functionBody`, declares active local slots before probing so local references resolve cleanly inside the in-process DOIR check.
///
/// Params:
///   state = Active emitter state containing previously lowered types and functions.
///   probeBlock = Detached DOIR `Block` entity containing the lowered probe statements.
///   probeScope = Whether the probe appeared at file scope or inside a function body.
///
/// Returns: True if DOIR's `std.compiles` folded to `1`, false otherwise.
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
/// assert(!evaluateDoirCompilesBlock(state, ecrs.registry.invalidEntity, CompilesProbeScope.fileScope));
/// ---
bool evaluateDoirCompilesBlock(ref creek.emit_state.EmitState state, ecrs.registry.EntityId probeBlock, CompilesProbeScope probeScope) @trusted {
	if (probeBlock == ecrs.registry.invalidEntity) return false;
	auto scratchBlock = doir.core.builders.createRoot(*state.store);
	if (scratchBlock.block == ecrs.registry.invalidEntity) return false;
	scope(exit) removeEntitySubtree(*state.store, scratchBlock.block, 0);

	ecrs.registry.EntityId targetDecl = ecrs.registry.invalidEntity;
	if (!emitCompilesProbeWrapper(state, scratchBlock, probeBlock, probeScope, targetDecl))
		return false;

	immutable savedFailed = state.failed;
	fp.string.String savedError;
	savedError = state.errorMessage;
	state.errorMessage = fp.string.String.init;
	scope(exit) {
		fp.string.free(state.errorMessage);
		state.errorMessage = savedError;
		state.failed = savedFailed;
	}
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	auto evaluated = runLiveScratchProbe(state, scratchBlock.block, targetDecl, intId, false);
	scope(exit) creek.emit_types.freeConstantValue(evaluated);
	return evaluated.kind == creek.emit_types.ConstantKind.integer && evaluated.signedValue != 0;
}


// --- compiles probe wrapper --------------------------------------------------

private bool emitCompilesProbeWrapper(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder scratchBlock, ecrs.registry.EntityId probeBlock, CompilesProbeScope probeScope, ref ecrs.registry.EntityId targetDecl) @trusted {
	immutable insideFunction = probeScope == CompilesProbeScope.functionBody;
	immutable probeName = doir.core.strings.intern(*state.strings, "_creek_cmp_blk");
	immutable resName = doir.core.strings.intern(*state.strings, "_creek_cmp_res");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable blockDoir = doir.core.strings.intern(*state.strings, "block");
	doir.core.builders.BlockBuilder target = scratchBlock;
	if (insideFunction) {
		immutable fnTypeName = doir.core.strings.intern(*state.strings, "_creek_cmp_fn_t");
		immutable fnName = doir.core.strings.intern(*state.strings, "_creek_cmp_fn");
		immutable typeWord = doir.core.strings.intern(*state.strings, "type");
		immutable fnTypeEnt = doir.core.builders.pushFunctionType(scratchBlock, fnTypeName, typeWord);
		if (fnTypeEnt == ecrs.registry.invalidEntity || !doir.core.builders.setReturnType(*state.store, fnTypeEnt, u1Doir)) return false;
		immutable doir.core.strings.StringId[1] ctArgs = [fnTypeName];
		if (doir.core.builders.pushCall(scratchBlock, doir.core.strings.unnamed, typeWord, doir.core.strings.intern(*state.strings, "std.types.always_comptime"), ctArgs[]) == ecrs.registry.invalidEntity) return false;
		target = doir.core.builders.pushBlock(scratchBlock, fnName, fnTypeName);
		if (target.block == ecrs.registry.invalidEntity) return false;
		if (!emitDummyLocalSlots(state, target)) return false;
	}
	auto wrapperBlk = doir.core.builders.pushBlock(target, probeName, blockDoir);
	if (wrapperBlk.block == ecrs.registry.invalidEntity) return false;
	if (const srcBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, probeBlock)) {
		auto dstBlock = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, wrapperBlk.block);
		foreach (item; fp.dynarray.slice(srcBlock.related)) {
			if (!fp.dynarray.pushBack(dstBlock.related, item)) return false;
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.Parent)(*state.store, item, doir.core.components.ast.Parent([wrapperBlk.block]));
		}
		auto writableSrc = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*state.store, probeBlock);
		if (writableSrc !is null) fp.dynarray.clear(writableSrc.related);
	}
	immutable doir.core.strings.StringId[1] cmpArgs = [probeName];
	immutable cmpDest = insideFunction ? doir.core.strings.intern(*state.strings, "_creek_cmp_ok") : resName;
	immutable cmpCall = doir.core.builders.pushCall(target, cmpDest, u1Doir, doir.core.strings.intern(*state.strings, "std.compiles"), cmpArgs[]);
	if (cmpCall == ecrs.registry.invalidEntity) return false;
	if (insideFunction) {
		immutable doir.core.strings.StringId[1] retArgs = [cmpDest];
		if (doir.core.builders.pushCall(target, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity) return false;
		immutable doir.core.strings.StringId[0] noArgs;
		targetDecl = doir.core.builders.pushCall(scratchBlock, resName, u1Doir, doir.core.strings.intern(*state.strings, "_creek_cmp_fn"), noArgs[]);
		return targetDecl != ecrs.registry.invalidEntity;
	}
	targetDecl = cmpCall;
	return true;
}

private bool emitDummyLocalSlots(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder target) {
	const scopes = fp.dynarray.slice(state.scopes);
	if (scopes.length <= 1) return true;
	foreach (ref scopeFrame; scopes[1 .. $]) {
		foreach (ref sym; fp.dynarray.slice(scopeFrame.symbols)) {
			if (sym.kind != creek.emit_state.SymbolKind.localSlot || fp.string.size(sym.doirName) == 0) continue;
			immutable valDoir = creek.types.ensureDoirType(*state.types, sym.typeId, state.typesBlock, *state.strings);
			immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, sym.typeId), state.typesBlock, *state.strings);
			immutable slotId = doir.core.strings.intern(*state.strings, fp.string.slice(sym.doirName));
			immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
			if (doir.core.builders.pushCall(target, slotId, ptrDoir, doir.core.strings.intern(*state.strings, "std.stack.allocate"), allocArgs[]) == ecrs.registry.invalidEntity)
				return false;
		}
	}
	return true;
}


// --- probe construction and live in-store execution --------------------------

private creek.types.TypeId resolveProbeType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, size_t depth) @trusted {
	if (expectedType != creek.types.invalidType && creek.types.typeOf(*state.types, expectedType).kind != creek.types.TypeKind.void_)
		return expectedType;
	immutable inferred = parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.blockExpression
		? creek.emit_types.inferConstexprBlockReturnType(state, node, depth)
		: creek.emit_types.inferExpressionType(state, node, depth);
	if (inferred != creek.types.invalidType) return creek.emit_types.decayType(*state.types, inferred);
	if (expectedType != creek.types.invalidType) return expectedType;
	return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

private bool emitProbeFunctionInto(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder scratchBlock, ecrs.registry.EntityId node, creek.types.TypeId resultType, bool isVoidResult, size_t depth, ref ecrs.registry.EntityId targetDecl) @trusted {
	immutable retDoir = isVoidResult
		? doir.core.strings.intern(*state.strings, "void")
		: creek.types.ensureDoirType(*state.types, resultType, state.typesBlock, *state.strings);
	if (retDoir == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "failed resolving comptime probe return type");

	immutable typeWord = doir.core.strings.intern(*state.strings, "type");
	immutable fnTypeName = doir.core.strings.intern(*state.strings, "_creek_ct_probe_t");
	immutable fnName = doir.core.strings.intern(*state.strings, "_creek_ct_probe_fn");
	immutable resName = doir.core.strings.intern(*state.strings, "_creek_ct_probe_res");

	immutable fnTypeEnt = doir.core.builders.pushFunctionType(scratchBlock, fnTypeName, typeWord);
	if (fnTypeEnt == ecrs.registry.invalidEntity || !doir.core.builders.setReturnType(*state.store, fnTypeEnt, retDoir))
		return creek.emit_state.failEmit(state, "out of memory building comptime probe type");
	immutable doir.core.strings.StringId[1] modArgs = [fnTypeName];
	if (doir.core.builders.pushCall(scratchBlock, doir.core.strings.unnamed, typeWord, doir.core.strings.intern(*state.strings, "std.types.always_comptime"), modArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory marking comptime probe always_comptime");

	auto fnBlock = doir.core.builders.pushBlock(scratchBlock, fnName, fnTypeName);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory creating comptime probe body");

	if (!lowerProbeBody(state, fnBlock, node, resultType, isVoidResult, depth))
		return false;

	immutable doir.core.strings.StringId[0] noArgs;
	targetDecl = doir.core.builders.pushCall(scratchBlock, resName, retDoir, fnName, noArgs[]);
	if (targetDecl == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting comptime probe call");
	return true;
}

private bool lowerProbeBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder fnBlock, ecrs.registry.EntityId node, creek.types.TypeId resultType, bool isVoidResult, size_t depth) @trusted {
	immutable savedBlock = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedRet = state.currentReturnType;
	immutable savedTerm = state.blockTerminated;
	immutable savedInCt = state.inComptimeExpr;
	immutable savedFloor = state.comptimeScopeFloor;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.inFunction = savedInFn;
		state.currentReturnType = savedRet;
		state.blockTerminated = savedTerm;
		state.inComptimeExpr = savedInCt;
		state.comptimeScopeFloor = savedFloor;
	}

	state.activeBlock = fnBlock;
	state.inFunction = true;
	state.currentReturnType = resultType;
	state.blockTerminated = false;
	state.inComptimeExpr = true;
	state.comptimeScopeFloor = fp.dynarray.size(state.scopes);

	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == state.grammar.rules.blockExpression) {
		if (!creek.emit_stmt.emitBlockBody(state, node, creek.emit_stmt.BlockBodyKind.functionBody, depth))
			return false;
		if (state.blockTerminated) return true;
		if (!isVoidResult)
			return creek.emit_state.failEmit(state, "non-void `constexpr` block must terminate with explicit `return`");
		immutable deduced = doir.core.strings.intern(*state.strings, "_");
		immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
		return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, doir.core.strings.intern(*state.strings, "std.return"), nothingArgs[]) != ecrs.registry.invalidEntity;
	}
	immutable emitted = creek.emit_expr.emitRvalue(state, node, depth);
	if (!emitted.valid) return false;

	if (state.blockTerminated) return true;
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	if (isVoidResult || emitted.isVoid) {
		immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
		return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, retCallee, nothingArgs[]) != ecrs.registry.invalidEntity;
	}
	immutable converted = creek.emit_state.emitConvert(state, emitted.doirName, emitted.typeId, resultType);
	if (converted == doir.core.strings.refused) return false;
	immutable doir.core.strings.StringId[1] retArgs = [converted];
	return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, retCallee, retArgs[]) != ecrs.registry.invalidEntity;
}

private void destroyComptimeSession(void* rawSession) @trusted {
	auto session = cast(ComptimeSession*) rawSession;
	if (session is null) return;
	void* backing;
	backing = session.rawBacking;
	doir.build.free(session.build);
	if (session.ownsEngine) doir.query.free(session.ownedEngine);
	cast(void) fp.pointer.allocator(backing, 0);
}

/// Returns the cached `openSharedBase` DOIR `Build` when `state.comptimeSession` shares the driver's `QueryEngine`, or `null` if no session was opened.
package doir.build.Build* sharedBaseBuild(ref creek.emit_state.EmitState state) @trusted {
	auto session = cast(ComptimeSession*) state.comptimeSession;
	if (session is null || session.ownsEngine) return null;
	return &session.build;
}

/// Coarse DOIR type classification extracted live from the loaded ECRS prelude (`std.*`/`compiler.*`/`machine.*`).
package enum DoirValueClass : ubyte {
	unknown,
	void_,
	u1_,
	unsignedInt,
	signedInt,
	float_,
	entity,
	level,
	nullTerminatedString,
	bytePointer,
	type_,
	deduced,
}

/// Live ECRS signature metadata for a resolved DOIR prelude symbol.
package struct DoirSymbolInfo {
	bool found = false;
	bool isFunction = false;
	bool isAlwaysComptime = false;
	DoirValueClass valueClass = DoirValueClass.unknown;
	DoirValueClass returnClass = DoirValueClass.unknown;
	size_t returnDeducedParamIndex = fp.pointer.notFound;
	bool returnFromTypeArg = false;
	size_t paramCount = 0;
	DoirValueClass[16] paramClasses = DoirValueClass.unknown;
	bool[16] paramIsDeduced = false;
	bool[16] paramIsCompilerU64 = false;
}

/// Resolves a dotted DOIR prelude path (`std.*`, `compiler.*`, `machine.*`) directly in the live ECRS store and returns its signature metadata.
package DoirSymbolInfo inspectDoirSymbol(ref creek.emit_state.EmitState state, const(char)[] path) @trusted {
	DoirSymbolInfo info;
	if (!fp.string.startsWith(path, "std.") && !fp.string.startsWith(path, "compiler.") && !fp.string.startsWith(path, "machine."))
		return info;
	auto session = ensureComptimeSession(state);
	if (session is null) return info;
	auto eval = &session.build.semantics.evaluation;
	immutable target = resolveDottedInPrelude(*eval, path);
	if (target == ecrs.registry.invalidEntity) return info;
	info.found = true;
	const typeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*eval.store, target);
	if (typeComp is null) return info;
	immutable typeEnt = doir.core.types.through(*eval.store, typeComp.type);
	if (doir.core.types.shapeOf(*eval.store, typeEnt) != doir.core.types.Shape.function_) {
		info.valueClass = classifyDoirType(*eval, typeEnt);
		return info;
	}
	info.isFunction = true;
	info.isAlwaysComptime = (doir.core.types.flagsAt(*eval, typeEnt, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
	populateDoirFunctionInfo(*eval, typeEnt, info);
	return info;
}

private ecrs.registry.EntityId findNamedChildInBlock(ref const ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId block, const(char)[] segment) {
	if (block == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	const blockComp = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (blockComp is null) return ecrs.registry.invalidEntity;
	immutable segId = doir.core.strings.find(strings, segment);
	if (segId == doir.core.strings.unnamed) return ecrs.registry.invalidEntity;
	foreach (child; fp.dynarray.slice(blockComp.related)) {
		const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, child);
		if (nameComp !is null && nameComp.value == segId)
			return doir.core.types.through(store, child);
	}
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId resolveDottedInPrelude(ref doir.core.evaluation.Evaluation eval, const(char)[] path) {
	if (eval.store is null || eval.strings is null || path.length == 0) return ecrs.registry.invalidEntity;
	size_t cursor = 0;
	ecrs.registry.EntityId current = ecrs.registry.invalidEntity;
	foreach (segIndex; 0 .. 16) {
		size_t dotPos = cursor;
		while (dotPos < path.length && path[dotPos] != '.') ++dotPos;
		const segment = path[cursor .. dotPos];
		if (segment.length == 0) return ecrs.registry.invalidEntity;
		if (segIndex == 0) {
			const levels = fp.dynarray.slice(eval.levels);
			foreach (levelIndex; 1 .. levels.length) {
				current = findNamedChildInBlock(*eval.store, *eval.strings, levels[levelIndex], segment);
				if (current != ecrs.registry.invalidEntity) break;
			}
		} else {
			current = findNamedChildInBlock(*eval.store, *eval.strings, current, segment);
		}
		if (current == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
		if (dotPos >= path.length) return current;
		cursor = dotPos + 1;
	}
	return ecrs.registry.invalidEntity;
}

private DoirValueClass classifyDoirType(ref doir.core.evaluation.Evaluation eval, ecrs.registry.EntityId rawType, bool* isCompilerU64 = null) {
	if (isCompilerU64 !is null) *isCompilerU64 = false;
	if (rawType == ecrs.registry.invalidEntity) return DoirValueClass.unknown;
	immutable resolved = doir.core.types.through(*eval.store, rawType);
	if (resolved == doir.core.resolution.builtinNamed(eval, "void")) return DoirValueClass.void_;
	if (resolved == doir.core.resolution.builtinNamed(eval, "type")) return DoirValueClass.type_;
	if (resolved == doir.core.resolution.builtinNamed(eval, "deduced_type")) return DoirValueClass.deduced;
	if (resolved == resolveDottedInPrelude(eval, "compiler.entity")) return DoirValueClass.entity;
	if (resolved == resolveDottedInPrelude(eval, "compiler.level")) return DoirValueClass.level;
	if (resolved == resolveDottedInPrelude(eval, "std.null_terminated_string")) return DoirValueClass.nullTerminatedString;
	if (resolved == resolveDottedInPrelude(eval, "compiler.byte_pointer")) return DoirValueClass.bytePointer;
	if (resolved == resolveDottedInPrelude(eval, "compiler.u64")) {
		if (isCompilerU64 !is null) *isCompilerU64 = true;
		return DoirValueClass.unsignedInt;
	}
	if (doir.core.types.shapeOf(*eval.store, resolved) != doir.core.types.Shape.base)
		return DoirValueClass.unknown;
	const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*eval.store, resolved);
	if (def is null) return DoirValueClass.unknown;
	if (def.size == 1 && def.unique == doir.core.components.ast.ReservedUnique.structural) return DoirValueClass.u1_;
	if (def.unique == doir.core.components.ast.ReservedUnique.float_
		|| def.unique == doir.core.components.ast.ReservedUnique.bfloat
		|| def.unique == doir.core.components.ast.ReservedUnique.extendedFloat)
		return DoirValueClass.float_;
	if (def.unique == doir.core.components.ast.ReservedUnique.signed) return DoirValueClass.signedInt;
	if (def.unique == doir.core.components.ast.ReservedUnique.structural) return DoirValueClass.unsignedInt;
	return DoirValueClass.unknown;
}

private void populateDoirFunctionInfo(ref doir.core.evaluation.Evaluation eval, ecrs.registry.EntityId fnType, ref DoirSymbolInfo info) {
	auto store = eval.store;
	immutable deducedBuiltin = doir.core.resolution.builtinNamed(eval, "deduced_type");
	ecrs.registry.EntityId[16] explicitParams = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId[16] explicitRawTypes = ecrs.registry.invalidEntity;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType)) {
		foreach (parameter; fp.dynarray.slice(inputs.related)) {
			const paramTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
			immutable rawPType = paramTypeComp is null ? ecrs.registry.invalidEntity : doir.core.types.through(*store, paramTypeComp.type);
			if (rawPType == deducedBuiltin) continue;
			if (info.paramCount < info.paramClasses.length) {
				explicitParams[info.paramCount] = parameter;
				explicitRawTypes[info.paramCount] = rawPType;
				const metaType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, rawPType);
				immutable isDeduced = metaType !is null && doir.core.types.through(*store, metaType.type) == deducedBuiltin;
				info.paramIsDeduced[info.paramCount] = isDeduced;
				info.paramClasses[info.paramCount] = isDeduced
					? DoirValueClass.deduced
					: classifyDoirType(eval, rawPType, &info.paramIsCompilerU64[info.paramCount]);
			}
			++info.paramCount;
		}
	}
	const retComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	if (retComp is null) {
		info.returnClass = DoirValueClass.void_;
		return;
	}
	immutable rawRet = doir.core.types.through(*store, retComp.type);
	immutable cap = info.paramCount < explicitParams.length ? info.paramCount : explicitParams.length;
	foreach (i; 0 .. cap) {
		if (rawRet == explicitParams[i]) {
			info.returnClass = DoirValueClass.deduced;
			info.returnDeducedParamIndex = i;
			info.returnFromTypeArg = true;
			return;
		}
	}
	const retMeta = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, rawRet);
	if (retMeta !is null && doir.core.types.through(*store, retMeta.type) == deducedBuiltin) {
		info.returnClass = DoirValueClass.deduced;
		foreach (i; 0 .. cap)
			if (explicitRawTypes[i] == rawRet) {
				info.returnDeducedParamIndex = i;
				info.returnFromTypeArg = false;
				return;
			}
		return;
	}
	info.returnClass = classifyDoirType(eval, rawRet);
}

private ComptimeSession* ensureComptimeSession(ref creek.emit_state.EmitState state) @trusted {
	if (state.comptimeSession !is null)
		return cast(ComptimeSession*) state.comptimeSession;

	fp.string.String discoveredPrelude;
	scope(exit) fp.string.free(discoveredPrelude);
	const(char)[] preludeDir = fp.string.slice(state.preludeDir);
	if (preludeDir.length == 0) {
		discoveredPrelude = creek.driver.discoverDoirPrelude(null, null);
		preludeDir = fp.string.slice(discoveredPrelude);
	}
	fp.string.String normalizedPrelude;
	scope(exit) fp.string.free(normalizedPrelude);
	if (preludeDir.length > 0) {
		if (!fp.string.concatenate(normalizedPrelude, preludeDir)) return null;
		if (preludeDir[$ - 1] != '/' && preludeDir[$ - 1] != '\\')
			if (!fp.string.concatenate(normalizedPrelude, "/")) return null;
	}

	immutable alignment = ComptimeSession.alignof;
	void* backing;
	backing = fp.pointer.allocator(null, ComptimeSession.sizeof + alignment);
	if (backing is null) {
		cast(void) creek.emit_state.failEmit(state, "out of memory allocating DOIR comptime session");
		return null;
	}
	immutable alignedAddr = (cast(size_t) backing + (alignment - 1)) & ~(alignment - 1);
	auto session = cast(ComptimeSession*) alignedAddr;
	*session = ComptimeSession.init;
	session.rawBacking = backing;
	if (state.queryEngine !is null) {
		session.engine = cast(doir.query.QueryEngine*) state.queryEngine;
		session.ownsEngine = false;
	} else {
		doir.query.initialize(session.ownedEngine, *state.store);
		session.ownedEngine.strings = state.strings;
		session.ownedEngine.trackDependencies = false;
		session.engine = &session.ownedEngine;
		session.ownsEngine = true;
	}
	session.build.comptime.host = state.comptimeHost;
	session.build.emitAsLibrary = true;
	const targetSlice = fp.string.size(state.targetName) > 0
		? fp.string.slice(state.targetName)
		: (state.debugInfo ? "targets.x86_linux_dwarf" : "targets.x86_linux");
	const targetCopy = fp.string.clone(targetSlice);
	if (targetCopy.isNull) {
		destroyComptimeSession(session);
		cast(void) creek.emit_state.failEmit(state, "out of memory configuring DOIR comptime target");
		return null;
	}
	session.build.explicitTargetName = cast(fp.string.String) targetCopy.get;
	const prelude = doir.build.Prelude(fp.string.slice(normalizedPrelude), fp.string.slice(state.moduleRoot), null, null);
	if (!doir.build.openSharedBase(session.build, *session.engine, *state.strings, prelude)) {
		destroyComptimeSession(session);
		cast(void) creek.emit_state.failEmit(state, "out of memory opening DOIR shared base for comptime evaluation");
		return null;
	}
	state.comptimeSession = session;
	state.freeComptimeSession = &destroyComptimeSession;
	return session;
}

private creek.emit_types.ConstantValue runLiveScratchProbe(ref creek.emit_state.EmitState state, ecrs.registry.EntityId scratchBlock, ecrs.registry.EntityId targetDecl, creek.types.TypeId resultType, bool isVoidResult) @trusted {
	creek.emit_types.ConstantValue empty;
	auto session = ensureComptimeSession(state);
	if (session is null) return empty;
	session.build.comptime.host = state.comptimeHost;
	session.build.comptime.timeout = state.comptimeTimeout;
	session.build.comptime.programBytes = state.programBytes;

	auto scratchRoot = doir.core.builders.createRoot(*state.store);
	if (scratchRoot.block == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating scratch evaluation root");
		return empty;
	}
	fp.dynarray.DynamicArray!BorrowedParent borrowed;
	scope(exit) {
		restoreBorrowedParents(*state.store, fp.dynarray.slice(borrowed));
		fp.dynarray.free(borrowed);
		cast(void) ecrs.context.removeEntity(*state.store, scratchRoot.block);
	}
	if (!emitScratchPanicStubIfNeeded(state, scratchBlock))
		return empty;
	if (!assembleScratchRoot(state, scratchRoot.block, scratchBlock, borrowed))
		return empty;
	if (!creek.emit_state.assignTreePositions(*state.store, session.engine.positions, scratchRoot.block, 0)) {
		cast(void) creek.emit_state.failEmit(state, "out of memory assigning scratch lexical positions");
		return empty;
	}

	auto evaluated = doir.build.evaluateScratch(session.build, scratchRoot.block, isVoidResult ? ecrs.registry.invalidEntity : targetDecl);
	scope(exit) doir.build.free(evaluated);
	return convertScratchResult(state, evaluated, resultType, isVoidResult);
}

private bool emitScratchPanicStubIfNeeded(ref creek.emit_state.EmitState state, ecrs.registry.EntityId scratchBlock) @trusted {
	if (!state.usedRuntimePanic) return true;
	immutable dispatchSym = doir.core.strings.intern(*state.strings, "_creek_panic_dispatch");
	immutable charType = creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
	immutable sliceType = creek.types.makeSlice(*state.types, charType, creek.types.ArrayElementMutability.constant_);
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable creek.types.TypeId[1] paramTypes = [sliceType];
	immutable fnType = creek.types.makeFunction(*state.types, voidType, paramTypes[], creek.types.VariadicKind.fixed, creek.types.FunctionStage.neverComptime);
	immutable fnDoir = creek.types.ensureDoirType(*state.types, fnType, state.typesBlock, *state.strings);
	if (fnDoir == doir.core.strings.refused) return false;
	auto builder = doir.core.builders.BlockBuilder(state.store, scratchBlock);
	return doir.core.builders.pushValueless(builder, dispatchSym, fnDoir) != ecrs.registry.invalidEntity;
}

private bool assembleScratchRoot(ref creek.emit_state.EmitState state, ecrs.registry.EntityId scratchRoot, ecrs.registry.EntityId scratchBlock, ref fp.dynarray.DynamicArray!BorrowedParent borrowed) @trusted {
	const rootComp = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, state.rootBlock.block);
	const rootItems = rootComp is null ? null : fp.dynarray.slice(rootComp.related);
	immutable prefixCount = rootItems.length > 0 ? 1 : 0;
	if (prefixCount > 0 && !attachBorrowedItem(*state.store, scratchRoot, rootItems[0], state.rootBlock.block, borrowed))
		return creek.emit_state.failEmit(state, "out of memory staging library root for comptime evaluation");
	if (state.typesBlock.block != ecrs.registry.invalidEntity && state.typesBlock.block != state.rootBlock.block) {
		if (const typesComp = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, state.typesBlock.block)) {
			foreach (item; fp.dynarray.slice(typesComp.related))
				if (!attachBorrowedItem(*state.store, scratchRoot, item, state.typesBlock.block, borrowed))
					return creek.emit_state.failEmit(state, "out of memory staging types for comptime evaluation");
		}
	}
	foreach (index; prefixCount .. rootItems.length) {
		immutable item = rootItems[index];
		if (item == state.activeFunctionEntity || isGlobalInitProbeSkip(state, item)) continue;
		if (!attachBorrowedItem(*state.store, scratchRoot, item, state.rootBlock.block, borrowed))
			return creek.emit_state.failEmit(state, "out of memory staging declarations for comptime evaluation");
	}
	if (const scratchComp = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, scratchBlock)) {
		foreach (item; fp.dynarray.slice(scratchComp.related))
			if (!attachBorrowedItem(*state.store, scratchRoot, item, scratchBlock, borrowed))
				return creek.emit_state.failEmit(state, "out of memory staging scratch block for comptime evaluation");
	}
	return true;
}

private bool attachBorrowedItem(ref ecrs.context.Context store, ecrs.registry.EntityId scratchRoot, ecrs.registry.EntityId item, ecrs.registry.EntityId fallbackParent, ref fp.dynarray.DynamicArray!BorrowedParent borrowed) @trusted {
	ecrs.registry.EntityId origParent = fallbackParent;
	if (const existing = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, item))
		origParent = existing.parent;
	if (!fp.dynarray.pushBack(borrowed, BorrowedParent(item, origParent)))
		return false;
	auto targetBlock = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, scratchRoot);
	if (!fp.dynarray.pushBack(targetBlock.related, item)) return false;
	return ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, item, doir.core.components.ast.Parent([scratchRoot]));
}

private void restoreBorrowedParents(ref ecrs.context.Context store, const(BorrowedParent)[] borrowed) @trusted {
	foreach_reverse (ref entry; borrowed) {
		if (entry.entity == ecrs.registry.invalidEntity) continue;
		if (entry.originalParent != ecrs.registry.invalidEntity)
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, entry.entity, doir.core.components.ast.Parent([entry.originalParent]));
		else if (ecrs.context.hasComponent!(doir.core.components.ast.Parent)(store, entry.entity))
			cast(void) ecrs.context.removeComponent!(doir.core.components.ast.Parent)(store, entry.entity);
	}
}

// bounded: `doir.core.limits.maxNesting`, ephemeral scratch AST block depth
private void removeEntitySubtree(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t depth) @trusted {
	if (entity == ecrs.registry.invalidEntity || depth > doir.core.limits.maxNesting)
		return;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) children;
	scope(exit) fp.dynarray.free(children);
	if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, entity)) {
		foreach (child; fp.dynarray.slice(block.related))
			cast(void) fp.dynarray.pushBack(children, child);
	}
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(store, entity)) {
		foreach (parameter; fp.dynarray.slice(inputs.related))
			cast(void) fp.dynarray.pushBack(children, parameter);
	}
	foreach (child; fp.dynarray.slice(children))
		removeEntitySubtree(store, child, depth + 1);
	cast(void) ecrs.context.removeEntity(store, entity);
}

private bool isGlobalInitProbeSkip(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId item) @trusted {
	if (const callee = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*state.store, item)) {
		if (fp.string.startsWith(doir.core.strings.text(*state.strings, callee.name), "_c_ginit_"))
			return true;
	}
	if (const declName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*state.store, item)) {
		const text = doir.core.strings.text(*state.strings, declName.value);
		if (fp.string.startsWith(text, "_c_lfp_") || fp.string.startsWith(text, "_c_fp_addr_"))
			return true;
	}
	return false;
}

private creek.emit_types.ConstantValue convertScratchResult(ref creek.emit_state.EmitState state, ref const doir.build.ScratchResult evaluated, creek.types.TypeId resultType, bool isVoidResult) @trusted {
	creek.emit_types.ConstantValue result;
	if (evaluated.status != doir.build.ScratchStatus.evaluated) {
		reportScratchError(state, evaluated);
		return result;
	}
	if (isVoidResult) {
		result.kind = creek.emit_types.ConstantKind.integer;
		result.typeId = resultType;
		result.signedValue = 0;
		return result;
	}
	immutable comptimeVal = evaluated.value;
	immutable kind = creek.types.typeOf(*state.types, resultType).kind;
	result.typeId = resultType;
	if (comptimeVal.kind == doir.core.components.semantics.ComptimeKind.float_) {
		result.kind = creek.emit_types.ConstantKind.floating;
		if (kind == creek.types.TypeKind.float_) {
			immutable raw32 = cast(uint) comptimeVal.bits;
			result.floatValue = *cast(const(float)*) &raw32;
		} else {
			immutable rawBits = comptimeVal.bits;
			result.floatValue = *cast(const(double)*) &rawBits;
		}
		return result;
	}
	if (comptimeVal.kind == doir.core.components.semantics.ComptimeKind.integer) {
		result.kind = creek.emit_types.ConstantKind.integer;
		result.isUnsigned = !creek.types.isSignedKind(kind);
		result.signedValue = result.isUnsigned
			? cast(long) comptimeVal.bits
			: signExtendScalar(comptimeVal.bits, creek.types.scalarBits(kind));
		return result;
	}
	cast(void) creek.emit_state.failEmit(state, "unsupported comptime result kind");
	return result;
}

private void reportScratchError(ref creek.emit_state.EmitState state, ref const doir.build.ScratchResult evaluated) @trusted {
	if (fp.string.size(evaluated.errorMessage) > 0) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		if (fp.string.append(message, "constexpr evaluation failed: ", fp.string.slice(evaluated.errorMessage))) {
			cast(void) creek.emit_state.failEmit(state, fp.string.slice(message));
			return;
		}
	}
	if (evaluated.status == doir.build.ScratchStatus.pending) {
		cast(void) creek.emit_state.failEmit(state, "constexpr evaluation remained pending in DOIR");
		return;
	}
	if (evaluated.status == doir.build.ScratchStatus.notConstant) {
		cast(void) creek.emit_state.failEmit(state, "comptime expression did not fold to a compile-time constant");
		return;
	}
	cast(void) creek.emit_state.failEmit(state, "constexpr evaluation failed in DOIR");
}

private long signExtendScalar(ulong rawBits, size_t widthBits) @safe {
	if (widthBits == 0 || widthBits >= 64) return cast(long) rawBits;
	immutable shift = 64 - widthBits;
	return (cast(long) (rawBits << shift)) >> shift;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Evaluates a Creek recursive function directly in-store through DOIR's cached openSharedBase session.
	static import creek.syntax.grammar;
	static import doir.core.positions;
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
	auto typesBlock = doir.core.builders.createRoot(store);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "state initializes");
	state.typesBlock = typesBlock;
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	assert(creek.emit_state.mountCreekLibrary(state, positions), "creek.doir mounts");

	auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int sq(int n) { return n * n; }\n");
	assert(parsed.ok, "sq parses");
	state.cstRoot = parsed.root;
	assert(creek.emit_stmt.emitTranslationUnit(state, parsed.root), "sq emits");

	auto exprParsed = creek.syntax.grammar.parseInto(grammar, store, "sq(7)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
	assert(exprParsed.ok, "sq(7) parses");
	state.cstRoot = exprParsed.root;
	auto evaluated = evaluateComptimeNode(state, exprParsed.root, creek.types.builtinType(types, creek.types.TypeKind.int_));
	scope(exit) creek.emit_types.freeConstantValue(evaluated);
	assert(evaluated.kind == creek.emit_types.ConstantKind.integer, "sq(7) evaluates to integer");
	assert(evaluated.signedValue == 49, "sq(7) == 49");

	// Second call reuses the exact same cached ComptimeSession without reloading prelude.
	const firstSession = state.comptimeSession;
	assert(firstSession !is null, "ComptimeSession cached on EmitState");
	auto exprParsed2 = creek.syntax.grammar.parseInto(grammar, store, "sq(9)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
	assert(exprParsed2.ok, "sq(9) parses");
	state.cstRoot = exprParsed2.root;
	auto evaluated2 = evaluateComptimeNode(state, exprParsed2.root, creek.types.builtinType(types, creek.types.TypeKind.int_));
	scope(exit) creek.emit_types.freeConstantValue(evaluated2);
	assert(state.comptimeSession is firstSession, "ComptimeSession reused across comptime evaluations");
	assert(evaluated2.kind == creek.emit_types.ConstantKind.integer, "sq(9) evaluates to integer");
	assert(evaluated2.signedValue == 81, "sq(9) == 81");
}
