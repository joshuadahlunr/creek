/// Mid-frontend DOIR comptime evaluator (`CK-MidComptime`, `H-Det`).
/// Evaluates Creek `comptime` expressions, `comptime { ... }` blocks, `comptime if`/`for`/`while` conditions, and compile-time function calls through DOIR's in-process `doir.build` engine on either `jit` or `mizu`.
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
static import doir.core.folding;
static import doir.core.strings;
static import doir.printer;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.string;
static import parse.cst;

@nogc nothrow:


// --- public entry points -----------------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, lowering a Creek expression or `comptime { ... }` block into a DOIR comptime probe
/// Evaluates `node` (an expression or `block_expression`) at compile time using DOIR's in-process evaluator (`CK-MidComptime`).
/// Respects `state.comptimeHost` (`auto_`, `jit`, or `mizu`) for `H-Det` parity.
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
		cast(void) creek.emit_state.failEmit(state, "comptime evaluation requires a scalar, pointer, or void result type");
		return empty;
	}

	auto scratchBlock = doir.core.builders.createRoot(*state.store);
	if (scratchBlock.block == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating comptime probe block");
		return empty;
	}
	if (!emitProbeFunctionInto(state, scratchBlock, node, resultType, isVoidResult, depth + 1))
		return empty;

	fp.string.String probeProgram;
	scope(exit) fp.string.free(probeProgram);
	if (!assembleProbeProgram(state, scratchBlock.block, probeProgram))
		return empty;

	return runDoirProbe(state, fp.string.slice(probeProgram), resultType, isVoidResult);
}


// --- probe construction and DOIR execution -----------------------------------

private creek.types.TypeId resolveProbeType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, size_t depth) @trusted {
	if (expectedType != creek.types.invalidType && creek.types.typeOf(*state.types, expectedType).kind != creek.types.TypeKind.void_)
		return expectedType;
	immutable inferred = creek.emit_types.inferExpressionType(state, node, depth);
	if (inferred != creek.types.invalidType) return creek.emit_types.decayType(*state.types, inferred);
	if (expectedType != creek.types.invalidType) return expectedType;
	return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

private bool emitProbeFunctionInto(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder scratchBlock, ecrs.registry.EntityId node, creek.types.TypeId resultType, bool isVoidResult, size_t depth) @trusted {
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

	immutable ok = lowerProbeBody(state, fnBlock, node, resultType, isVoidResult, depth);
	if (!ok) return false;

	immutable doir.core.strings.StringId[0] noArgs;
	if (doir.core.builders.pushCall(scratchBlock, resName, retDoir, fnName, noArgs[]) == ecrs.registry.invalidEntity)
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
	immutable emitted = rule == state.grammar.rules.blockExpression
		? creek.emit_stmt.emitBlockExprValue(state, node, null, isVoidResult ? creek.types.invalidType : resultType, depth)
		: creek.emit_expr.emitRvalue(state, node, depth);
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

private bool assembleProbeProgram(ref creek.emit_state.EmitState state, ecrs.registry.EntityId scratchBlock, ref fp.string.String output) @trusted {
	auto rootComp = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, state.rootBlock.block);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) savedItems;
	scope(exit) fp.dynarray.free(savedItems);
	foreach (item; fp.dynarray.slice(rootComp.related))
		if (!fp.dynarray.pushBack(savedItems, item)) return creek.emit_state.failEmit(state, "out of memory snapshotting root block");
	scope(exit) {
		auto restore = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, state.rootBlock.block);
		fp.dynarray.clear(restore.related);
		foreach (item; fp.dynarray.slice(savedItems))
			cast(void) fp.dynarray.pushBack(restore.related, item);
	}

	immutable prefixCount = fp.dynarray.size(savedItems) > 0 ? 1 : 0;
	if (prefixCount > 0) {
		fp.dynarray.clear(rootComp.related);
		cast(void) fp.dynarray.pushBack(rootComp.related, savedItems[0]);
		if (!appendPrintedBlock(state, state.rootBlock.block, output)) return false;
	}
	if (state.typesBlock.block != state.rootBlock.block) {
		if (!appendPrintedBlock(state, state.typesBlock.block, output)) return false;
	}
	rootComp = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, state.rootBlock.block);
	fp.dynarray.clear(rootComp.related);
	foreach (index; prefixCount .. fp.dynarray.size(savedItems)) {
		if (savedItems[index] == state.activeFunctionEntity) continue;
		cast(void) fp.dynarray.pushBack(rootComp.related, savedItems[index]);
	}
	if (fp.dynarray.size(rootComp.related) > 0) {
		if (!appendPrintedBlock(state, state.rootBlock.block, output)) return false;
	}
	return appendPrintedBlock(state, scratchBlock, output);
}

private bool appendPrintedBlock(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockEntity, ref fp.string.String output) @trusted {
	const printed = doir.printer.print(*state.store, *state.strings, blockEntity);
	if (printed.isNull)
		return creek.emit_state.failEmit(state, "out of memory printing DOIR block for comptime probe");
	auto owned = cast(fp.string.String) printed.get;
	scope(exit) fp.string.free(owned);
	if (!fp.string.concatenate(output, fp.string.slice(owned)) || !fp.string.concatenate(output, "\n"))
		return creek.emit_state.failEmit(state, "out of memory buffering comptime probe source");
	return true;
}

private creek.emit_types.ConstantValue runDoirProbe(ref creek.emit_state.EmitState state, const(char)[] probeSource, creek.types.TypeId resultType, bool isVoidResult) @trusted {
	creek.emit_types.ConstantValue result;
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
		if (!fp.string.concatenate(normalizedPrelude, preludeDir)) return result;
		if (preludeDir[$ - 1] != '/' && preludeDir[$ - 1] != '\\')
			if (!fp.string.concatenate(normalizedPrelude, "/")) return result;
	}

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	build.comptime.host = state.comptimeHost;
	build.emitAsLibrary = true;
	const targetCopy = fp.string.clone("targets.x86_linux");
	if (targetCopy.isNull) return result;
	build.explicitTargetName = cast(fp.string.String) targetCopy.get;
	const prelude = doir.build.Prelude(fp.string.slice(normalizedPrelude), fp.string.slice(state.moduleRoot), null, null);
	if (!doir.build.open(build, prelude, "<creek-comptime>.doir", probeSource, doir.build.Role.program)) {
		cast(void) creek.emit_state.failEmit(state, "out of memory opening DOIR comptime build");
		return result;
	}
	build.semantics.evaluation.requireEntryTerminator = false;
	immutable outcome = doir.build.evaluate(build);
	if (outcome != doir.build.Outcome.built) {
		reportDoirProbeError(state, build, outcome);
		return result;
	}
	if (isVoidResult) {
		result.kind = creek.emit_types.ConstantKind.integer;
		result.typeId = resultType;
		result.signedValue = 0;
		return result;
	}
	return extractProbeResult(state, build, resultType);
}

private void reportDoirProbeError(ref creek.emit_state.EmitState state, ref const doir.build.Build build, doir.build.Outcome outcome) @trusted {
	const reports = fp.dynarray.slice(build.semantics.evaluation.diagnostics);
	if (reports.length > 0) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		if (fp.string.append(message, "comptime evaluation failed: ", fp.string.slice(reports[0].message))) {
			cast(void) creek.emit_state.failEmit(state, fp.string.slice(message));
			return;
		}
	}
	if (outcome == doir.build.Outcome.pending) {
		cast(void) creek.emit_state.failEmit(state, "comptime evaluation remained pending in DOIR");
		return;
	}
	cast(void) creek.emit_state.failEmit(state, "comptime evaluation failed in DOIR");
}

private creek.emit_types.ConstantValue extractProbeResult(ref creek.emit_state.EmitState state, ref doir.build.Build build, creek.types.TypeId resultType) @trusted {
	creek.emit_types.ConstantValue result;
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(build.store, build.subject);
	if (rootBlock is null || fp.dynarray.size(rootBlock.related) == 0) {
		cast(void) creek.emit_state.failEmit(state, "comptime probe produced no result declaration");
		return result;
	}
	immutable probeEntity = fp.dynarray.slice(rootBlock.related)[$ - 1];
	const folded = doir.core.folding.valueOf(build.semantics.evaluation, probeEntity);
	if (folded.isNull) {
		cast(void) creek.emit_state.failEmit(state, "comptime expression did not fold to a compile-time constant");
		return result;
	}
	immutable comptimeVal = folded.get;
	immutable kind = creek.types.typeOf(*state.types, resultType).kind;
	result.typeId = resultType;
	if (comptimeVal.kind == doir.core.components.semantics.ComptimeKind.float_) {
		result.kind = creek.emit_types.ConstantKind.floating;
		immutable rawBits = comptimeVal.bits;
		result.floatValue = *cast(const(double)*) &rawBits;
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

private long signExtendScalar(ulong rawBits, size_t widthBits) @safe {
	if (widthBits == 0 || widthBits >= 64) return cast(long) rawBits;
	immutable shift = 64 - widthBits;
	return (cast(long) (rawBits << shift)) >> shift;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Evaluates a Creek recursive function at compile time through DOIR's in-process evaluator.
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

	auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int sq(int n) { n * n }\n");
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
}
