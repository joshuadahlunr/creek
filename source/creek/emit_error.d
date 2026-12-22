/// Creek C-idiomatic error propagation and optional chaining (`?.`, `?->`, and `||` / `or` with jumps, diverging blocks, and fallback values).
module creek.emit_error;

static import creek.driver;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_init;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_operator;
static import creek.emit_slice;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
static import creek.types;
static import doir.core.builders;
static import doir.core.strings;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- optional chaining (`?.` and `?->`) --------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, type inference for `?.` and `?->` member/call steps
/// Infers the result `TypeId` of an optional-chaining postfix step (`?.member` or `?->member`, plus optional trailing call `(...)`).
///
/// Params:
///   state = Emitter state.
///   current = Receiver `TypeId` before the `?.` / `?->` step.
///   children = Sibling CST children of the enclosing `postfix_expression`.
///   index = Index of the `optional_member_suffix` child in `children`.
///   accessKind = `MemberAccessKind.arrow` for `?->`, `MemberAccessKind.dot` for `?.`.
///   depth = Recursion depth counter.
///   consumedOut = Receives `2` when a trailing call `(...)` was folded into the step, else `1`.
///
/// Returns: Wrapped (and flattened) `Option`/`Result` `TypeId`, or `invalidType` if not applicable.
///
/// Examples:
/// ---
/// static import creek.emit_ns;
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// size_t consumed = 0;
/// assert(inferOptionalMemberStep(state, creek.types.invalidType, null, 0, creek.emit_ns.MemberAccessKind.dot, 0, consumed) == creek.types.invalidType);
/// ---
creek.types.TypeId inferOptionalMemberStep(ref creek.emit_state.EmitState state, creek.types.TypeId current, const(ecrs.registry.EntityId)[] children, size_t index, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	consumedOut = 1;
	if (current == creek.types.invalidType || index >= children.length || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	immutable optSuffix = unwrapOptionalSuffix(state, children[index]);
	if (optSuffix == ecrs.registry.invalidEntity) return creek.types.invalidType;

	ecrs.registry.EntityId[2] stepKids;
	immutable stepCount = buildOptionalStepSlice(state, optSuffix, children, index, stepKids);
	immutable baseType = creek.emit_types.decayType(*state.types, current);
	immutable shape = creek.emit_slice.classifyTryWrapper(*state.types, baseType);
	if (shape.kind == creek.emit_slice.TryWrapperKind.option_)
		return inferOptionChainStep(state, baseType, shape, stepKids[0 .. stepCount], accessKind, depth, consumedOut);
	if (shape.kind == creek.emit_slice.TryWrapperKind.result_)
		return inferResultChainStep(state, baseType, shape, stepKids[0 .. stepCount], accessKind, depth, consumedOut);
	if (creek.types.typeOf(*state.types, baseType).kind == creek.types.TypeKind.pointer)
		return inferPointerChainStep(state, baseType, stepKids[0 .. stepCount], accessKind, depth, consumedOut);
	const proto = creek.emit_operator.classifyErrorProtocol(state, baseType);
	if (proto.probeKind != creek.emit_operator.ErrorProbeKind.none)
		return inferCustomErrorChainStep(state, proto, stepKids[0 .. stepCount], accessKind, depth, consumedOut);
	return creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `?.` and `?->` member/call steps
/// Lowers an optional-chaining postfix step (`?.member` or `?->member`, folding any trailing call `(...)` into the short-circuit branch).
///
/// Params:
///   state = Emitter state.
///   receiver = Already-evaluated LHS `EmittedValue` (evaluated once).
///   children = Sibling CST children of the enclosing `postfix_expression`.
///   index = Index of the `optional_member_suffix` child in `children`.
///   accessKind = `MemberAccessKind.arrow` for `?->`, `MemberAccessKind.dot` for `?.`.
///   depth = Recursion depth counter.
///   consumedOut = Receives `2` when a trailing call `(...)` was folded into the step, else `1`.
///
/// Returns: Non-lvalue `EmittedValue` of the resulting `Option` or `Result`, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_ns;
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// size_t consumed = 0;
/// assert(!emitOptionalMemberStep(state, empty, null, 0, creek.emit_ns.MemberAccessKind.dot, 0, consumed).valid);
/// ---
creek.emit_state.EmittedValue emitOptionalMemberStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, const(ecrs.registry.EntityId)[] children, size_t index, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	consumedOut = 1;
	if (!receiver.valid || index >= children.length || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek) {
		cast(void) creek.emit_state.failEmit(state, "`?.` / `?->` optional chaining requires Creek dialect");
		return creek.emit_state.EmittedValue.init;
	}
	immutable optSuffix = unwrapOptionalSuffix(state, children[index]);
	if (optSuffix == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed optional chaining suffix");
		return creek.emit_state.EmittedValue.init;
	}
	ecrs.registry.EntityId[2] stepKids;
	immutable stepCount = buildOptionalStepSlice(state, optSuffix, children, index, stepKids);

	immutable baseType = creek.emit_types.decayType(*state.types, receiver.typeId);
	immutable shape = creek.emit_slice.classifyTryWrapper(*state.types, baseType);
	if (shape.kind == creek.emit_slice.TryWrapperKind.option_)
		return emitOptionChainStep(state, receiver, baseType, shape, stepKids[0 .. stepCount], accessKind, depth, consumedOut);
	if (shape.kind == creek.emit_slice.TryWrapperKind.result_)
		return emitResultChainStep(state, receiver, baseType, shape, stepKids[0 .. stepCount], accessKind, depth, consumedOut);
	if (creek.types.typeOf(*state.types, baseType).kind == creek.types.TypeKind.pointer)
		return emitPointerChainStep(state, receiver, stepKids[0 .. stepCount], accessKind, depth, consumedOut);
	const proto = creek.emit_operator.classifyErrorProtocol(state, baseType);
	if (proto.probeKind != creek.emit_operator.ErrorProbeKind.none)
		return emitCustomErrorChainStep(state, receiver, proto, stepKids[0 .. stepCount], accessKind, depth, consumedOut);
	cast(void) creek.emit_state.failEmit(state, "`?.` / `?->` requires `creek::Option`, `creek::Result`, a pointer, or a type defining `operator error`");
	return creek.emit_state.EmittedValue.init;
}


// --- `or` propagation, error binding, jumps, blocks, and fallback values -----

// bounded: `creek.emit_state.maxEmitDepth`, compile-time constant evaluation of `or` chains
/// Evaluates a compile-time constant `or_expression` chain; Creek `or` operates on `Option`, `Result`, and pointers rather than integer constants.
///
/// Params:
///   state = Emitter state.
///   children = Direct CST children of `or_expression`.
///   depth = Recursion depth counter.
///
/// Returns: `ConstantKind.invalid` (C23 `||` constant folding runs through `opLogOr`).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.emit_types;
/// creek.emit_state.EmitState state;
/// assert(evalOrConstant(state, null, 0).kind == creek.emit_types.ConstantKind.invalid);
/// ---
creek.emit_types.ConstantValue evalOrConstant(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @safe {
	cast(void) state;
	cast(void) children;
	cast(void) depth;
	return creek.emit_types.ConstantValue.init;
}

// bounded: `creek.emit_state.maxEmitDepth`, type inference for `or` chains
/// Infers the resulting `TypeId` of a Creek `or_expression` chain (`a or return`, `a or (auto e) recover(e)`, `ptr or &fallback`).
///
/// Params:
///   state = Emitter state.
///   children = Direct CST children of `or_expression` (`conditional_expression`, followed by `or_step` nodes).
///   depth = Recursion depth counter.
///
/// Returns: Canonical result `TypeId`, or `invalidType` if unresolved.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(inferOrChainType(state, null, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferOrChainType(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	if (children.length < 2 || depth >= creek.emit_state.maxEmitDepth) return creek.types.invalidType;
	creek.types.TypeId current = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, children[0], depth + 1));
	foreach (stepNode; children[1 .. $]) {
		if (current == creek.types.invalidType) return creek.types.invalidType;
		current = inferOrStepType(state, current, stepNode, depth + 1);
	}
	return current;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering Creek `or` chains
/// Lowers a Creek `or_expression` chain supporting `Option(T)`, `Result(T, E)`, and nullable `T *` with optional `(auto e)` error binding, diverging handlers, and fallback values.
///
/// Params:
///   state = Emitter state.
///   children = Direct CST children of `or_expression` (`conditional_expression`, followed by `or_step` nodes).
///   depth = Recursion depth counter.
///
/// Returns: Resulting `EmittedValue` with `valid == true` on success.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!emitOrChain(state, null, 0).valid);
/// ---
creek.emit_state.EmittedValue emitOrChain(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	if (children.length < 2 || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek) {
		cast(void) creek.emit_state.failEmit(state, "`or` operator requires Creek dialect");
		return creek.emit_state.EmittedValue.init;
	}
	immutable outerAllowDiverging = state.allowDivergingOr;
	state.allowDivergingOr = false;
	scope(exit) state.allowDivergingOr = outerAllowDiverging;

	immutable savedTarget = state.expectedTargetType;
	const firstText = creek.emit_types.cstTrimmedText(state, children[0]);
	if (firstText.length == 0 || firstText[0] != '.')
		state.expectedTargetType = creek.types.invalidType;
	creek.emit_state.EmittedValue current = creek.emit_expr.emitExpression(state, children[0], depth + 1);
	state.expectedTargetType = savedTarget;
	if (!current.valid) return current;

	foreach (stepNode; children[1 .. $]) {
		current = emitOrStep(state, current, stepNode, outerAllowDiverging, depth + 1);
		if (!current.valid) return current;
	}
	return current;
}


// --- helpers: optional chaining ----------------------------------------------

private ecrs.registry.EntityId unwrapOptionalSuffix(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.optionalMemberSuffix)
		return node;
	return creek.emit_types.findDirectChild(state, node, rules.optionalMemberSuffix);
}

private size_t buildOptionalStepSlice(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId optSuffix, const(ecrs.registry.EntityId)[] children, size_t index, ref ecrs.registry.EntityId[2] stepKids) @trusted {
	stepKids[0] = optSuffix;
	if (index + 1 < children.length) {
		const nextText = creek.emit_types.cstTrimmedText(state, children[index + 1]);
		if (nextText.length > 0 && nextText[0] == '(') {
			stepKids[1] = children[index + 1];
			return 2;
		}
	}
	return 1;
}

private creek.types.TypeId inferOptionChainStep(ref creek.emit_state.EmitState state, creek.types.TypeId baseType, ref const creek.emit_slice.TryShape shape, const(ecrs.registry.EntityId)[] stepKids, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	const okVariant = &creek.types.typeOf(*state.types, baseType).variants[shape.okIdx];
	if (okVariant.isVoidPayload || !okVariant.hasPayload) return creek.types.invalidType;
	immutable innerType = okVariant.payloadType;
	immutable stepType = creek.emit_types.inferPostfixMemberStep(state, innerType, stepKids, 0, accessKind, depth + 1, consumedOut);
	if (stepType == creek.types.invalidType) return creek.types.invalidType;
	return wrapOptionResultType(state, stepType, depth);
}

private creek.types.TypeId inferPointerChainStep(ref creek.emit_state.EmitState state, creek.types.TypeId ptrType, const(ecrs.registry.EntityId)[] stepKids, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	immutable stepType = creek.emit_types.inferPostfixMemberStep(state, ptrType, stepKids, 0, accessKind, depth + 1, consumedOut);
	if (stepType == creek.types.invalidType) return creek.types.invalidType;
	return wrapOptionResultType(state, stepType, depth);
}

private creek.types.TypeId wrapOptionResultType(ref creek.emit_state.EmitState state, creek.types.TypeId rawStepType, size_t depth) {
	immutable stepKind = creek.types.typeOf(*state.types, rawStepType).kind;
	immutable normalized = stepKind == creek.types.TypeKind.void_
		? rawStepType
		: creek.emit_types.decayType(*state.types, rawStepType);
	if (creek.emit_slice.classifyTryWrapper(*state.types, normalized).kind == creek.emit_slice.TryWrapperKind.option_)
		return normalized;
	return creek.emit_slice.instantiateCreekOption(state, normalized, depth + 1);
}

private creek.types.TypeId inferResultChainStep(ref creek.emit_state.EmitState state, creek.types.TypeId baseType, ref const creek.emit_slice.TryShape shape, const(ecrs.registry.EntityId)[] stepKids, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	const okVariant = &creek.types.typeOf(*state.types, baseType).variants[shape.okIdx];
	if (okVariant.isVoidPayload || !okVariant.hasPayload) return creek.types.invalidType;
	immutable innerType = okVariant.payloadType;
	immutable lhsErrType = resultErrorPayloadType(state, baseType, shape);
	immutable stepType = creek.emit_types.inferPostfixMemberStep(state, innerType, stepKids, 0, accessKind, depth + 1, consumedOut);
	if (stepType == creek.types.invalidType) return creek.types.invalidType;
	immutable wrapNullPtr = accessKind == creek.emit_ns.MemberAccessKind.arrow
		&& creek.types.typeOf(*state.types, innerType).kind == creek.types.TypeKind.pointer;
	return computeChainedResultType(state, lhsErrType, stepType, wrapNullPtr, depth);
}

private creek.types.TypeId computeChainedResultType(ref creek.emit_state.EmitState state, creek.types.TypeId lhsErrType, creek.types.TypeId rawStepType, bool wrapNullPtr, size_t depth) {
	immutable stepKind = creek.types.typeOf(*state.types, rawStepType).kind;
	immutable normalized = stepKind == creek.types.TypeKind.void_
		? rawStepType
		: creek.emit_types.decayType(*state.types, rawStepType);
	immutable stepShape = creek.emit_slice.classifyTryWrapper(*state.types, normalized);
	if (stepShape.kind != creek.emit_slice.TryWrapperKind.result_) {
		immutable okType = wrapNullPtr ? wrapOptionResultType(state, normalized, depth) : normalized;
		return okType != creek.types.invalidType
			? creek.emit_slice.instantiateCreekResult(state, okType, lhsErrType, depth + 1)
			: creek.types.invalidType;
	}
	immutable rhsErrType = resultErrorPayloadType(state, normalized, stepShape);
	immutable unifiedErr = unifyResultErrorTypes(state, lhsErrType, rhsErrType);
	if (unifiedErr == creek.types.invalidType) return creek.types.invalidType;
	if (!wrapNullPtr && unifiedErr == rhsErrType) return normalized;
	immutable rawOkType = unwrappedTryPayloadType(state, normalized, stepShape);
	immutable okType = wrapNullPtr ? wrapOptionResultType(state, rawOkType, depth) : rawOkType;
	return okType != creek.types.invalidType
		? creek.emit_slice.instantiateCreekResult(state, okType, unifiedErr, depth + 1)
		: creek.types.invalidType;
}

private bool isScalarKind(creek.types.TypeKind kind) @safe {
	return creek.types.isIntegerKind(kind) || creek.types.isFloatKind(kind);
}

private bool canImplicitlyConvertError(ref creek.emit_state.EmitState state, creek.types.TypeId fromType, creek.types.TypeId toType) {
	if (fromType == toType) return true;
	if (fromType == creek.types.invalidType || toType == creek.types.invalidType) return false;
	immutable fromKind = creek.types.typeOf(*state.types, fromType).kind;
	immutable toKind = creek.types.typeOf(*state.types, toType).kind;
	if (isScalarKind(fromKind) && isScalarKind(toKind))
		return true;
	return creek.emit_operator.hasImplicitConversionOperator(state, fromType, toType);
}

private creek.types.TypeId unifyResultErrorTypes(ref creek.emit_state.EmitState state, creek.types.TypeId lhsErr, creek.types.TypeId rhsErr) {
	if (lhsErr == rhsErr) return lhsErr;
	if (canImplicitlyConvertError(state, rhsErr, lhsErr)) return lhsErr;
	if (canImplicitlyConvertError(state, lhsErr, rhsErr)) return rhsErr;
	immutable targetType = state.expectedTargetType != creek.types.invalidType
		? state.expectedTargetType
		: state.currentReturnType;
	immutable targetShape = creek.emit_slice.classifyTryWrapper(*state.types, targetType);
	if (targetShape.kind == creek.emit_slice.TryWrapperKind.result_) {
		immutable targetErr = resultErrorPayloadType(state, targetType, targetShape);
		if (canImplicitlyConvertError(state, lhsErr, targetErr) && canImplicitlyConvertError(state, rhsErr, targetErr))
			return targetErr;
	}
	return creek.types.invalidType;
}

private creek.emit_state.EmittedValue materializeZeroCopySlot(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver) {
	if (receiver.isLvalue) return receiver;
	auto slot = creek.emit_slice.materializeRecordSlot(state, receiver);
	slot.isConst = true;
	return slot;
}

private doir.core.strings.StringId emitTagEqualsFailU1(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue opSlot, size_t failIdx) {
	immutable opType = opSlot.typeId;
	immutable tagType = creek.types.typeOf(*state.types, opType).fields[0].fieldType;
	immutable tagDoir = creek.emit_state.emitTypeName(state, tagType);
	immutable tagPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, tagType));
	immutable tagAddr = creek.emit_state.emitBinaryCall(state, tagPtrDoir, "std.types.field_pointer", opSlot.doirName, creek.emit_state.ensureFieldEntity(state, opType, 0));
	immutable tagVal = creek.emit_state.emitUnaryCall(state, tagDoir, "std.pointers.load", tagAddr);
	immutable failTagVal = creek.types.typeOf(*state.types, opType).variants[failIdx].tagValue;
	immutable failTagId = creek.emit_state.emitRuntimeInteger(state, tagType, cast(ulong) failTagVal, creek.emit_state.SignKind.positive);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	return creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_equal", tagVal, failTagId);
}

private doir.core.strings.StringId allocValueSlot(ref creek.emit_state.EmitState state, creek.types.TypeId slotType) {
	immutable valDoir = creek.emit_state.emitTypeName(state, slotType);
	immutable ptrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, slotType));
	return creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", valDoir);
}

private bool storeValueSlot(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotId, creek.types.TypeId slotType, doir.core.strings.StringId valueId) {
	immutable valDoir = creek.emit_state.emitTypeName(state, slotType);
	return creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotId, valueId) != doir.core.strings.refused;
}

private creek.emit_state.EmittedValue loadValueSlot(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotId, creek.types.TypeId slotType) {
	immutable valDoir = creek.emit_state.emitTypeName(state, slotType);
	immutable loaded = creek.emit_state.emitUnaryCall(state, valDoir, "std.pointers.load", slotId);
	return creek.emit_state.EmittedValue(loaded, slotType, false, false, loaded != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitOptionChainStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, creek.types.TypeId baseType, ref const creek.emit_slice.TryShape shape, const(ecrs.registry.EntityId)[] stepKids, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	const okVariant = &creek.types.typeOf(*state.types, baseType).variants[shape.okIdx];
	if (okVariant.isVoidPayload || !okVariant.hasPayload) {
		cast(void) creek.emit_state.failEmit(state, "cannot apply `?.` / `?->` to `creek::Option(void)`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable outType = inferOptionChainStep(state, baseType, shape, stepKids, accessKind, depth, consumedOut);
	immutable opSlot = materializeZeroCopySlot(state, receiver);
	if (!opSlot.valid) return creek.emit_state.EmittedValue.init;
	if (outType == creek.types.invalidType) {
		immutable probeInner = creek.emit_slice.projectTaggedPayloadLvalue(state, opSlot, shape.okIdx);
		cast(void) creek.emit_expr.emitPostfixMemberStep(state, probeInner, stepKids, 0, accessKind, depth + 1, consumedOut);
		if (!state.failed) cast(void) creek.emit_state.failEmit(state, "invalid member access in `?.` / `?->` chain");
		return creek.emit_state.EmittedValue.init;
	}

	immutable resultSlot = allocValueSlot(state, outType);
	immutable failLabel = creek.emit_state.freshName(state, "_optc_none_");
	immutable endLabel = creek.emit_state.freshName(state, "_optc_end_");
	immutable isFail = emitTagEqualsFailU1(state, opSlot, shape.failIdx);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isFail, failLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	immutable innerVal = creek.emit_slice.projectTaggedPayloadLvalue(state, opSlot, shape.okIdx);
	if (!innerVal.valid) return creek.emit_state.EmittedValue.init;
	if (accessKind == creek.emit_ns.MemberAccessKind.arrow && creek.types.typeOf(*state.types, innerVal.typeId).kind == creek.types.TypeKind.pointer) {
		immutable loadedPtr = creek.emit_expr.toRvalue(state, innerVal);
		immutable ptrNonNull = creek.emit_state.emitToU1(state, loadedPtr.doirName, loadedPtr.typeId);
		immutable ptrIsNull = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", ptrNonNull);
		if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", ptrIsNull, failLabel) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
	}

	immutable stepRaw = creek.emit_expr.emitPostfixMemberStep(state, innerVal, stepKids, 0, accessKind, depth + 1, consumedOut);
	if (!stepRaw.valid) return creek.emit_state.EmittedValue.init;
	immutable innerIsPtr = creek.types.typeOf(*state.types, innerVal.typeId).kind == creek.types.TypeKind.pointer;
	immutable nullMode = (accessKind == creek.emit_ns.MemberAccessKind.arrow && innerIsPtr)
		? NullPtrNormalize.toNone
		: NullPtrNormalize.preserve;
	if (!storeOptionStepValue(state, resultSlot, outType, stepRaw, nullMode))
		return creek.emit_state.EmittedValue.init;
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, failLabel);
	immutable outShape = creek.emit_slice.classifyTryWrapper(*state.types, outType);
	immutable noneVal = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.failIdx, doir.core.strings.unnamed);
	if (!noneVal.valid || !storeValueSlot(state, resultSlot, outType, noneVal.doirName))
		return creek.emit_state.EmittedValue.init;

	creek.emit_slice.emitPlaceLabelLocal(state, endLabel);
	return loadValueSlot(state, resultSlot, outType);
}

private creek.emit_state.EmittedValue emitPointerChainStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, const(ecrs.registry.EntityId)[] stepKids, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	immutable ptrVal = creek.emit_expr.toRvalue(state, receiver);
	if (!ptrVal.valid) return creek.emit_state.EmittedValue.init;
	immutable outType = inferPointerChainStep(state, ptrVal.typeId, stepKids, accessKind, depth, consumedOut);
	if (outType == creek.types.invalidType) {
		cast(void) creek.emit_expr.emitPostfixMemberStep(state, ptrVal, stepKids, 0, accessKind, depth + 1, consumedOut);
		if (!state.failed) cast(void) creek.emit_state.failEmit(state, "invalid member access in pointer `?.` / `?->` chain");
		return creek.emit_state.EmittedValue.init;
	}

	immutable resultSlot = allocValueSlot(state, outType);
	immutable failLabel = creek.emit_state.freshName(state, "_ptrc_null_");
	immutable endLabel = creek.emit_state.freshName(state, "_ptrc_end_");
	immutable nonNull = creek.emit_state.emitToU1(state, ptrVal.doirName, ptrVal.typeId);
	immutable isNull = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", nonNull);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isNull, failLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	immutable stepRaw = creek.emit_expr.emitPostfixMemberStep(state, ptrVal, stepKids, 0, accessKind, depth + 1, consumedOut);
	if (!stepRaw.valid) return creek.emit_state.EmittedValue.init;
	if (!storeOptionStepValue(state, resultSlot, outType, stepRaw, NullPtrNormalize.toNone))
		return creek.emit_state.EmittedValue.init;
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, failLabel);
	immutable outShape = creek.emit_slice.classifyTryWrapper(*state.types, outType);
	immutable noneVal = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.failIdx, doir.core.strings.unnamed);
	if (!noneVal.valid || !storeValueSlot(state, resultSlot, outType, noneVal.doirName))
		return creek.emit_state.EmittedValue.init;

	creek.emit_slice.emitPlaceLabelLocal(state, endLabel);
	return loadValueSlot(state, resultSlot, outType);
}

private enum NullPtrNormalize : ubyte {
	preserve = 0,
	toNone = 1,
}

private bool storeOptionStepValue(ref creek.emit_state.EmitState state, doir.core.strings.StringId resultSlot, creek.types.TypeId outType, const creek.emit_state.EmittedValue stepRaw, NullPtrNormalize nullMode) @trusted {
	immutable outShape = creek.emit_slice.classifyTryWrapper(*state.types, outType);
	if (stepRaw.isVoid) {
		immutable wrappedVoid = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, doir.core.strings.unnamed);
		return wrappedVoid.valid && storeValueSlot(state, resultSlot, outType, wrappedVoid.doirName);
	}
	immutable stepVal = creek.emit_expr.toRvalue(state, stepRaw);
	if (!stepVal.valid) return false;
	if (stepVal.typeId == outType)
		return storeValueSlot(state, resultSlot, outType, stepVal.doirName);
	if (nullMode == NullPtrNormalize.toNone && creek.types.typeOf(*state.types, stepVal.typeId).kind == creek.types.TypeKind.pointer) {
		immutable nullLbl = creek.emit_state.freshName(state, "_pnorm_null_");
		immutable doneLbl = creek.emit_state.freshName(state, "_pnorm_done_");
		immutable nonNull = creek.emit_state.emitToU1(state, stepVal.doirName, stepVal.typeId);
		immutable isNull = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", nonNull);
		if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isNull, nullLbl) == doir.core.strings.refused)
			return false;
		immutable okWrapped = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, stepVal.doirName);
		if (!okWrapped.valid || !storeValueSlot(state, resultSlot, outType, okWrapped.doirName)) return false;
		creek.emit_slice.emitJumpLabelLocal(state, doneLbl);
		creek.emit_slice.emitPlaceLabelLocal(state, nullLbl);
		immutable noneWrapped = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.failIdx, doir.core.strings.unnamed);
		if (!noneWrapped.valid || !storeValueSlot(state, resultSlot, outType, noneWrapped.doirName)) return false;
		creek.emit_slice.emitPlaceLabelLocal(state, doneLbl);
		return true;
	}
	immutable wrapped = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, stepVal.doirName);
	return wrapped.valid && storeValueSlot(state, resultSlot, outType, wrapped.doirName);
}

private creek.emit_state.EmittedValue emitResultChainStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, creek.types.TypeId baseType, ref const creek.emit_slice.TryShape shape, const(ecrs.registry.EntityId)[] stepKids, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	const okVariant = &creek.types.typeOf(*state.types, baseType).variants[shape.okIdx];
	if (okVariant.isVoidPayload || !okVariant.hasPayload) {
		cast(void) creek.emit_state.failEmit(state, "cannot apply `?.` / `?->` to `creek::Result(void, E)`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable innerType = okVariant.payloadType;
	immutable wrapNullPtr = accessKind == creek.emit_ns.MemberAccessKind.arrow
		&& creek.types.typeOf(*state.types, innerType).kind == creek.types.TypeKind.pointer;
	immutable lhsErrType = resultErrorPayloadType(state, baseType, shape);
	immutable innerStepType = creek.emit_types.inferPostfixMemberStep(state, innerType, stepKids, 0, accessKind, depth + 1, consumedOut);
	immutable opSlot = materializeZeroCopySlot(state, receiver);
	if (!opSlot.valid) return creek.emit_state.EmittedValue.init;
	if (innerStepType == creek.types.invalidType) {
		immutable probeInner = creek.emit_slice.projectTaggedPayloadLvalue(state, opSlot, shape.okIdx);
		cast(void) creek.emit_expr.emitPostfixMemberStep(state, probeInner, stepKids, 0, accessKind, depth + 1, consumedOut);
		if (!state.failed) cast(void) creek.emit_state.failEmit(state, "invalid member access in `creek::Result` `?.` / `?->` chain");
		return creek.emit_state.EmittedValue.init;
	}
	immutable outType = computeChainedResultType(state, lhsErrType, innerStepType, wrapNullPtr, depth);
	if (outType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "incompatible error types in `?.` / `?->` chain over `creek::Result`; use `.map_error(...)` or split with `or return`");
		return creek.emit_state.EmittedValue.init;
	}

	immutable resultSlot = allocValueSlot(state, outType);
	immutable failLabel = creek.emit_state.freshName(state, "_resc_err_");
	immutable endLabel = creek.emit_state.freshName(state, "_resc_end_");
	immutable isFail = emitTagEqualsFailU1(state, opSlot, shape.failIdx);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isFail, failLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	immutable innerVal = creek.emit_slice.projectTaggedPayloadLvalue(state, opSlot, shape.okIdx);
	if (!innerVal.valid) return creek.emit_state.EmittedValue.init;
	if (wrapNullPtr) {
		if (!emitResultNullCheckedArrowStep(state, innerVal, stepKids, resultSlot, outType, endLabel, depth, consumedOut))
			return creek.emit_state.EmittedValue.init;
	} else {
		immutable stepRaw = creek.emit_expr.emitPostfixMemberStep(state, innerVal, stepKids, 0, accessKind, depth + 1, consumedOut);
		if (!stepRaw.valid || !storeResultStepValue(state, resultSlot, outType, stepRaw))
			return creek.emit_state.EmittedValue.init;
		creek.emit_slice.emitJumpLabelLocal(state, endLabel);
	}

	creek.emit_slice.emitPlaceLabelLocal(state, failLabel);
	immutable outShape = creek.emit_slice.classifyTryWrapper(*state.types, outType);
	if (!storePropagatedResultError(state, opSlot, shape, resultSlot, outType, outShape))
		return creek.emit_state.EmittedValue.init;

	creek.emit_slice.emitPlaceLabelLocal(state, endLabel);
	return loadValueSlot(state, resultSlot, outType);
}

private bool storePropagatedResultError(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue srcSlot, ref const creek.emit_slice.TryShape srcShape, doir.core.strings.StringId dstSlot, creek.types.TypeId dstType, ref const creek.emit_slice.TryShape dstShape) @trusted {
	immutable dstErrType = resultErrorPayloadType(state, dstType, dstShape);
	doir.core.strings.StringId errPayload = doir.core.strings.unnamed;
	if (creek.types.typeOf(*state.types, dstErrType).kind != creek.types.TypeKind.void_) {
		immutable errVal = creek.emit_slice.loadTaggedPayloadField(state, srcSlot, srcShape.failIdx);
		if (!errVal.valid || errVal.isVoid) return false;
		errPayload = creek.emit_state.emitConvert(state, errVal.doirName, errVal.typeId, dstErrType);
		if (errPayload == doir.core.strings.refused) return false;
	}
	immutable wrappedErr = creek.emit_slice.buildTaggedUnionRvalue(state, dstType, dstShape.failIdx, errPayload);
	return wrappedErr.valid && storeValueSlot(state, dstSlot, dstType, wrappedErr.doirName);
}

private bool emitResultNullCheckedArrowStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue innerVal, const(ecrs.registry.EntityId)[] stepKids, doir.core.strings.StringId resultSlot, creek.types.TypeId outType, doir.core.strings.StringId endLabel, size_t depth, ref size_t consumedOut) @trusted {
	immutable outShape = creek.emit_slice.classifyTryWrapper(*state.types, outType);
	immutable optOkType = unwrappedTryPayloadType(state, outType, outShape);
	immutable optShape = creek.emit_slice.classifyTryWrapper(*state.types, optOkType);
	immutable nullLabel = creek.emit_state.freshName(state, "_resc_null_");
	immutable loadedPtr = creek.emit_expr.toRvalue(state, innerVal);
	if (!loadedPtr.valid) return false;
	immutable ptrNonNull = creek.emit_state.emitToU1(state, loadedPtr.doirName, loadedPtr.typeId);
	immutable ptrIsNull = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", ptrNonNull);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", ptrIsNull, nullLabel) == doir.core.strings.refused)
		return false;

	immutable stepRaw = creek.emit_expr.emitPostfixMemberStep(state, innerVal, stepKids, 0, creek.emit_ns.MemberAccessKind.arrow, depth + 1, consumedOut);
	if (!stepRaw.valid) return false;
	immutable stepShape = creek.emit_slice.classifyTryWrapper(*state.types, stepRaw.typeId);
	if (stepShape.kind == creek.emit_slice.TryWrapperKind.result_) {
		if (!storeResultStepWrappedInOption(state, resultSlot, outType, outShape, optOkType, stepRaw, stepShape))
			return false;
	} else {
		immutable optSlot = allocValueSlot(state, optOkType);
		if (optSlot == doir.core.strings.refused || !storeOptionStepValue(state, optSlot, optOkType, stepRaw, NullPtrNormalize.toNone))
			return false;
		immutable loadedOpt = loadValueSlot(state, optSlot, optOkType);
		if (!loadedOpt.valid) return false;
		immutable wrappedOk = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, loadedOpt.doirName);
		if (!wrappedOk.valid || !storeValueSlot(state, resultSlot, outType, wrappedOk.doirName))
			return false;
	}
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, nullLabel);
	immutable noneVal = creek.emit_slice.buildTaggedUnionRvalue(state, optOkType, optShape.failIdx, doir.core.strings.unnamed);
	if (!noneVal.valid) return false;
	immutable okNone = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, noneVal.doirName);
	if (!okNone.valid || !storeValueSlot(state, resultSlot, outType, okNone.doirName))
		return false;
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);
	return true;
}

private bool storeResultStepWrappedInOption(ref creek.emit_state.EmitState state, doir.core.strings.StringId resultSlot, creek.types.TypeId outType, ref const creek.emit_slice.TryShape outShape, creek.types.TypeId optOkType, const creek.emit_state.EmittedValue srcResult, ref const creek.emit_slice.TryShape srcShape) @trusted {
	immutable srcSlot = creek.emit_slice.materializeRecordSlot(state, srcResult);
	if (!srcSlot.valid) return false;
	immutable errLabel = creek.emit_state.freshName(state, "_resow_err_");
	immutable doneLabel = creek.emit_state.freshName(state, "_resow_done_");
	immutable isErr = emitTagEqualsFailU1(state, srcSlot, srcShape.failIdx);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isErr, errLabel) == doir.core.strings.refused)
		return false;

	immutable okVal = creek.emit_slice.loadTaggedPayloadField(state, srcSlot, srcShape.okIdx);
	if (!okVal.valid) return false;
	immutable optSlot = allocValueSlot(state, optOkType);
	if (optSlot == doir.core.strings.refused || !storeOptionStepValue(state, optSlot, optOkType, okVal, NullPtrNormalize.preserve))
		return false;
	immutable loadedOpt = loadValueSlot(state, optSlot, optOkType);
	if (!loadedOpt.valid) return false;
	immutable okBuilt = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, loadedOpt.doirName);
	if (!okBuilt.valid || !storeValueSlot(state, resultSlot, outType, okBuilt.doirName)) return false;
	creek.emit_slice.emitJumpLabelLocal(state, doneLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, errLabel);
	if (!storePropagatedResultError(state, srcSlot, srcShape, resultSlot, outType, outShape))
		return false;
	creek.emit_slice.emitPlaceLabelLocal(state, doneLabel);
	return true;
}

private bool storeResultStepValue(ref creek.emit_state.EmitState state, doir.core.strings.StringId resultSlot, creek.types.TypeId outType, const creek.emit_state.EmittedValue stepRaw) @trusted {
	immutable outShape = creek.emit_slice.classifyTryWrapper(*state.types, outType);
	if (stepRaw.isVoid) {
		immutable wrappedVoid = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, doir.core.strings.unnamed);
		return wrappedVoid.valid && storeValueSlot(state, resultSlot, outType, wrappedVoid.doirName);
	}
	immutable stepVal = creek.emit_expr.toRvalue(state, stepRaw);
	if (!stepVal.valid) return false;
	if (stepVal.typeId == outType)
		return storeValueSlot(state, resultSlot, outType, stepVal.doirName);
	immutable stepShape = creek.emit_slice.classifyTryWrapper(*state.types, stepVal.typeId);
	if (stepShape.kind == creek.emit_slice.TryWrapperKind.result_)
		return storeConvertedResult(state, resultSlot, outType, outShape, stepVal, stepShape);
	immutable wrapped = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, stepVal.doirName);
	return wrapped.valid && storeValueSlot(state, resultSlot, outType, wrapped.doirName);
}

private bool storeConvertedResult(ref creek.emit_state.EmitState state, doir.core.strings.StringId resultSlot, creek.types.TypeId outType, ref const creek.emit_slice.TryShape outShape, const creek.emit_state.EmittedValue srcResult, ref const creek.emit_slice.TryShape srcShape) @trusted {
	immutable srcSlot = creek.emit_slice.materializeRecordSlot(state, srcResult);
	if (!srcSlot.valid) return false;
	immutable errLabel = creek.emit_state.freshName(state, "_resconv_err_");
	immutable doneLabel = creek.emit_state.freshName(state, "_resconv_done_");
	immutable isErr = emitTagEqualsFailU1(state, srcSlot, srcShape.failIdx);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isErr, errLabel) == doir.core.strings.refused)
		return false;

	immutable okVal = creek.emit_slice.loadTaggedPayloadField(state, srcSlot, srcShape.okIdx);
	if (!okVal.valid) return false;
	immutable okBuilt = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.okIdx, okVal.isVoid ? doir.core.strings.unnamed : okVal.doirName);
	if (!okBuilt.valid || !storeValueSlot(state, resultSlot, outType, okBuilt.doirName)) return false;
	creek.emit_slice.emitJumpLabelLocal(state, doneLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, errLabel);
	if (!storePropagatedResultError(state, srcSlot, srcShape, resultSlot, outType, outShape))
		return false;

	creek.emit_slice.emitPlaceLabelLocal(state, doneLabel);
	return true;
}


// --- helpers: `or` classification, error binding, inference, and lowering ----

private enum OrRhsKind : ubyte {
	value = 0,
	orJump = 1,
	divergingBlock = 2,
	divergingExpr = 3,
}

private struct OrRhsInfo {
	OrRhsKind kind = OrRhsKind.value;
	ecrs.registry.EntityId blockNode = ecrs.registry.invalidEntity;
}

private struct OrStepParts {
	ecrs.registry.EntityId errBindNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId rhsNode = ecrs.registry.invalidEntity;
}

private OrStepParts parseOrStepNode(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId stepNode) @trusted {
	OrStepParts parts;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, stepNode).ruleId != rules.orStep) {
		parts.rhsNode = stepNode;
		return parts;
	}
	foreach (child; parse.cst.childrenOf(*state.store, stepNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.orErrorBind)
			parts.errBindNode = child;
		else
			parts.rhsNode = child;
	}
	return parts;
}

private OrRhsInfo classifyOrRhs(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rhsNode) @trusted {
	if (rhsNode == ecrs.registry.invalidEntity) return OrRhsInfo.init;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, rhsNode).ruleId == rules.orJumpExpr)
		return OrRhsInfo(OrRhsKind.orJump, ecrs.registry.invalidEntity);
	immutable unwrappedBlock = unwrapSingleBlockExpr(state, rhsNode);
	if (unwrappedBlock != ecrs.registry.invalidEntity && creek.emit_types.blockAlwaysDiverges(state, unwrappedBlock))
		return OrRhsInfo(OrRhsKind.divergingBlock, unwrappedBlock);
	if (creek.emit_types.exprAlwaysDiverges(state, rhsNode))
		return OrRhsInfo(OrRhsKind.divergingExpr, ecrs.registry.invalidEntity);
	return OrRhsInfo.init;
}

private ecrs.registry.EntityId unwrapSingleBlockExpr(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId cursor = node;
	foreach (step; 0 .. 16) {
		if (cursor == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
		immutable rule = parse.cst.syntaxNodeOf(*state.store, cursor).ruleId;
		if (rule == rules.blockExpression) return cursor;
		if (rule == rules.labeledExpression || rule == rules.targetBracedInitializer || rule == rules.designatedBracedInitializer)
			return ecrs.registry.invalidEntity;
		const kids = parse.cst.childrenOf(*state.store, cursor);
		if (kids.length != 1) return ecrs.registry.invalidEntity;
		cursor = kids[0];
	}
	return ecrs.registry.invalidEntity;
}

private bool isBareReturnOrJump(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId jumpNode) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, jumpNode);
	if (!fp.string.startsWith(raw, "return")) return false;
	const rules = &state.grammar.rules;
	if (creek.emit_init.findTargetBracedNode(state, jumpNode) != ecrs.registry.invalidEntity) return false;
	if (creek.emit_types.findDirectChild(state, jumpNode, rules.assignmentExpression) != ecrs.registry.invalidEntity) return false;
	return creek.emit_types.findDirectChild(state, jumpNode, rules.expression) == ecrs.registry.invalidEntity;
}

private creek.types.TypeId unwrappedTryPayloadType(ref creek.emit_state.EmitState state, creek.types.TypeId wrapperType, ref const creek.emit_slice.TryShape shape) {
	const okVariant = &creek.types.typeOf(*state.types, wrapperType).variants[shape.okIdx];
	if (okVariant.isVoidPayload || !okVariant.hasPayload)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	return okVariant.payloadType;
}

private bool rhsTargetsWrapperVariant(ref const creek.emit_state.EmitState state, creek.types.TypeId wrapperType, creek.types.TypeId payloadType, ecrs.registry.EntityId rhsNode) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, rhsNode);
	if (raw.length < 2 || raw[0] != '.') return false;
	size_t stemEnd = 1;
	while (stemEnd < raw.length && ((raw[stemEnd] >= 'a' && raw[stemEnd] <= 'z') || (raw[stemEnd] >= 'A' && raw[stemEnd] <= 'Z') || (raw[stemEnd] >= '0' && raw[stemEnd] <= '9') || raw[stemEnd] == '_'))
		++stemEnd;
	if (stemEnd <= 1) return false;
	const stem = raw[1 .. stemEnd];
	immutable payIsUnion = payloadType != creek.types.invalidType && creek.types.typeOf(*state.types, payloadType).isTaggedUnion;
	if (payIsUnion && creek.types.findTaggedVariant(*state.types, payloadType, stem) != fp.pointer.notFound)
		return false;
	return creek.types.findTaggedVariant(*state.types, wrapperType, stem) != fp.pointer.notFound;
}

private creek.types.TypeId resultErrorPayloadType(ref creek.emit_state.EmitState state, creek.types.TypeId wrapperType, ref const creek.emit_slice.TryShape shape) {
	const failVariant = &creek.types.typeOf(*state.types, wrapperType).variants[shape.failIdx];
	if (failVariant.isVoidPayload || !failVariant.hasPayload)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	return failVariant.payloadType;
}

private creek.types.TypeId unifyPointerOrFallbackType(ref creek.emit_state.EmitState state, creek.types.TypeId lhsPtr, creek.types.TypeId rhsType, ecrs.registry.EntityId rhsNode) @trusted {
	if (rhsType == creek.types.invalidType || rhsType == lhsPtr) return lhsPtr;
	const lhsInfo = &creek.types.typeOf(*state.types, lhsPtr);
	const rhsInfo = &creek.types.typeOf(*state.types, rhsType);
	if (rhsInfo.kind == creek.types.TypeKind.nullptrT || creek.emit_types.cstTrimmedText(state, rhsNode) == "nullptr")
		return lhsPtr;
	if (lhsInfo.kind == creek.types.TypeKind.nullptrT)
		return rhsInfo.kind == creek.types.TypeKind.pointer ? rhsType : creek.types.invalidType;
	if (creek.types.isIntegerKind(rhsInfo.kind)) {
		const raw = creek.emit_types.cstTrimmedText(state, rhsNode);
		if (raw == "0" || raw == "0u" || raw == "0U" || raw == "0L" || raw == "0UL" || raw == "0LL")
			return lhsPtr;
		return creek.types.invalidType;
	}
	if (rhsInfo.kind != creek.types.TypeKind.pointer) return creek.types.invalidType;
	immutable combinedQuals = cast(creek.types.PointerQualifiers)(lhsInfo.pointerQuals | rhsInfo.pointerQuals);
	if (lhsInfo.inner == rhsInfo.inner)
		return creek.types.makePointer(*state.types, lhsInfo.inner, combinedQuals);
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	if (lhsInfo.inner == voidType || rhsInfo.inner == voidType)
		return creek.types.makePointer(*state.types, voidType, combinedQuals);
	return creek.types.invalidType;
}

private creek.types.TypeId inferRhsWithOptionalErrorBind(ref creek.emit_state.EmitState state, creek.types.TypeId lhsType, ref const creek.emit_slice.TryShape shape, ecrs.registry.EntityId errBindNode, ecrs.registry.EntityId rhsNode, size_t depth) @trusted {
	if (errBindNode == ecrs.registry.invalidEntity || shape.kind != creek.emit_slice.TryWrapperKind.result_)
		return creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, rhsNode, depth + 1));
	immutable errType = resultErrorPayloadType(state, lhsType, shape);
	if (creek.types.typeOf(*state.types, errType).kind == creek.types.TypeKind.void_)
		return creek.types.invalidType;
	immutable savedFailed = state.failed;
	const(char)[] bindName;
	bool isConst = false;
	immutable parsedOk = creek.emit_stmt.parseErrorBindNode(state, errBindNode, errType, bindName, isConst, depth + 1);
	if (!parsedOk) {
		state.failed = savedFailed;
		return creek.types.invalidType;
	}
	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	creek.emit_state.SymbolEntry sym;
	const nCopy = fp.string.clone(bindName);
	if (nCopy.isNull) return creek.types.invalidType;
	sym.name = cast(fp.string.String) nCopy.get;
	sym.typeId = errType;
	sym.kind = creek.emit_state.SymbolKind.localSlot;
	sym.isConst = isConst;
	if (creek.emit_state.registerSymbol(state, sym) is null) return creek.types.invalidType;
	return creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, rhsNode, depth + 1));
}

private bool bindOrErrorLocal(ref creek.emit_state.EmitState state, ecrs.registry.EntityId errBindNode, const creek.emit_state.EmittedValue errVal, size_t depth) @trusted {
	const(char)[] bindName;
	bool isConst = false;
	if (!creek.emit_stmt.parseErrorBindNode(state, errBindNode, errVal.typeId, bindName, isConst, depth + 1))
		return false;
	immutable slotId = allocValueSlot(state, errVal.typeId);
	if (slotId == doir.core.strings.refused || !storeValueSlot(state, slotId, errVal.typeId, errVal.doirName))
		return creek.emit_state.failEmit(state, "out of memory binding `or (e)` error local");
	creek.emit_state.SymbolEntry sym;
	const nCopy = fp.string.clone(bindName);
	const dCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
	if (nCopy.isNull || dCopy.isNull) {
		if (!nCopy.isNull) { auto owned = cast(fp.string.String) nCopy.get; fp.string.free(owned); }
		if (!dCopy.isNull) { auto owned = cast(fp.string.String) dCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering `or (e)` error local");
	}
	sym.name = cast(fp.string.String) nCopy.get;
	sym.doirName = cast(fp.string.String) dCopy.get;
	sym.typeId = errVal.typeId;
	sym.kind = creek.emit_state.SymbolKind.localSlot;
	sym.isConst = isConst;
	sym.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, sym) !is null;
}

private creek.types.TypeId inferOrStepType(ref creek.emit_state.EmitState state, creek.types.TypeId lhsType, ecrs.registry.EntityId stepNode, size_t depth) @trusted {
	immutable parts = parseOrStepNode(state, stepNode);
	if (parts.rhsNode == ecrs.registry.invalidEntity) return creek.types.invalidType;
	immutable rhsInfo = classifyOrRhs(state, parts.rhsNode);
	immutable shape = creek.emit_slice.classifyTryWrapper(*state.types, lhsType);
	immutable isPtr = creek.types.typeOf(*state.types, lhsType).kind == creek.types.TypeKind.pointer;
	if (shape.kind == creek.emit_slice.TryWrapperKind.invalid && !isPtr) {
		const proto = creek.emit_operator.classifyErrorProtocol(state, lhsType);
		if (proto.probeKind == creek.emit_operator.ErrorProbeKind.none) return creek.types.invalidType;
		return inferCustomErrorOrStepType(state, lhsType, proto, parts.errBindNode, parts.rhsNode, rhsInfo.kind, depth);
	}
	if (rhsInfo.kind != OrRhsKind.value)
		return shape.kind != creek.emit_slice.TryWrapperKind.invalid ? unwrappedTryPayloadType(state, lhsType, shape) : lhsType;
	if (isPtr) {
		immutable rhsInf = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, parts.rhsNode, depth + 1));
		return unifyPointerOrFallbackType(state, lhsType, rhsInf, parts.rhsNode);
	}
	immutable rhsInf = inferRhsWithOptionalErrorBind(state, lhsType, shape, parts.errBindNode, parts.rhsNode, depth);
	immutable payloadType = unwrappedTryPayloadType(state, lhsType, shape);
	if (shape.kind == creek.emit_slice.TryWrapperKind.option_) {
		if (rhsInf == lhsType || rhsTargetsWrapperVariant(state, lhsType, payloadType, parts.rhsNode))
			return lhsType;
		return payloadType;
	}
	if (rhsTargetsWrapperVariant(state, lhsType, payloadType, parts.rhsNode))
		return lhsType;
	if (rhsInf != creek.types.invalidType && creek.emit_slice.classifyTryWrapper(*state.types, rhsInf).kind == creek.emit_slice.TryWrapperKind.result_)
		return rhsInf;
	return payloadType;
}

private creek.emit_state.EmittedValue emitOrStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ecrs.registry.EntityId stepNode, bool allowDiverging, size_t depth) @trusted {
	immutable parts = parseOrStepNode(state, stepNode);
	if (parts.rhsNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed `or` handler");
		return creek.emit_state.EmittedValue.init;
	}
	immutable lhsDecayed = creek.emit_types.decayType(*state.types, lhsRaw.typeId);
	immutable shape = creek.emit_slice.classifyTryWrapper(*state.types, lhsDecayed);
	immutable lhsKind = creek.types.typeOf(*state.types, lhsDecayed).kind;
	immutable isPtr = lhsKind == creek.types.TypeKind.pointer || lhsKind == creek.types.TypeKind.nullptrT;
	if (shape.kind == creek.emit_slice.TryWrapperKind.invalid && !isPtr) {
		const proto = creek.emit_operator.classifyErrorProtocol(state, lhsDecayed);
		if (proto.probeKind == creek.emit_operator.ErrorProbeKind.none) {
			cast(void) creek.emit_state.failEmit(state, "Creek `or` requires `creek::Option(T)`, `creek::Result(T, E)`, a pointer `T *`, or a type defining `operator error`; use `||` for boolean logical OR");
			return creek.emit_state.EmittedValue.init;
		}
		return emitCustomErrorOrStep(state, lhsRaw, proto, parts, allowDiverging, depth);
	}
	if (parts.errBindNode != ecrs.registry.invalidEntity) {
		if (shape.kind != creek.emit_slice.TryWrapperKind.result_) {
			cast(void) creek.emit_state.failEmit(state, "`or (e)` error binding is only valid on `creek::Result(T, E)`");
			return creek.emit_state.EmittedValue.init;
		}
		if (creek.types.typeOf(*state.types, resultErrorPayloadType(state, lhsDecayed, shape)).kind == creek.types.TypeKind.void_) {
			cast(void) creek.emit_state.failEmit(state, "`or (e)` error binding requires a non-`void` error payload");
			return creek.emit_state.EmittedValue.init;
		}
	}

	immutable rhsInfo = classifyOrRhs(state, parts.rhsNode);
	if (rhsInfo.kind != OrRhsKind.value) {
		if (!allowDiverging) {
			cast(void) creek.emit_state.failEmit(state, "diverging `or` handler (`return`/`break`/`continue`/`goto`/diverging block) is only allowed at statement, variable initializer, or top-level assignment level");
			return creek.emit_state.EmittedValue.init;
		}
		return emitDivergingOrStep(state, lhsRaw, shape, isPtr, parts.errBindNode, parts.rhsNode, rhsInfo.kind, rhsInfo.blockNode, depth);
	}
	if (isPtr)
		return emitPointerFallbackOrStep(state, lhsRaw, parts.rhsNode, depth);
	if (shape.kind == creek.emit_slice.TryWrapperKind.option_)
		return emitOptionFallbackOrStep(state, lhsRaw, shape, parts.rhsNode, depth);
	return emitResultFallbackOrStep(state, lhsRaw, shape, parts.errBindNode, parts.rhsNode, depth);
}

private creek.emit_state.EmittedValue emitDivergingOrStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ref const creek.emit_slice.TryShape shape, bool isPtr, ecrs.registry.EntityId errBindNode, ecrs.registry.EntityId rhsNode, OrRhsKind rhsKind, ecrs.registry.EntityId divergingBlock, size_t depth) @trusted {
	immutable bareReturn = rhsKind == OrRhsKind.orJump && isBareReturnOrJump(state, rhsNode);
	if (shape.kind != creek.emit_slice.TryWrapperKind.invalid)
		return emitTryWrapperDivergingOr(state, lhsRaw, shape, errBindNode, rhsNode, rhsKind, divergingBlock, bareReturn, depth);
	if (!isPtr) {
		cast(void) creek.emit_state.failEmit(state, "left operand of `or` must be `creek::Option`, `creek::Result`, or a pointer");
		return creek.emit_state.EmittedValue.init;
	}
	immutable lhsVal = creek.emit_expr.toRvalue(state, lhsRaw);
	if (!lhsVal.valid) return creek.emit_state.EmittedValue.init;
	if (bareReturn && !state.deducingReturnType && state.currentReturnType != creek.types.invalidType
		&& creek.types.typeOf(*state.types, state.currentReturnType).kind != creek.types.TypeKind.void_) {
		cast(void) creek.emit_state.failEmit(state, "bare `or return` on pointer requires a `void`-returning function; use `or return nullptr` / `.None` / `.Error(...)` or `.creek::pointer_to_option() or return`");
		return creek.emit_state.EmittedValue.init;
	}

	immutable okLabel = creek.emit_state.freshName(state, "_or_ok_");
	immutable truthFlag = creek.emit_state.emitToU1(state, lhsVal.doirName, lhsVal.typeId);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", truthFlag, okLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	if (!emitDivergingBranchAction(state, rhsNode, rhsKind, divergingBlock, depth))
		return creek.emit_state.EmittedValue.init;
	creek.emit_slice.emitPlaceLabelLocal(state, okLabel);
	state.blockTerminated = false;
	return lhsVal;
}

private creek.emit_state.EmittedValue emitTryWrapperDivergingOr(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ref const creek.emit_slice.TryShape shape, ecrs.registry.EntityId errBindNode, ecrs.registry.EntityId rhsNode, OrRhsKind rhsKind, ecrs.registry.EntityId divergingBlock, bool bareReturn, size_t depth) @trusted {
	immutable opSlot = creek.emit_slice.materializeRecordSlot(state, lhsRaw);
	if (!opSlot.valid) return creek.emit_state.EmittedValue.init;
	if (bareReturn && errBindNode != ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "cannot combine `or (e)` error binding with bare `or return`; return an explicit value using the bound error");
		return creek.emit_state.EmittedValue.init;
	}
	if (bareReturn && state.deducingReturnType)
		return creek.emit_slice.loadTaggedPayloadField(state, opSlot, shape.okIdx);

	immutable isFail = emitTagEqualsFailU1(state, opSlot, shape.failIdx);
	immutable notFail = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", isFail);
	immutable okLabel = creek.emit_state.freshName(state, "_or_ok_");
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notFail, okLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	if (bareReturn) {
		if (!emitBarePropagateReturn(state, opSlot, shape))
			return creek.emit_state.EmittedValue.init;
	} else if (errBindNode != ecrs.registry.invalidEntity) {
		if (!creek.emit_state.pushScope(state)) return creek.emit_state.EmittedValue.init;
		scope(exit) creek.emit_state.popScope(state);
		immutable errVal = creek.emit_slice.loadTaggedPayloadField(state, opSlot, shape.failIdx);
		if (!errVal.valid || !bindOrErrorLocal(state, errBindNode, errVal, depth))
			return creek.emit_state.EmittedValue.init;
		if (!emitDivergingBranchAction(state, rhsNode, rhsKind, divergingBlock, depth))
			return creek.emit_state.EmittedValue.init;
	} else {
		if (!emitDivergingBranchAction(state, rhsNode, rhsKind, divergingBlock, depth))
			return creek.emit_state.EmittedValue.init;
	}
	creek.emit_slice.emitPlaceLabelLocal(state, okLabel);
	state.blockTerminated = false;
	return creek.emit_slice.loadTaggedPayloadField(state, opSlot, shape.okIdx);
}

private bool emitDivergingBranchAction(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rhsNode, OrRhsKind rhsKind, ecrs.registry.EntityId divergingBlock, size_t depth) @trusted {
	if (rhsKind == OrRhsKind.orJump)
		return creek.emit_stmt.emitJumpStatement(state, rhsNode, depth + 1);
	if (rhsKind == OrRhsKind.divergingExpr) {
		immutable exprVal = creek.emit_expr.emitExpression(state, rhsNode, depth + 1);
		return exprVal.valid || state.blockTerminated;
	}
	immutable blkVal = creek.emit_stmt.emitBlockExprValue(state, divergingBlock, null, creek.types.invalidType, depth + 1);
	return blkVal.valid || state.blockTerminated;
}

private bool emitBarePropagateReturn(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue opSlot, ref const creek.emit_slice.TryShape opShape) @trusted {
	if (!state.inFunction)
		return creek.emit_state.failEmit(state, "`or return` propagation is only valid inside a function or lambda");
	if (state.inDeferBody || state.activeDeferId != 0)
		return creek.emit_state.failEmit(state, "`return` cannot escape a `defer` body (CK-DeferEscape)");

	immutable retType = state.currentReturnType;
	immutable retShape = creek.emit_slice.classifyTryWrapper(*state.types, retType);
	if (retShape.kind == creek.emit_slice.TryWrapperKind.invalid) {
		creek.emit_state.EmittedValue errArg;
		const(creek.emit_state.EmittedValue)* errPtr = null;
		if (opShape.kind == creek.emit_slice.TryWrapperKind.result_) {
			immutable srcErrType = resultErrorPayloadType(state, opSlot.typeId, opShape);
			if (creek.types.typeOf(*state.types, srcErrType).kind != creek.types.TypeKind.void_) {
				errArg = creek.emit_slice.loadTaggedPayloadField(state, opSlot, opShape.failIdx);
				if (!errArg.valid) return false;
				errPtr = &errArg;
			}
		}
		immutable customRet = creek.emit_operator.emitErrorProtocolFromError(state, retType, errPtr, 0);
		if (customRet.valid)
			return finishPropagatedReturnValue(state, customRet.doirName, retType);
	}
	if (opShape.kind == creek.emit_slice.TryWrapperKind.option_) {
		if (retShape.kind == creek.emit_slice.TryWrapperKind.result_)
			return creek.emit_state.failEmit(state, "cannot propagate `creek::Option` via bare `or return` inside a function returning `creek::Result`; use `.ok_or(error) or return` or `or return .Error(...)`");
		if (retShape.kind != creek.emit_slice.TryWrapperKind.option_)
			return creek.emit_state.failEmit(state, "cannot propagate `creek::Option` via bare `or return` inside a function not returning `creek::Option` or an `operator error` type; supply an explicit return value such as `or return -1`");
	} else {
		if (retShape.kind == creek.emit_slice.TryWrapperKind.option_)
			return creek.emit_state.failEmit(state, "cannot propagate `creek::Result` via bare `or return` inside a function returning `creek::Option`; use `.to_option() or return` or `or return .None`");
		if (retShape.kind != creek.emit_slice.TryWrapperKind.result_)
			return creek.emit_state.failEmit(state, "cannot propagate `creek::Result` via bare `or return` inside a function not returning `creek::Result` or an `operator error` type; supply an explicit return value");
	}

	doir.core.strings.StringId retPayload = doir.core.strings.unnamed;
	if (opShape.kind == creek.emit_slice.TryWrapperKind.result_) {
		immutable srcErrType = resultErrorPayloadType(state, opSlot.typeId, opShape);
		immutable dstErrType = resultErrorPayloadType(state, retType, retShape);
		immutable srcErrVoid = creek.types.typeOf(*state.types, srcErrType).kind == creek.types.TypeKind.void_;
		immutable dstErrVoid = creek.types.typeOf(*state.types, dstErrType).kind == creek.types.TypeKind.void_;
		if (srcErrVoid != dstErrVoid)
			return creek.emit_state.failEmit(state, "cannot propagate `creek::Result` with mismatched `void` and non-`void` error payloads via bare `or return`");
		if (!srcErrVoid) {
			immutable errVal = creek.emit_slice.loadTaggedPayloadField(state, opSlot, opShape.failIdx);
			if (!errVal.valid) return false;
			retPayload = creek.emit_state.emitConvert(state, errVal.doirName, errVal.typeId, dstErrType);
			if (retPayload == doir.core.strings.refused) return false;
		}
	}
	immutable retVal = creek.emit_slice.buildTaggedUnionRvalue(state, retType, retShape.failIdx, retPayload);
	if (!retVal.valid) return false;
	return finishPropagatedReturnValue(state, retVal.doirName, retType);
}

private bool finishPropagatedReturnValue(ref creek.emit_state.EmitState state, doir.core.strings.StringId retValName, creek.types.TypeId retType) @trusted {
	creek.emit_cxx.checkRaiiLocalsOnScopeExit(state, 1, creek.emit_cxx.RaiiExitKind.earlyExit);
	if (!creek.emit_stmt.emitErrorDeferRecordReturn(state, retValName, retType))
		return false;
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable doir.core.strings.StringId[1] retArgs = [retValName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, retCallee, retArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `or return` propagation");
	return true;
}

private creek.emit_state.EmittedValue emitPointerFallbackOrStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ecrs.registry.EntityId rhsNode, size_t depth) @trusted {
	immutable ptrVal = creek.emit_expr.toRvalue(state, lhsRaw);
	if (!ptrVal.valid) return creek.emit_state.EmittedValue.init;
	immutable rhsInf = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, rhsNode, depth + 1));
	immutable resultType = unifyPointerOrFallbackType(state, ptrVal.typeId, rhsInf, rhsNode);
	if (resultType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "pointer `or` fallback must evaluate to a compatible pointer type (use `||` for boolean logical OR)");
		return creek.emit_state.EmittedValue.init;
	}

	immutable resultSlot = allocValueSlot(state, resultType);
	immutable fallbackLabel = creek.emit_state.freshName(state, "_or_pfb_");
	immutable endLabel = creek.emit_state.freshName(state, "_or_pend_");
	immutable nonNull = creek.emit_state.emitToU1(state, ptrVal.doirName, ptrVal.typeId);
	immutable isNull = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", nonNull);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isNull, fallbackLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	immutable lhsConv = creek.emit_state.emitConvertValue(state, ptrVal, resultType);
	if (lhsConv == doir.core.strings.refused || !storeValueSlot(state, resultSlot, resultType, lhsConv))
		return creek.emit_state.EmittedValue.init;
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, fallbackLabel);
	immutable rhsRaw = emitFallbackRhsForTarget(state, resultType, rhsNode, depth);
	if (!rhsRaw.valid) return creek.emit_state.EmittedValue.init;
	if (rhsRaw.isVoid) {
		cast(void) creek.emit_state.failEmit(state, "`or` fallback expression must produce a value or diverge");
		return creek.emit_state.EmittedValue.init;
	}
	immutable rhsRval = creek.emit_expr.toRvalue(state, rhsRaw);
	if (!rhsRval.valid) return creek.emit_state.EmittedValue.init;
	immutable rhsConv = creek.emit_state.emitConvertValue(state, rhsRval, resultType);
	if (rhsConv == doir.core.strings.refused || !storeValueSlot(state, resultSlot, resultType, rhsConv))
		return creek.emit_state.EmittedValue.init;

	creek.emit_slice.emitPlaceLabelLocal(state, endLabel);
	return loadValueSlot(state, resultSlot, resultType);
}

private creek.emit_state.EmittedValue emitFallbackRhsForTarget(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, ecrs.registry.EntityId rhsNode, size_t depth) @trusted {
	immutable bracedNode = creek.emit_init.findTargetBracedNode(state, rhsNode);
	if (bracedNode != ecrs.registry.invalidEntity) {
		if (targetType != creek.types.invalidType && creek.types.typeOf(*state.types, targetType).kind == creek.types.TypeKind.void_
			&& creek.emit_types.cstTrimmedText(state, bracedNode) == "{}")
			return creek.emit_state.EmittedValue(doir.core.strings.unnamed, targetType, false, true, true);
		return creek.emit_init.emitTargetBracedValue(state, targetType, bracedNode, depth + 1);
	}
	immutable savedTarget = state.expectedTargetType;
	state.expectedTargetType = targetType;
	immutable emitted = creek.emit_expr.emitExpression(state, rhsNode, depth + 1);
	state.expectedTargetType = savedTarget;
	return emitted;
}

private creek.emit_state.EmittedValue emitOptionFallbackOrStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ref const creek.emit_slice.TryShape shape, ecrs.registry.EntityId rhsNode, size_t depth) @trusted {
	immutable opSlot = creek.emit_slice.materializeRecordSlot(state, lhsRaw);
	if (!opSlot.valid) return creek.emit_state.EmittedValue.init;
	immutable optType = opSlot.typeId;
	immutable payloadType = unwrappedTryPayloadType(state, optType, shape);
	immutable rhsInf = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, rhsNode, depth + 1));
	immutable keepOption = rhsInf == optType || rhsTargetsWrapperVariant(state, optType, payloadType, rhsNode);
	immutable resultType = keepOption ? optType : payloadType;
	immutable isVoidResult = creek.types.typeOf(*state.types, resultType).kind == creek.types.TypeKind.void_;

	immutable resultSlot = isVoidResult ? doir.core.strings.unnamed : allocValueSlot(state, resultType);
	immutable fallbackLabel = creek.emit_state.freshName(state, "_or_fb_");
	immutable endLabel = creek.emit_state.freshName(state, "_or_end_");
	immutable isFail = emitTagEqualsFailU1(state, opSlot, shape.failIdx);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isFail, fallbackLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	if (!isVoidResult) {
		immutable okSrc = keepOption
			? creek.emit_expr.toRvalue(state, opSlot)
			: creek.emit_slice.loadTaggedPayloadField(state, opSlot, shape.okIdx);
		if (!okSrc.valid || !storeValueSlot(state, resultSlot, resultType, okSrc.doirName))
			return creek.emit_state.EmittedValue.init;
	}
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, fallbackLabel);
	immutable rhsRaw = emitFallbackRhsForTarget(state, resultType, rhsNode, depth);
	if (!rhsRaw.valid) return creek.emit_state.EmittedValue.init;
	if (!isVoidResult) {
		if (rhsRaw.isVoid) {
			cast(void) creek.emit_state.failEmit(state, "`or` fallback expression must produce a value or diverge");
			return creek.emit_state.EmittedValue.init;
		}
		immutable conv = creek.emit_lambda.convertArgPreservingFnRef(state, rhsRaw, resultType, rhsNode);
		if (conv == doir.core.strings.refused || !storeValueSlot(state, resultSlot, resultType, conv))
			return creek.emit_state.EmittedValue.init;
	}

	creek.emit_slice.emitPlaceLabelLocal(state, endLabel);
	if (isVoidResult)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, resultType, false, true, true);
	return loadValueSlot(state, resultSlot, resultType);
}

private creek.emit_state.EmittedValue emitResultFallbackOrStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ref const creek.emit_slice.TryShape shape, ecrs.registry.EntityId errBindNode, ecrs.registry.EntityId rhsNode, size_t depth) @trusted {
	immutable opSlot = creek.emit_slice.materializeRecordSlot(state, lhsRaw);
	if (!opSlot.valid) return creek.emit_state.EmittedValue.init;
	immutable payloadType = unwrappedTryPayloadType(state, opSlot.typeId, shape);
	immutable rhsInf = inferRhsWithOptionalErrorBind(state, opSlot.typeId, shape, errBindNode, rhsNode, depth);
	immutable rhsTargetsSelf = rhsTargetsWrapperVariant(state, opSlot.typeId, payloadType, rhsNode);
	immutable rhsShape = rhsTargetsSelf ? shape : creek.emit_slice.classifyTryWrapper(*state.types, rhsInf);
	immutable chainResult = rhsTargetsSelf || rhsShape.kind == creek.emit_slice.TryWrapperKind.result_;
	immutable resultType = rhsTargetsSelf ? opSlot.typeId : (chainResult ? rhsInf : payloadType);
	immutable isVoidResult = creek.types.typeOf(*state.types, resultType).kind == creek.types.TypeKind.void_;

	immutable resultSlot = isVoidResult ? doir.core.strings.unnamed : allocValueSlot(state, resultType);
	immutable fallbackLabel = creek.emit_state.freshName(state, "_or_rfb_");
	immutable endLabel = creek.emit_state.freshName(state, "_or_rend_");
	immutable isFail = emitTagEqualsFailU1(state, opSlot, shape.failIdx);
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isFail, fallbackLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	if (!isVoidResult) {
		if (!storeResultOkIntoFallbackSlot(state, opSlot, shape, resultSlot, resultType, rhsShape, chainResult))
			return creek.emit_state.EmittedValue.init;
	}
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, fallbackLabel);
	if (!emitResultFallbackRhsStore(state, opSlot, shape, errBindNode, rhsNode, resultSlot, resultType, isVoidResult, depth))
		return creek.emit_state.EmittedValue.init;

	creek.emit_slice.emitPlaceLabelLocal(state, endLabel);
	if (isVoidResult)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, resultType, false, true, true);
	return loadValueSlot(state, resultSlot, resultType);
}

private bool emitResultFallbackRhsStore(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue opSlot, ref const creek.emit_slice.TryShape shape, ecrs.registry.EntityId errBindNode, ecrs.registry.EntityId rhsNode, doir.core.strings.StringId resultSlot, creek.types.TypeId resultType, bool isVoidResult, size_t depth) @trusted {
	immutable pushedScope = errBindNode != ecrs.registry.invalidEntity;
	if (pushedScope) {
		if (!creek.emit_state.pushScope(state)) return false;
		immutable errVal = creek.emit_slice.loadTaggedPayloadField(state, opSlot, shape.failIdx);
		if (!errVal.valid || !bindOrErrorLocal(state, errBindNode, errVal, depth)) {
			creek.emit_state.popScope(state);
			return false;
		}
	}
	scope(exit) if (pushedScope) creek.emit_state.popScope(state);

	immutable rhsRaw = emitFallbackRhsForTarget(state, resultType, rhsNode, depth);
	if (!rhsRaw.valid) return false;
	if (isVoidResult) return true;
	if (rhsRaw.isVoid)
		return creek.emit_state.failEmit(state, "`or` fallback expression must produce a value or diverge");
	immutable conv = creek.emit_lambda.convertArgPreservingFnRef(state, rhsRaw, resultType, rhsNode);
	return conv != doir.core.strings.refused && storeValueSlot(state, resultSlot, resultType, conv);
}

private bool storeResultOkIntoFallbackSlot(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue opSlot, ref const creek.emit_slice.TryShape lhsShape, doir.core.strings.StringId resultSlot, creek.types.TypeId resultType, ref const creek.emit_slice.TryShape rhsShape, bool chainResult) @trusted {
	if (!chainResult) {
		immutable okVal = creek.emit_slice.loadTaggedPayloadField(state, opSlot, lhsShape.okIdx);
		return okVal.valid && storeValueSlot(state, resultSlot, resultType, okVal.doirName);
	}
	if (opSlot.typeId == resultType) {
		immutable loaded = creek.emit_expr.toRvalue(state, opSlot);
		return loaded.valid && storeValueSlot(state, resultSlot, resultType, loaded.doirName);
	}
	immutable okVal = creek.emit_slice.loadTaggedPayloadField(state, opSlot, lhsShape.okIdx);
	if (!okVal.valid) return false;
	const dstOk = &creek.types.typeOf(*state.types, resultType).variants[rhsShape.okIdx];
	immutable dstOkIsVoid = dstOk.isVoidPayload || !dstOk.hasPayload;
	if (okVal.isVoid != dstOkIsVoid)
		return creek.emit_state.failEmit(state, "cannot chain `creek::Result` values with incompatible `Ok` payload types");
	doir.core.strings.StringId payloadId = doir.core.strings.unnamed;
	if (!okVal.isVoid) {
		payloadId = creek.emit_state.emitConvertValue(state, okVal, dstOk.payloadType);
		if (payloadId == doir.core.strings.refused) return false;
	}
	immutable rebuilt = creek.emit_slice.buildTaggedUnionRvalue(state, resultType, rhsShape.okIdx, payloadId);
	return rebuilt.valid && storeValueSlot(state, resultSlot, resultType, rebuilt.doirName);
}


// --- Law 7 custom `operator error` / `operator or` lowering ------------------

private struct CustomErrorProbeResult {
	doir.core.strings.StringId isFailU1 = doir.core.strings.refused;
	creek.emit_state.EmittedValue probeSlot;
	creek.emit_slice.TryShape optShape;
}

private CustomErrorProbeResult emitCustomProbeCheck(ref creek.emit_state.EmitState state, ref const creek.emit_operator.ErrorProtocolInfo proto, const creek.emit_state.EmittedValue opSlot, size_t depth) @trusted {
	CustomErrorProbeResult probeResult;
	immutable probeVal = creek.emit_operator.emitErrorProtocolProbe(state, proto, opSlot, depth);
	if (!probeVal.valid) return probeResult;
	if (proto.probeKind == creek.emit_operator.ErrorProbeKind.bool_) {
		probeResult.isFailU1 = creek.emit_state.emitToU1(state, probeVal.doirName, probeVal.typeId);
		return probeResult;
	}
	probeResult.probeSlot = creek.emit_slice.materializeRecordSlot(state, probeVal);
	if (!probeResult.probeSlot.valid) return probeResult;
	probeResult.optShape = creek.emit_slice.classifyTryWrapper(*state.types, proto.probeReturnType);
	immutable isNone = emitTagEqualsFailU1(state, probeResult.probeSlot, probeResult.optShape.failIdx);
	probeResult.isFailU1 = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", isNone);
	return probeResult;
}

private creek.types.TypeId inferCustomErrorChainStep(ref creek.emit_state.EmitState state, ref const creek.emit_operator.ErrorProtocolInfo proto, const(ecrs.registry.EntityId)[] stepKids, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	if (proto.okValueType == creek.types.invalidType || creek.types.typeOf(*state.types, proto.okValueType).kind == creek.types.TypeKind.void_)
		return creek.types.invalidType;
	immutable stepType = creek.emit_types.inferPostfixMemberStep(state, proto.okValueType, stepKids, 0, accessKind, depth + 1, consumedOut);
	if (stepType == creek.types.invalidType) return creek.types.invalidType;
	if (proto.probeKind == creek.emit_operator.ErrorProbeKind.bool_)
		return wrapOptionResultType(state, stepType, depth);
	immutable wrapNullPtr = accessKind == creek.emit_ns.MemberAccessKind.arrow
		&& creek.types.typeOf(*state.types, proto.okValueType).kind == creek.types.TypeKind.pointer;
	return computeChainedResultType(state, proto.errorPayloadType, stepType, wrapNullPtr, depth);
}

private creek.emit_state.EmittedValue emitCustomErrorChainStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, ref const creek.emit_operator.ErrorProtocolInfo proto, const(ecrs.registry.EntityId)[] stepKids, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	if (proto.okValueType == creek.types.invalidType || creek.types.typeOf(*state.types, proto.okValueType).kind == creek.types.TypeKind.void_) {
		cast(void) creek.emit_state.failEmit(state, "cannot apply `?.` / `?->` to `operator error` type without a non-`void` `operator or`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable outType = inferCustomErrorChainStep(state, proto, stepKids, accessKind, depth, consumedOut);
	if (outType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "invalid member access in `?.` / `?->` chain over `operator error` type");
		return creek.emit_state.EmittedValue.init;
	}
	immutable opSlot = materializeZeroCopySlot(state, receiver);
	if (!opSlot.valid) return creek.emit_state.EmittedValue.init;
	immutable probe = emitCustomProbeCheck(state, proto, opSlot, depth);
	if (probe.isFailU1 == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;

	immutable resultSlot = allocValueSlot(state, outType);
	immutable failLabel = creek.emit_state.freshName(state, "_cexc_fail_");
	immutable endLabel = creek.emit_state.freshName(state, "_cexc_end_");
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", probe.isFailU1, failLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	immutable innerVal = creek.emit_operator.emitErrorProtocolUnwrap(state, proto, opSlot, depth);
	if (!innerVal.valid) return creek.emit_state.EmittedValue.init;
	immutable stepRaw = creek.emit_expr.emitPostfixMemberStep(state, innerVal, stepKids, 0, accessKind, depth + 1, consumedOut);
	if (!stepRaw.valid) return creek.emit_state.EmittedValue.init;
	immutable storedOk = proto.probeKind == creek.emit_operator.ErrorProbeKind.bool_
		? storeOptionStepValue(state, resultSlot, outType, stepRaw, NullPtrNormalize.preserve)
		: storeResultStepValue(state, resultSlot, outType, stepRaw);
	if (!storedOk) return creek.emit_state.EmittedValue.init;
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, failLabel);
	immutable outShape = creek.emit_slice.classifyTryWrapper(*state.types, outType);
	if (proto.probeKind == creek.emit_operator.ErrorProbeKind.bool_) {
		immutable noneVal = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.failIdx, doir.core.strings.unnamed);
		if (!noneVal.valid || !storeValueSlot(state, resultSlot, outType, noneVal.doirName))
			return creek.emit_state.EmittedValue.init;
	} else {
		immutable errVal = creek.emit_slice.loadTaggedPayloadField(state, probe.probeSlot, probe.optShape.okIdx);
		immutable dstErrType = resultErrorPayloadType(state, outType, outShape);
		immutable convErr = creek.types.typeOf(*state.types, dstErrType).kind == creek.types.TypeKind.void_
			? doir.core.strings.unnamed
			: creek.emit_state.emitConvert(state, errVal.doirName, errVal.typeId, dstErrType);
		immutable errWrapped = creek.emit_slice.buildTaggedUnionRvalue(state, outType, outShape.failIdx, convErr);
		if (!errWrapped.valid || !storeValueSlot(state, resultSlot, outType, errWrapped.doirName))
			return creek.emit_state.EmittedValue.init;
	}
	creek.emit_slice.emitPlaceLabelLocal(state, endLabel);
	return loadValueSlot(state, resultSlot, outType);
}

private creek.types.TypeId inferCustomErrorOrStepType(ref creek.emit_state.EmitState state, creek.types.TypeId lhsType, ref const creek.emit_operator.ErrorProtocolInfo proto, ecrs.registry.EntityId errBindNode, ecrs.registry.EntityId rhsNode, OrRhsKind rhsKind, size_t depth) @trusted {
	if (rhsKind != OrRhsKind.value) return proto.okValueType;
	creek.types.TypeId rhsInf = creek.types.invalidType;
	if (errBindNode != ecrs.registry.invalidEntity && proto.probeKind == creek.emit_operator.ErrorProbeKind.optionPayload
		&& creek.types.typeOf(*state.types, proto.errorPayloadType).kind != creek.types.TypeKind.void_) {
		immutable savedFailed = state.failed;
		const(char)[] bindName;
		bool isConst = false;
		if (creek.emit_stmt.parseErrorBindNode(state, errBindNode, proto.errorPayloadType, bindName, isConst, depth + 1)
			&& creek.emit_state.pushScope(state)) {
			scope(exit) creek.emit_state.popScope(state);
			creek.emit_state.SymbolEntry sym;
			const nCopy = fp.string.clone(bindName);
			if (!nCopy.isNull) {
				sym.name = cast(fp.string.String) nCopy.get;
				sym.typeId = proto.errorPayloadType;
				sym.kind = creek.emit_state.SymbolKind.localSlot;
				sym.isConst = isConst;
				if (creek.emit_state.registerSymbol(state, sym) !is null)
					rhsInf = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, rhsNode, depth + 1));
			}
		} else {
			state.failed = savedFailed;
		}
	} else {
		rhsInf = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, rhsNode, depth + 1));
	}
	if (rhsInf == lhsType) return lhsType;
	return proto.okValueType;
}

private creek.emit_state.EmittedValue emitCustomErrorOrStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ref const creek.emit_operator.ErrorProtocolInfo proto, ref const OrStepParts parts, bool allowDiverging, size_t depth) @trusted {
	if (parts.errBindNode != ecrs.registry.invalidEntity) {
		if (proto.probeKind != creek.emit_operator.ErrorProbeKind.optionPayload
			|| creek.types.typeOf(*state.types, proto.errorPayloadType).kind == creek.types.TypeKind.void_) {
			cast(void) creek.emit_state.failEmit(state, "`or (e)` error binding requires `operator error` returning `creek::Option(E)` with non-`void` `E`");
			return creek.emit_state.EmittedValue.init;
		}
	}
	immutable rhsInfo = classifyOrRhs(state, parts.rhsNode);
	if (rhsInfo.kind != OrRhsKind.value) {
		if (!allowDiverging) {
			cast(void) creek.emit_state.failEmit(state, "diverging `or` handler (`return`/`break`/`continue`/`goto`/diverging block) is only allowed at statement, variable initializer, or top-level assignment level");
			return creek.emit_state.EmittedValue.init;
		}
		return emitCustomErrorDivergingOr(state, lhsRaw, proto, parts.errBindNode, parts.rhsNode, rhsInfo.kind, rhsInfo.blockNode, depth);
	}
	return emitCustomErrorFallbackOr(state, lhsRaw, proto, parts.errBindNode, parts.rhsNode, depth);
}

private creek.emit_state.EmittedValue emitCustomErrorDivergingOr(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ref const creek.emit_operator.ErrorProtocolInfo proto, ecrs.registry.EntityId errBindNode, ecrs.registry.EntityId rhsNode, OrRhsKind rhsKind, ecrs.registry.EntityId divergingBlock, size_t depth) @trusted {
	immutable opSlot = materializeZeroCopySlot(state, lhsRaw);
	if (!opSlot.valid) return creek.emit_state.EmittedValue.init;
	immutable bareReturn = rhsKind == OrRhsKind.orJump && isBareReturnOrJump(state, rhsNode);
	if (bareReturn && errBindNode != ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "cannot combine `or (e)` error binding with bare `or return`; return an explicit value using the bound error");
		return creek.emit_state.EmittedValue.init;
	}
	if (bareReturn && state.deducingReturnType)
		return creek.emit_operator.emitErrorProtocolUnwrap(state, proto, opSlot, depth);

	immutable probe = emitCustomProbeCheck(state, proto, opSlot, depth);
	if (probe.isFailU1 == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable notFail = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", probe.isFailU1);
	immutable okLabel = creek.emit_state.freshName(state, "_cor_ok_");
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notFail, okLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	if (bareReturn) {
		if (!emitCustomBarePropagateReturn(state, proto, probe, depth))
			return creek.emit_state.EmittedValue.init;
	} else if (errBindNode != ecrs.registry.invalidEntity) {
		if (!creek.emit_state.pushScope(state)) return creek.emit_state.EmittedValue.init;
		scope(exit) creek.emit_state.popScope(state);
		immutable errVal = creek.emit_slice.loadTaggedPayloadField(state, probe.probeSlot, probe.optShape.okIdx);
		if (!errVal.valid || !bindOrErrorLocal(state, errBindNode, errVal, depth))
			return creek.emit_state.EmittedValue.init;
		if (!emitDivergingBranchAction(state, rhsNode, rhsKind, divergingBlock, depth))
			return creek.emit_state.EmittedValue.init;
	} else {
		if (!emitDivergingBranchAction(state, rhsNode, rhsKind, divergingBlock, depth))
			return creek.emit_state.EmittedValue.init;
	}
	creek.emit_slice.emitPlaceLabelLocal(state, okLabel);
	state.blockTerminated = false;
	return creek.emit_operator.emitErrorProtocolUnwrap(state, proto, opSlot, depth);
}

private bool emitCustomBarePropagateReturn(ref creek.emit_state.EmitState state, ref const creek.emit_operator.ErrorProtocolInfo proto, ref const CustomErrorProbeResult probe, size_t depth) @trusted {
	if (!state.inFunction)
		return creek.emit_state.failEmit(state, "`or return` propagation is only valid inside a function or lambda");
	if (state.inDeferBody || state.activeDeferId != 0)
		return creek.emit_state.failEmit(state, "`return` cannot escape a `defer` body (CK-DeferEscape)");

	immutable retType = state.currentReturnType;
	immutable retShape = creek.emit_slice.classifyTryWrapper(*state.types, retType);
	immutable hasPayload = proto.probeKind == creek.emit_operator.ErrorProbeKind.optionPayload
		&& creek.types.typeOf(*state.types, proto.errorPayloadType).kind != creek.types.TypeKind.void_;
	creek.emit_state.EmittedValue errArg;
	if (hasPayload) {
		errArg = creek.emit_slice.loadTaggedPayloadField(state, probe.probeSlot, probe.optShape.okIdx);
		if (!errArg.valid) return false;
	}
	if (retShape.kind == creek.emit_slice.TryWrapperKind.option_) {
		if (hasPayload)
			return creek.emit_state.failEmit(state, "cannot propagate payload error via bare `or return` inside a function returning `creek::Option`; use `or return .None`");
		immutable noneVal = creek.emit_slice.buildTaggedUnionRvalue(state, retType, retShape.failIdx, doir.core.strings.unnamed);
		return noneVal.valid && finishPropagatedReturnValue(state, noneVal.doirName, retType);
	}
	if (retShape.kind == creek.emit_slice.TryWrapperKind.result_) {
		immutable dstErrType = resultErrorPayloadType(state, retType, retShape);
		immutable dstVoid = creek.types.typeOf(*state.types, dstErrType).kind == creek.types.TypeKind.void_;
		if (hasPayload == dstVoid)
			return creek.emit_state.failEmit(state, "mismatched error payload for bare `or return` into `creek::Result`");
		immutable convPayload = hasPayload
			? creek.emit_state.emitConvert(state, errArg.doirName, errArg.typeId, dstErrType)
			: doir.core.strings.unnamed;
		if (hasPayload && convPayload == doir.core.strings.refused) return false;
		immutable errRet = creek.emit_slice.buildTaggedUnionRvalue(state, retType, retShape.failIdx, convPayload);
		return errRet.valid && finishPropagatedReturnValue(state, errRet.doirName, retType);
	}
	immutable customRet = creek.emit_operator.emitErrorProtocolFromError(state, retType, hasPayload ? &errArg : null, depth);
	if (!customRet.valid)
		return creek.emit_state.failEmit(state, "enclosing return type does not define a matching constructor `Self operator error(...)` for bare `or return`");
	return finishPropagatedReturnValue(state, customRet.doirName, retType);
}

private creek.emit_state.EmittedValue emitCustomErrorFallbackOr(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lhsRaw, ref const creek.emit_operator.ErrorProtocolInfo proto, ecrs.registry.EntityId errBindNode, ecrs.registry.EntityId rhsNode, size_t depth) @trusted {
	immutable opSlot = materializeZeroCopySlot(state, lhsRaw);
	if (!opSlot.valid) return creek.emit_state.EmittedValue.init;
	immutable resultType = inferCustomErrorOrStepType(state, opSlot.typeId, proto, errBindNode, rhsNode, OrRhsKind.value, depth);
	immutable keepSelf = resultType == opSlot.typeId;
	immutable isVoidResult = creek.types.typeOf(*state.types, resultType).kind == creek.types.TypeKind.void_;

	immutable probe = emitCustomProbeCheck(state, proto, opSlot, depth);
	if (probe.isFailU1 == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;

	immutable resultSlot = isVoidResult ? doir.core.strings.unnamed : allocValueSlot(state, resultType);
	immutable fallbackLabel = creek.emit_state.freshName(state, "_cor_fb_");
	immutable endLabel = creek.emit_state.freshName(state, "_cor_end_");
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", probe.isFailU1, fallbackLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	if (!isVoidResult) {
		immutable okSrc = keepSelf
			? creek.emit_expr.toRvalue(state, opSlot)
			: creek.emit_expr.toRvalue(state, creek.emit_operator.emitErrorProtocolUnwrap(state, proto, opSlot, depth));
		if (!okSrc.valid || !storeValueSlot(state, resultSlot, resultType, okSrc.doirName))
			return creek.emit_state.EmittedValue.init;
	}
	creek.emit_slice.emitJumpLabelLocal(state, endLabel);

	creek.emit_slice.emitPlaceLabelLocal(state, fallbackLabel);
	immutable pushedScope = errBindNode != ecrs.registry.invalidEntity;
	if (pushedScope) {
		if (!creek.emit_state.pushScope(state)) return creek.emit_state.EmittedValue.init;
		immutable errVal = creek.emit_slice.loadTaggedPayloadField(state, probe.probeSlot, probe.optShape.okIdx);
		if (!errVal.valid || !bindOrErrorLocal(state, errBindNode, errVal, depth)) {
			creek.emit_state.popScope(state);
			return creek.emit_state.EmittedValue.init;
		}
	}
	scope(exit) if (pushedScope) creek.emit_state.popScope(state);
	immutable rhsRaw = emitFallbackRhsForTarget(state, resultType, rhsNode, depth);
	if (!rhsRaw.valid) return creek.emit_state.EmittedValue.init;
	if (!isVoidResult) {
		if (rhsRaw.isVoid) {
			cast(void) creek.emit_state.failEmit(state, "`or` fallback expression must produce a value or diverge");
			return creek.emit_state.EmittedValue.init;
		}
		immutable conv = creek.emit_lambda.convertArgPreservingFnRef(state, rhsRaw, resultType, rhsNode);
		if (conv == doir.core.strings.refused || !storeValueSlot(state, resultSlot, resultType, conv))
			return creek.emit_state.EmittedValue.init;
	}
	creek.emit_slice.emitPlaceLabelLocal(state, endLabel);
	if (isVoidResult)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, resultType, false, true, true);
	return loadValueSlot(state, resultSlot, resultType);
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Creek grammar parses `?.`, `?->`, `or (auto e)`, and `error defer (auto e)` cleanly while strict C23 rejects them.
	static import creek.syntax.grammar;
	static import ecrs.context;

	creek.syntax.grammar.CreekGrammar creekGrammar;
	scope(exit) creek.syntax.grammar.free(creekGrammar);
	assert(creek.syntax.grammar.loadGrammar(creekGrammar, creek.driver.Dialect.creek), "creek grammar loads");

	creek.syntax.grammar.CreekGrammar strictGrammar;
	scope(exit) creek.syntax.grammar.free(strictGrammar);
	assert(creek.syntax.grammar.loadGrammar(strictGrammar, creek.driver.Dialect.strictC23), "strict C23 grammar loads");

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);

	immutable parsedCreek = creek.syntax.grammar.parseInto(
		creekGrammar,
		store,
		"int f(int a, int b) { error defer (auto e) { a = e; } int x = a?.y?->z() or (auto e) return e; return x; }\n",
		creek.syntax.grammar.GrammarEntry.translationUnit
	);
	assert(parsedCreek.ok, "Creek error-propagation and error-defer syntax parses");

	immutable parsedStrictVars = creek.syntax.grammar.parseInto(
		strictGrammar,
		store,
		"int main(void) { int or = 1, and = 2, not = 3; return or + and + not; }\n",
		creek.syntax.grammar.GrammarEntry.translationUnit
	);
	assert(parsedStrictVars.ok, "strict C23 preserves iso646 words as ordinary identifiers");

	immutable parsedStrictOrJump = creek.syntax.grammar.parseInto(
		strictGrammar,
		store,
		"int main(void) { int x = 0 || return 1; return x; }\n",
		creek.syntax.grammar.GrammarEntry.translationUnit
	);
	assert(!parsedStrictOrJump.ok, "strict C23 rejects `|| return`");

	immutable parsedStrictOptChain = creek.syntax.grammar.parseInto(
		strictGrammar,
		store,
		"int main(void) { int *p = 0; return p?->x; }\n",
		creek.syntax.grammar.GrammarEntry.translationUnit
	);
	assert(!parsedStrictOptChain.ok, "strict C23 rejects `?->`");
}
