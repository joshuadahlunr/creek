/// First-class DOIR overload sets (`creek::overload_set`) and default implicit function overloading (`CK-Overload`, `TF-Overload`).
module creek.emit_overload;

static import creek.driver;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_init;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_operator;
static import creek.emit_state;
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


// --- public types ------------------------------------------------------------

/// Registration phase passed to `prepareFunctionOverload`.
enum OverloadRegisterKind : ubyte {
	definition, /// Concrete function definition with a body.
	prototype, /// Forward function prototype without a body.
	predeclare, /// Phase-2a member function predeclaration inside a `struct`/`union` body.
	templateDef, /// CST-cached `templateFunction` definition (`auto`-return generic or `comptime char[]`).
}

/// Linkage visibility passed to `prepareFunctionOverload`.
enum OverloadLinkage : ubyte {
	external_, /// Non-`static` function participating in external/namespace linkage.
	internal_, /// `static` TU-private function.
}

/// Resolution plan returned by `prepareFunctionOverload` describing how a declaration integrates into the current scope.
struct OverloadSlotPlan {
	bool handled = false; /// True when the declaration was a redundant redeclaration needing no further emission.
	bool isOverloaded = false; /// True when the function belongs to an `OverloadSetEntry` in `state.overloadSets`.
	bool isDuplicateMerge = false; /// True when merging a definition onto an existing prototype/predeclaration of identical signature.
	size_t overloadSetIndex = fp.pointer.notFound; /// Target index in `state.overloadSets` when `isOverloaded` is true.
	size_t memberIndex = fp.pointer.notFound; /// Matched member index on `isDuplicateMerge`, or `notFound` when appending a new overload.
	fp.string.String assignedRootName; /// Assigned unique root DOIR name for this overload member; owned.
}

/// Outcome of `tryEmitExplicitOverloadDecl`.
enum ExplicitOverloadOutcome : ubyte {
	notApplicable, /// Initializer is not `creek::overload_set(...)`.
	matched, /// Overload set was created and bound to the declared name.
	failed, /// Initializer was an overload-set constructor but failed validation or allocation.
}

/// Releases owned buffers inside `plan`.
///
/// Params:
///   plan = Overload slot plan to release.
///
/// Examples:
/// ---
/// OverloadSlotPlan plan;
/// freeOverloadSlotPlan(plan);
/// assert(!plan.isOverloaded);
/// ---
void freeOverloadSlotPlan(ref OverloadSlotPlan plan) {
	fp.string.free(plan.assignedRootName);
	plan = OverloadSlotPlan.init;
}


// --- signature equivalence ---------------------------------------------------

/// Reports whether two canonical `TypeKind.function_` types have identical C++/Creek overload parameter signatures (`CK-Overload`).
/// Return types are intentionally ignored (matching C++ overload identity); pointee `const`/`volatile` qualifiers are significant.
///
/// Params:
///   types = Session type table.
///   firstFn = First function `TypeId`.
///   secondFn = Second function `TypeId`.
///
/// Returns: True if both functions have matching arity, variadic kind, parameter stages, and canonical parameter types.
///
/// Examples:
/// ---
/// static import creek.types;
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable dblId = creek.types.builtinType(types, creek.types.TypeKind.double_);
/// immutable creek.types.TypeId[1] pInt = [intId];
/// immutable creek.types.TypeId[1] pDbl = [dblId];
/// immutable fInt = creek.types.makeFunction(types, intId, pInt[], creek.types.VariadicKind.fixed);
/// immutable fDbl = creek.types.makeFunction(types, intId, pDbl[], creek.types.VariadicKind.fixed);
/// assert(sameOverloadSignature(types, fInt, fInt));
/// assert(!sameOverloadSignature(types, fInt, fDbl));
/// ---
bool sameOverloadSignature(ref const creek.types.TypeTable types, creek.types.TypeId firstFn, creek.types.TypeId secondFn) {
	if (firstFn == creek.types.invalidType || secondFn == creek.types.invalidType) return false;
	const firstInfo = &creek.types.typeOf(types, firstFn);
	const secondInfo = &creek.types.typeOf(types, secondFn);
	if (firstInfo.kind != creek.types.TypeKind.function_ || secondInfo.kind != creek.types.TypeKind.function_) return false;
	if (firstInfo.variadic != secondInfo.variadic) return false;
	immutable count = fp.dynarray.size(firstInfo.parameters);
	if (count != fp.dynarray.size(secondInfo.parameters)) return false;
	foreach (index; 0 .. count) {
		immutable stageA = index < fp.dynarray.size(firstInfo.paramStages) ? firstInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		immutable stageB = index < fp.dynarray.size(secondInfo.paramStages) ? secondInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stageA != stageB) return false;
		if (!sameParamTypeShape(types, firstInfo.parameters[index], secondInfo.parameters[index], 0)) return false;
	}
	return true;
}


// --- implicit overloading registration & promotion ---------------------------

/// Inspects the active scope for an existing binding named `nameSlice`, either merging matching-signature redeclarations or promoting distinct signatures into a DOIR `TF-Overload` set (`CK-Overload`).
///
/// Params:
///   state = Emitter state.
///   nameSlice = Unqualified function name in the current scope/namespace.
///   fnType = Canonical `TypeKind.function_` type id of the new declaration.
///   regKind = Whether this call is a concrete definition, prototype, predeclaration, or CST template definition.
///   linkage = Whether the declaration has external or `static` internal linkage.
///   attrs = Extracted declaration attributes (`unmangled`, `link_name`, `static_method`).
///   planOut = Receives the owned `OverloadSlotPlan`; release with `freeOverloadSlotPlan`.
///
/// Returns: True on success, or false on semantic error or allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_ns;
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_ns.DeclAttrInfo attrs;
/// OverloadSlotPlan plan;
/// assert(prepareFunctionOverload(state, "foo", creek.types.invalidType, OverloadRegisterKind.prototype, OverloadLinkage.external_, attrs, plan));
/// assert(!plan.isOverloaded);
/// ---
bool prepareFunctionOverload(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId fnType, OverloadRegisterKind regKind, OverloadLinkage linkage, ref const creek.emit_ns.DeclAttrInfo attrs, ref OverloadSlotPlan planOut) @trusted {
	planOut = OverloadSlotPlan.init;
	if (nameSlice.length == 0 || fnType == creek.types.invalidType || state.types is null) return true;

	auto existing = findSymbolInActiveScope(state, nameSlice);
	if (existing is null) return true;
	if (existing.kind != creek.emit_state.SymbolKind.functionDecl
		&& existing.kind != creek.emit_state.SymbolKind.templateFunction
		&& existing.kind != creek.emit_state.SymbolKind.overloadSet)
		return creek.emit_state.failEmit(state, "conflicting function declaration: name already bound to non-function symbol");

	size_t matchIndex = fp.pointer.notFound;
	immutable matchReturn = nameSlice == "operator@conv";
	creek.emit_state.SymbolEntry* matched = findMatchingSignatureMember(state, existing, fnType, matchReturn, matchIndex);
	if (matched !is null)
		return handleMatchingSignature(state, existing, matched, matchIndex, regKind, planOut);

	if (nameSlice == "main" && state.currentNamespace == 0)
		return creek.emit_state.failEmit(state, "`main` cannot be overloaded");
	if (!creek.emit_state.isCreekOverloadingEnabled(state) && !creek.emit_operator.isOperatorName(nameSlice))
		return creek.emit_state.failEmit(state, "conflicting function declaration; overloading is disabled in strict C23 mode");

	if (existing.kind != creek.emit_state.SymbolKind.overloadSet) {
		if (!promoteSymbolToOverloadSet(state, existing, nameSlice)) return false;
		existing = findSymbolInActiveScope(state, nameSlice);
		if (existing is null || existing.kind != creek.emit_state.SymbolKind.overloadSet)
			return creek.emit_state.failEmit(state, "internal error promoting symbol to overload set");
	}
	immutable setIndex = existing.overloadSetIndex;
	if (attrs.isUnmangled && overloadSetHasUnmangled(state, setIndex))
		return creek.emit_state.failEmit(state, "at most one overload of a function may be marked `[[creek::unmangled]]`");

	const prefix = (state.currentNamespace != 0 && linkage == OverloadLinkage.external_) ? "_c_nsf_" : "_c_ov_";
	immutable freshId = creek.emit_state.freshName(state, prefix);
	const rootCopy = fp.string.clone(doir.core.strings.text(*state.strings, freshId));
	if (rootCopy.isNull)
		return creek.emit_state.failEmit(state, "out of memory allocating overload DOIR name");
	planOut.assignedRootName = cast(fp.string.String) rootCopy.get;
	planOut.isOverloaded = true;
	planOut.overloadSetIndex = setIndex;
	planOut.memberIndex = fp.pointer.notFound;
	return true;
}

/// Records `memberEntry` into `state.overloadSets[plan.overloadSetIndex]` and emits `std.functions.add_overload` into the set's DOIR block when the member is a concrete DOIR function.
///
/// Params:
///   state = Emitter state.
///   plan = Plan produced by `prepareFunctionOverload`.
///   memberEntry = Owned member symbol moved into the overload set.
///
/// Returns: Pointer to the stored member symbol, or null on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// OverloadSlotPlan plan;
/// creek.emit_state.SymbolEntry entry;
/// assert(finalizeOverloadMember(state, plan, entry) is null);
/// ---
creek.emit_state.SymbolEntry* finalizeOverloadMember(ref creek.emit_state.EmitState state, ref const OverloadSlotPlan plan, ref creek.emit_state.SymbolEntry memberEntry) @trusted {
	if (!plan.isOverloaded || plan.overloadSetIndex >= fp.dynarray.size(state.overloadSets)) {
		creek.emit_state.freeSymbolEntry(memberEntry);
		return null;
	}
	if (state.inExportedScope && !memberEntry.isStatic)
		memberEntry.isExported = true;
	auto ovSet = &state.overloadSets[plan.overloadSetIndex];
	creek.emit_state.SymbolEntry* stored = null;
	bool emitAddCall = false;
	if (plan.isDuplicateMerge && plan.memberIndex < fp.dynarray.size(ovSet.members)) {
		auto slot = &ovSet.members[plan.memberIndex];
		immutable wasDefined = slot.isDefined;
		immutable wasRef = slot.wasReferenced;
		immutable wasExported = slot.isExported;
		creek.emit_state.freeSymbolEntry(*slot);
		*slot = memberEntry;
		slot.wasReferenced = slot.wasReferenced || wasRef;
		slot.isExported = (slot.isExported || wasExported) && !slot.isStatic;
		stored = slot;
		emitAddCall = !wasDefined && stored.isDefined && stored.kind == creek.emit_state.SymbolKind.functionDecl;
	} else {
		if (!fp.dynarray.pushBack(ovSet.members, memberEntry)) {
			creek.emit_state.freeSymbolEntry(memberEntry);
			cast(void) creek.emit_state.failEmit(state, "out of memory appending member to overload set");
			return null;
		}
		stored = &ovSet.members[fp.dynarray.size(ovSet.members) - 1];
		emitAddCall = stored.isDefined && stored.kind == creek.emit_state.SymbolKind.functionDecl;
	}
	if (emitAddCall && fp.string.size(stored.rootDoirName) > 0 && ovSet.ownerBlock != ecrs.registry.invalidEntity) {
		if (!emitAddOverloadDoirCall(state, ovSet.ownerBlock, fp.string.slice(ovSet.doirName), fp.string.slice(stored.rootDoirName)))
			return null;
	}
	if (stored.isExported) {
		if (auto setSym = findSymbolInActiveScope(state, fp.string.slice(ovSet.name)))
			setSym.isExported = true;
	}
	return stored;
}

/// Emits valueless DOIR `extern` declarations, C++ ABI mangling, and `add_overload` registrations for any overload-set prototype members that were called without a definition in the translation unit.
///
/// Params:
///   state = Emitter state at end of translation-unit lowering.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(materializePendingOverloadExterns(state));
/// ---
bool materializePendingOverloadExterns(ref creek.emit_state.EmitState state) @trusted {
	foreach (setIndex; 0 .. fp.dynarray.size(state.overloadSets)) {
		immutable memberCount = fp.dynarray.size(state.overloadSets[setIndex].members);
		foreach (memIndex; 0 .. memberCount) {
			const member = &state.overloadSets[setIndex].members[memIndex];
			if (member.kind != creek.emit_state.SymbolKind.functionDecl || member.isDefined || member.doirMaterialized)
				continue;
			if (!member.wasReferenced && state.mode != creek.emit_state.EmitMode.headerModule)
				continue;
			if (!materializeOneOverloadExtern(state, setIndex, memIndex)) return false;
		}
	}
	return true;
}


// --- explicit overload sets (`creek::overload_set`) --------------------------

/// Handles `auto s = creek::overload_set(f1, f2, ...);` (0 or more arguments, flattening existing sets) declarations at file, namespace, type, or local scope (`CK-Overload`).
///
/// Params:
///   state = Emitter state.
///   varName = Declared variable name receiving the overload set.
///   initNode = Initializer CST entity.
///   attrs = Declaration attributes (`[[creek::link_name]]` is rejected on overload sets).
///   depth = Recursion depth counter.
///
/// Returns: `ExplicitOverloadOutcome.notApplicable`, `matched`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_ns;
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_ns.DeclAttrInfo attrs;
/// assert(tryEmitExplicitOverloadDecl(state, "s", ecrs.registry.invalidEntity, attrs, 0) == ExplicitOverloadOutcome.notApplicable);
/// ---
ExplicitOverloadOutcome tryEmitExplicitOverloadDecl(ref creek.emit_state.EmitState state, const(char)[] varName, ecrs.registry.EntityId initNode, ref const creek.emit_ns.DeclAttrInfo attrs, size_t depth) @trusted {
	if (initNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return ExplicitOverloadOutcome.notApplicable;

	ecrs.registry.EntityId callHead = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId callSuffix = ecrs.registry.invalidEntity;
	if (!unwrapExplicitOverloadCall(state, initNode, callHead, callSuffix))
		return ExplicitOverloadOutcome.notApplicable;
	const calleeName = creek.emit_types.cstTrimmedText(state, callHead);
	if (!creek.emit_ns.isCreekBuiltinName(state, calleeName, "overload_set"))
		return ExplicitOverloadOutcome.notApplicable;

	if (attrs.hasLinkName) {
		cast(void) creek.emit_state.failEmit(state, "cannot apply `[[creek::link_name]]` to an overload set");
		return ExplicitOverloadOutcome.failed;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, callSuffix, argNodes, 0);

	size_t setIndex = fp.pointer.notFound;
	if (!createExplicitOverloadSetEntity(state, varName, setIndex))
		return ExplicitOverloadOutcome.failed;
	foreach (argNode; fp.dynarray.slice(argNodes)) {
		if (!appendExplicitMemberFromNode(state, setIndex, argNode))
			return ExplicitOverloadOutcome.failed;
	}
	if (!bindOverloadSetSymbol(state, varName, setIndex))
		return ExplicitOverloadOutcome.failed;
	return ExplicitOverloadOutcome.matched;
}

/// Lowers an immediate inline invocation `creek::overload_set(f1, f2, ...)(args...)` (`CK-Overload`).
///
/// Params:
///   state = Emitter state.
///   setSuffix = `(f1, f2, ...)` argument list CST node.
///   callSuffix = `(args...)` invocation argument list CST node.
///   depth = Recursion depth counter.
///
/// Returns: Result `EmittedValue`, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitInlineOverloadSetCall(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, 0).valid);
/// ---
creek.emit_state.EmittedValue emitInlineOverloadSetCall(ref creek.emit_state.EmitState state, ecrs.registry.EntityId setSuffix, ecrs.registry.EntityId callSuffix, size_t depth) @trusted {
	if (setSuffix == ecrs.registry.invalidEntity || callSuffix == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) memberNodes;
	scope(exit) fp.dynarray.free(memberNodes);
	collectArgNodes(state, setSuffix, memberNodes, 0);
	size_t setIndex = fp.pointer.notFound;
	if (!createExplicitOverloadSetEntity(state, "", setIndex))
		return creek.emit_state.EmittedValue.init;
	foreach (memberNode; fp.dynarray.slice(memberNodes)) {
		if (!appendExplicitMemberFromNode(state, setIndex, memberNode))
			return creek.emit_state.EmittedValue.init;
	}
	return emitOverloadSetCall(state, setIndex, callSuffix, depth + 1);
}


// --- overload resolution & call lowering -------------------------------------

/// Resolves and lowers a direct call `set(args...)` targeting `state.overloadSets[setIndex]` (`CK-Overload`).
///
/// Params:
///   state = Emitter state.
///   setIndex = Index into `state.overloadSets`.
///   callSuffix = `(args...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Call result `EmittedValue`, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitOverloadSetCall(state, 0, ecrs.registry.invalidEntity, 0).valid);
/// ---
creek.emit_state.EmittedValue emitOverloadSetCall(ref creek.emit_state.EmitState state, size_t setIndex, ecrs.registry.EntityId callSuffix, size_t depth) @trusted {
	if (setIndex >= fp.dynarray.size(state.overloadSets) || callSuffix == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, callSuffix, argNodes, 0);
	const argSlice = fp.dynarray.slice(argNodes);

	fp.dynarray.DynamicArray!ArgRankInfo argInfo;
	scope(exit) fp.dynarray.free(argInfo);
	bool hasUnresolvedTypeParam = false;
	if (!collectArgTypesForRanking(state, argSlice, argInfo, &hasUnresolvedTypeParam, depth + 1))
		return creek.emit_state.EmittedValue.init;

	if (state.inParameterizedFn && hasUnresolvedTypeParam)
		return emitDoirPerSpecializationCall(state, setIndex, argSlice, depth + 1);

	size_t winnerIndex = fp.pointer.notFound;
	if (!selectBestOverload(state, setIndex, null, creek.emit_ns.MemberAccessKind.dot, fp.dynarray.slice(argInfo), winnerIndex))
		return creek.emit_state.EmittedValue.init;
	return invokeWinningMember(state, setIndex, winnerIndex, null, creek.emit_ns.MemberAccessKind.dot, argSlice, depth + 1);
}

/// Resolves and lowers a UFCS call `receiver.set(args...)` / `receiver->set(args...)` targeting `state.overloadSets[setIndex]` (`CK-Overload`, `CK-UFCS`).
///
/// Params:
///   state = Emitter state.
///   setIndex = Index into `state.overloadSets`.
///   receiver = Lowered receiver `EmittedValue`.
///   accessKind = `MemberAccessKind.dot` or `MemberAccessKind.arrow`.
///   callSuffix = `(args...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///   receiverExprNode = Optional receiver CST entity for RAII destructor discharge tracking.
///
/// Returns: Call result `EmittedValue`, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_ns;
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue recv;
/// assert(!emitUfcsOverloadSetCall(state, 0, recv, creek.emit_ns.MemberAccessKind.dot, ecrs.registry.invalidEntity, 0).valid);
/// ---
creek.emit_state.EmittedValue emitUfcsOverloadSetCall(ref creek.emit_state.EmitState state, size_t setIndex, const creek.emit_state.EmittedValue receiver, creek.emit_ns.MemberAccessKind accessKind, ecrs.registry.EntityId callSuffix, size_t depth, ecrs.registry.EntityId receiverExprNode = ecrs.registry.invalidEntity) @trusted {
	if (setIndex >= fp.dynarray.size(state.overloadSets) || callSuffix == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, callSuffix, argNodes, 0);
	const argSlice = fp.dynarray.slice(argNodes);

	fp.dynarray.DynamicArray!ArgRankInfo argInfo;
	scope(exit) fp.dynarray.free(argInfo);
	if (!collectArgTypesForRanking(state, argSlice, argInfo, null, depth + 1))
		return creek.emit_state.EmittedValue.init;

	size_t winnerIndex = fp.pointer.notFound;
	if (!selectBestOverload(state, setIndex, &receiver, accessKind, fp.dynarray.slice(argInfo), winnerIndex))
		return creek.emit_state.EmittedValue.init;
	return invokeWinningMember(state, setIndex, winnerIndex, &receiver, accessKind, argSlice, depth + 1, receiverExprNode);
}

/// Invokes an overload set with an already-projected `using` receiver and remaining argument CST nodes (`CK-UsingField`).
///
/// Params:
///   state = Emitter state.
///   setIndex = Index into `state.overloadSets`.
///   receiver = Projected embedded-record lvalue receiver.
///   extraArgNodes = Remaining argument CST nodes after the receiver.
///   depth = Recursion depth counter.
///
/// Returns: Emitted call result `EmittedValue`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue recv;
/// assert(!emitProjectedOverloadSetCall(state, 0, recv, null, 0).valid);
/// ---
creek.emit_state.EmittedValue emitProjectedOverloadSetCall(ref creek.emit_state.EmitState state, size_t setIndex, const creek.emit_state.EmittedValue receiver, const(ecrs.registry.EntityId)[] extraArgNodes, size_t depth) @trusted {
	if (setIndex >= fp.dynarray.size(state.overloadSets) || !receiver.valid || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	fp.dynarray.DynamicArray!ArgRankInfo argInfo;
	scope(exit) fp.dynarray.free(argInfo);
	if (!collectArgTypesForRanking(state, extraArgNodes, argInfo, null, depth + 1))
		return creek.emit_state.EmittedValue.init;
	ubyte quals = 0;
	if (receiver.isConst) quals |= cast(ubyte) creek.types.PointerQualifiers.const_;
	if (receiver.isVolatile) quals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
	if (receiver.isAtomic) quals |= cast(ubyte) creek.types.PointerQualifiers.atomic_;
	immutable ptrRecv = creek.emit_state.EmittedValue(receiver.doirName, creek.types.makePointer(*state.types, receiver.typeId, cast(creek.types.PointerQualifiers) quals), false, false, true);
	size_t winnerIndex = fp.pointer.notFound;
	if (!selectBestOverload(state, setIndex, &ptrRecv, creek.emit_ns.MemberAccessKind.arrow, fp.dynarray.slice(argInfo), winnerIndex))
		return creek.emit_state.EmittedValue.init;
	return invokeWinningMember(state, setIndex, winnerIndex, &ptrRecv, creek.emit_ns.MemberAccessKind.arrow, extraArgNodes, depth + 1, ecrs.registry.invalidEntity);
}

/// Infers the return `TypeId` of a call `set(args...)` or UFCS call `recv.set(args...)` targeting `state.overloadSets[setIndex]` without emitting IR.
///
/// Params:
///   state = Emitter state.
///   setIndex = Index into `state.overloadSets`.
///   receiverType = Optional pointer to receiver `TypeId` for UFCS calls (null for direct calls).
///   accessKind = `MemberAccessKind.dot` or `MemberAccessKind.arrow` when `receiverType` is non-null.
///   callSuffix = `(args...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Inferred return `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_ns;
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(inferOverloadSetCallType(state, 0, null, creek.emit_ns.MemberAccessKind.dot, ecrs.registry.invalidEntity, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferOverloadSetCallType(ref creek.emit_state.EmitState state, size_t setIndex, const(creek.types.TypeId)* receiverType, creek.emit_ns.MemberAccessKind accessKind, ecrs.registry.EntityId callSuffix, size_t depth) @trusted {
	if (setIndex >= fp.dynarray.size(state.overloadSets) || callSuffix == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, callSuffix, argNodes, 0);
	const argSlice = fp.dynarray.slice(argNodes);

	fp.dynarray.DynamicArray!ArgRankInfo argInfo;
	scope(exit) fp.dynarray.free(argInfo);
	if (!collectArgTypesForRanking(state, argSlice, argInfo, null, depth + 1))
		return creek.types.invalidType;

	creek.emit_state.EmittedValue synthRecv;
	const(creek.emit_state.EmittedValue)* recvPtr = null;
	if (receiverType !is null) {
		synthRecv.typeId = *receiverType;
		synthRecv.isLvalue = true;
		synthRecv.valid = true;
		recvPtr = &synthRecv;
	}
	immutable savedFailed = state.failed;
	size_t winnerIndex = fp.pointer.notFound;
	immutable ok = selectBestOverload(state, setIndex, recvPtr, accessKind, fp.dynarray.slice(argInfo), winnerIndex);
	if (!ok) {
		if (!savedFailed) {
			fp.string.free(state.errorMessage);
			state.failed = false;
		}
		return creek.types.invalidType;
	}
	const winner = &state.overloadSets[setIndex].members[winnerIndex];
	const(creek.types.TypeId)* effRecvType = receiverType;
	if (effRecvType is null && winner.hasBoundReceiver)
		effRecvType = &winner.boundReceiverType;
	if (winner.kind == creek.emit_state.SymbolKind.templateFunction)
		return creek.emit_comptime.inferTemplateFunctionCallType(state, *winner, effRecvType, callSuffix, depth + 1, accessKind);
	if (creek.types.isParameterizedFunction(*state.types, winner.typeId)) {
		if (effRecvType !is null)
			return creek.emit_cxx.unwrapCxxRefReturnType(*state.types, inferParamMemberReturn(state, winner.typeId, *effRecvType, accessKind == creek.emit_ns.MemberAccessKind.arrow, argSlice, depth + 1));
		return creek.emit_cxx.unwrapCxxRefReturnType(*state.types, creek.emit_comptime.inferParameterizedCallType(state, winner.typeId, callSuffix, depth + 1, winner.defaultSetIndex));
	}
	return creek.emit_cxx.unwrapCxxRefReturnType(*state.types, creek.types.typeOf(*state.types, winner.typeId).inner);
}

/// Infers the return `TypeId` of an inline call `creek::overload_set(f1, f2)(args...)` without emitting IR.
///
/// Params:
///   state = Emitter state.
///   setSuffix = `(f1, f2, ...)` CST node.
///   callSuffix = `(args...)` CST node.
///   depth = Recursion depth counter.
///
/// Returns: Inferred return `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(inferInlineOverloadSetCallType(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferInlineOverloadSetCallType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId setSuffix, ecrs.registry.EntityId callSuffix, size_t depth) @trusted {
	if (setSuffix == ecrs.registry.invalidEntity || callSuffix == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) memberNodes;
	scope(exit) fp.dynarray.free(memberNodes);
	collectArgNodes(state, setSuffix, memberNodes, 0);

	creek.emit_state.OverloadSetEntry tempSet;
	tempSet.isExplicit = true;
	scope(exit) {
		foreach (ref mem; fp.dynarray.slice(tempSet.members))
			creek.emit_state.freeSymbolEntry(mem);
		fp.dynarray.free(tempSet.members);
	}
	foreach (node; fp.dynarray.slice(memberNodes)) {
		const sym = creek.emit_state.lookupSymbol(state, creek.emit_types.extractIdentifierText(state, node));
		if (sym !is null && (sym.kind == creek.emit_state.SymbolKind.overloadSet || sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.templateFunction)) {
			if (!collectMembersForInference(state, *sym, tempSet.members)) return creek.types.invalidType;
			continue;
		}
		immutable recType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, node, depth + 1));
		if (!collectCallableRecordMembersForInference(state, recType, tempSet.members))
			return creek.types.invalidType;
	}
	immutable tempIdx = fp.dynarray.size(state.overloadSets);
	if (!fp.dynarray.pushBack(state.overloadSets, tempSet)) return creek.types.invalidType;
	tempSet = creek.emit_state.OverloadSetEntry.init;
	scope(exit) {
		auto popped = &state.overloadSets[tempIdx];
		foreach (ref mem; fp.dynarray.slice(popped.members))
			creek.emit_state.freeSymbolEntry(mem);
		fp.dynarray.free(popped.members);
		fp.dynarray.swapRemove(state.overloadSets, tempIdx);
	}
	return inferOverloadSetCallType(state, tempIdx, null, creek.emit_ns.MemberAccessKind.dot, callSuffix, depth + 1);
}


// --- internal helpers: signature & scope lookup ------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, structural parameter type equivalence for overload identity
private bool sameParamTypeShape(ref const creek.types.TypeTable types, creek.types.TypeId firstType, creek.types.TypeId secondType, size_t depth) {
	if (firstType == secondType) return true;
	if (depth >= creek.emit_state.maxEmitDepth || firstType == creek.types.invalidType || secondType == creek.types.invalidType)
		return false;
	const firstInfo = &creek.types.typeOf(types, firstType);
	const secondInfo = &creek.types.typeOf(types, secondType);
	if (firstInfo.kind != secondInfo.kind) return false;
	if (firstInfo.kind == creek.types.TypeKind.typeParam) return true;
	if (firstInfo.kind == creek.types.TypeKind.pointer)
		return firstInfo.pointerQuals == secondInfo.pointerQuals && firstInfo.refKind == secondInfo.refKind && sameParamTypeShape(types, firstInfo.inner, secondInfo.inner, depth + 1);
	if (firstInfo.kind == creek.types.TypeKind.array)
		return firstInfo.arraySize == secondInfo.arraySize && firstInfo.arrayConstElements == secondInfo.arrayConstElements && sameParamTypeShape(types, firstInfo.inner, secondInfo.inner, depth + 1);
	return false;
}

private creek.emit_state.SymbolEntry* findSymbolInActiveScope(ref creek.emit_state.EmitState state, const(char)[] name) {
	if (creek.emit_state.isNamespaceDeclScope(state)) {
		if (state.currentNamespace >= fp.dynarray.size(state.namespaces)) return null;
		auto list = &state.namespaces[state.currentNamespace].symbols;
		foreach (index, ref item; fp.dynarray.slice(*list))
			if (fp.string.slice(item.name) == name) return &(*list)[index];
		return null;
	}
	immutable depth = fp.dynarray.size(state.scopes);
	if (depth == 0) return null;
	auto frame = &state.scopes[depth - 1];
	foreach (index, ref item; fp.dynarray.slice(frame.symbols))
		if (fp.string.slice(item.name) == name) return &frame.symbols[index];
	return null;
}

private bool sameCandidateSignature(ref const creek.types.TypeTable types, creek.types.TypeId firstFn, creek.types.TypeId secondFn, bool matchReturn) {
	if (!sameOverloadSignature(types, firstFn, secondFn)) return false;
	if (!matchReturn) return true;
	return sameParamTypeShape(types, creek.types.typeOf(types, firstFn).inner, creek.types.typeOf(types, secondFn).inner, 0);
}

private creek.emit_state.SymbolEntry* findMatchingSignatureMember(ref creek.emit_state.EmitState state, creek.emit_state.SymbolEntry* existing, creek.types.TypeId fnType, bool matchReturn, ref size_t matchIndexOut) {
	matchIndexOut = fp.pointer.notFound;
	if (existing.kind == creek.emit_state.SymbolKind.overloadSet) {
		if (existing.overloadSetIndex >= fp.dynarray.size(state.overloadSets)) return null;
		auto ovSet = &state.overloadSets[existing.overloadSetIndex];
		foreach (index, ref member; fp.dynarray.slice(ovSet.members)) {
			if (sameCandidateSignature(*state.types, member.typeId, fnType, matchReturn)) {
				matchIndexOut = index;
				return &ovSet.members[index];
			}
		}
		return null;
	}
	if (sameCandidateSignature(*state.types, existing.typeId, fnType, matchReturn)) {
		matchIndexOut = 0;
		return existing;
	}
	return null;
}

private bool handleMatchingSignature(ref creek.emit_state.EmitState state, creek.emit_state.SymbolEntry* existing, creek.emit_state.SymbolEntry* matched, size_t matchIndex, OverloadRegisterKind regKind, ref OverloadSlotPlan planOut) {
	if ((regKind == OverloadRegisterKind.definition || regKind == OverloadRegisterKind.templateDef) && matched.isDefined)
		return creek.emit_state.failEmit(state, "duplicate function definition with identical signature");
	if (regKind == OverloadRegisterKind.prototype || regKind == OverloadRegisterKind.predeclare) {
		planOut.handled = true;
		planOut.isDuplicateMerge = true;
		return true;
	}
	planOut.isDuplicateMerge = true;
	planOut.isOverloaded = existing.kind == creek.emit_state.SymbolKind.overloadSet;
	planOut.overloadSetIndex = existing.overloadSetIndex;
	planOut.memberIndex = matchIndex;
	const chosenRoot = fp.string.size(matched.rootDoirName) > 0
		? fp.string.slice(matched.rootDoirName)
		: fp.string.slice(matched.doirName);
	if (chosenRoot.length > 0 && !fp.string.contains(chosenRoot, ".")) {
		const copy = fp.string.clone(chosenRoot);
		if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning predeclared DOIR name");
		planOut.assignedRootName = cast(fp.string.String) copy.get;
	}
	return true;
}

private bool overloadSetHasUnmangled(ref const creek.emit_state.EmitState state, size_t setIndex) {
	if (setIndex >= fp.dynarray.size(state.overloadSets)) return false;
	foreach (ref member; fp.dynarray.slice(state.overloadSets[setIndex].members))
		if (member.isUnmangled) return true;
	return false;
}


// --- internal helpers: retroactive promotion to DOIR `TF-Overload` -----------

private bool promoteSymbolToOverloadSet(ref creek.emit_state.EmitState state, creek.emit_state.SymbolEntry* existing, const(char)[] nameSlice) @trusted {
	creek.emit_state.OverloadSetEntry ovEntry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory creating overload set");
	ovEntry.name = cast(fp.string.String) nameCopy.get;
	ovEntry.ownerNamespace = state.currentNamespace;
	ovEntry.ownerBlock = state.rootBlock.block;
	ovEntry.isExplicit = false;

	creek.emit_state.SymbolEntry firstMember;
	if (!creek.emit_state.cloneSymbolEntry(*existing, firstMember)) {
		fp.string.free(ovEntry.name);
		return creek.emit_state.failEmit(state, "out of memory cloning initial overload member");
	}

	bool promotedOk = false;
	if (state.currentNamespace == 0)
		promotedOk = promoteGlobalFirstMember(state, ovEntry, firstMember, nameSlice);
	else
		promotedOk = promoteNamespacedFirstMember(state, ovEntry, firstMember, nameSlice);
	if (!promotedOk) {
		creek.emit_state.freeSymbolEntry(firstMember);
		fp.string.free(ovEntry.name);
		fp.string.free(ovEntry.doirName);
		return false;
	}

	if (!fp.dynarray.pushBack(ovEntry.members, firstMember)) {
		creek.emit_state.freeSymbolEntry(firstMember);
		fp.string.free(ovEntry.name);
		fp.string.free(ovEntry.doirName);
		return creek.emit_state.failEmit(state, "out of memory storing initial overload member");
	}
	immutable setIndex = fp.dynarray.size(state.overloadSets);
	if (!fp.dynarray.pushBack(state.overloadSets, ovEntry)) {
		foreach (ref mem; fp.dynarray.slice(ovEntry.members)) creek.emit_state.freeSymbolEntry(mem);
		fp.dynarray.free(ovEntry.members);
		fp.string.free(ovEntry.name);
		fp.string.free(ovEntry.doirName);
		return creek.emit_state.failEmit(state, "out of memory registering overload set");
	}

	auto slot = findSymbolInActiveScope(state, nameSlice);
	if (slot is null) return false;
	slot.kind = creek.emit_state.SymbolKind.overloadSet;
	slot.overloadSetIndex = setIndex;
	slot.isDefined = true;
	slot.doirMaterialized = true;
	fp.string.free(slot.doirName);
	const setDoirCopy = fp.string.clone(fp.string.slice(state.overloadSets[setIndex].doirName));
	if (setDoirCopy.isNull) return creek.emit_state.failEmit(state, "out of memory updating overload set symbol");
	slot.doirName = cast(fp.string.String) setDoirCopy.get;
	return true;
}

private bool promoteGlobalFirstMember(ref creek.emit_state.EmitState state, ref creek.emit_state.OverloadSetEntry ovEntry, ref creek.emit_state.SymbolEntry firstMember, const(char)[] nameSlice) @trusted {
	doir.core.strings.StringId setNameId = doir.core.strings.refused;
	const(char)[] doirSetText = nameSlice;
	if (creek.emit_operator.isOperatorName(nameSlice) || state.isCreekModule) {
		setNameId = creek.emit_state.freshName(state, "_c_ovs_");
		doirSetText = doir.core.strings.text(*state.strings, setNameId);
	} else {
		setNameId = doir.core.strings.intern(*state.strings, nameSlice);
	}
	const doirCopy = fp.string.clone(doirSetText);
	if (doirCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning global overload set name");
	ovEntry.doirName = cast(fp.string.String) doirCopy.get;

	if (firstMember.kind == creek.emit_state.SymbolKind.functionDecl) {
		immutable freshRoot = creek.emit_state.freshName(state, "_c_ov_");
		const freshText = doir.core.strings.text(*state.strings, freshRoot);
		if (!replaceString(firstMember.rootDoirName, freshText) || !replaceString(firstMember.doirName, freshText))
			return creek.emit_state.failEmit(state, "out of memory renaming initial global overload");

		if (firstMember.doirDefEntity != ecrs.registry.invalidEntity) {
			if (!ecrs.context.setComponent!(doir.core.components.ast.Name)(*state.store, firstMember.doirDefEntity, doir.core.components.ast.Name(freshRoot)))
				return creek.emit_state.failEmit(state, "out of memory renaming DOIR function entity");
			if (!retroactivelyMangleGlobalMember(state, firstMember, freshRoot, nameSlice))
				return false;
			immutable setEnt = emitCreateOverloadSetDoir(state, state.rootBlock, setNameId, shouldExportRootOverload(state));
			if (setEnt == ecrs.registry.invalidEntity) return false;
			ovEntry.doirSetEntity = setEnt;
			immutable addEnt = emitAddOverloadDoirEntity(state, state.rootBlock, setNameId, freshRoot);
			if (addEnt == ecrs.registry.invalidEntity) return false;
			slideEntitiesAfter(*state.store, state.rootBlock.block, firstMember.doirDefEntity, setEnt, addEnt);
			return true;
		}
	}
	immutable setEnt = emitCreateOverloadSetDoir(state, state.rootBlock, setNameId, shouldExportRootOverload(state));
	if (setEnt == ecrs.registry.invalidEntity) return false;
	ovEntry.doirSetEntity = setEnt;
	return true;
}

private bool promoteNamespacedFirstMember(ref creek.emit_state.EmitState state, ref creek.emit_state.OverloadSetEntry ovEntry, ref creek.emit_state.SymbolEntry firstMember, const(char)[] nameSlice) @trusted {
	immutable setId = creek.emit_state.freshName(state, "_c_ovs_");
	const setText = doir.core.strings.text(*state.strings, setId);
	const setCopy = fp.string.clone(setText);
	if (setCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning namespaced overload set name");
	ovEntry.doirName = cast(fp.string.String) setCopy.get;

	immutable setEnt = emitCreateOverloadSetDoir(state, state.rootBlock, setId, shouldExportRootOverload(state));
	if (setEnt == ecrs.registry.invalidEntity) return false;
	ovEntry.doirSetEntity = setEnt;

	if (firstMember.doirAliasEntity != ecrs.registry.invalidEntity) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.LookupAlias)(*state.store, firstMember.doirAliasEntity, doir.core.components.ast.LookupAlias(setId)))
			return creek.emit_state.failEmit(state, "out of memory updating namespace overload alias");
	} else if (state.currentNamespace < fp.dynarray.size(state.namespaces)
		&& state.namespaces[state.currentNamespace].doirBlock != ecrs.registry.invalidEntity) {
		auto nsBlk = doir.core.builders.BlockBuilder(state.store, state.namespaces[state.currentNamespace].doirBlock);
		const safeLeaf = creek.emit_operator.sanitizeDoirOperatorLeaf(nameSlice);
		immutable aliasEnt = doir.core.builders.pushAlias(nsBlk, doir.core.strings.intern(*state.strings, safeLeaf), setId);
		if (aliasEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, aliasEnt, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory exposing namespace overload set alias");
	}

	if (firstMember.kind == creek.emit_state.SymbolKind.functionDecl) {
		if (fp.string.size(firstMember.rootDoirName) == 0) {
			immutable freshRoot = creek.emit_state.freshName(state, "_c_nsf_");
			if (!replaceString(firstMember.rootDoirName, doir.core.strings.text(*state.strings, freshRoot)))
				return creek.emit_state.failEmit(state, "out of memory naming first namespace overload");
		}
		if (!replaceString(firstMember.doirName, fp.string.slice(firstMember.rootDoirName)))
			return creek.emit_state.failEmit(state, "out of memory updating first namespace overload name");
		if (firstMember.isDefined && firstMember.doirDefEntity != ecrs.registry.invalidEntity) {
			immutable rootId = doir.core.strings.intern(*state.strings, fp.string.slice(firstMember.rootDoirName));
			immutable addEnt = emitAddOverloadDoirEntity(state, state.rootBlock, setId, rootId);
			if (addEnt == ecrs.registry.invalidEntity) return false;
			slideEntitiesAfter(*state.store, state.rootBlock.block, firstMember.doirDefEntity, setEnt, addEnt);
		}
	}
	return true;
}

private bool retroactivelyMangleGlobalMember(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry firstMember, doir.core.strings.StringId newRootId, const(char)[] cName) @trusted {
	if (firstMember.doirSymNameEntity != ecrs.registry.invalidEntity) {
		auto inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*state.store, firstMember.doirSymNameEntity);
		if (inputs !is null && fp.dynarray.size(inputs.names) > 0) {
			auto writable = &ecrs.context.getForWriting!(doir.core.components.ast.LookupFunctionInputs)(*state.store, firstMember.doirSymNameEntity);
			writable.names[0] = newRootId;
		}
		return true;
	}
	if (firstMember.isStatic || creek.types.isParameterizedFunction(*state.types, firstMember.typeId))
		return true;
	if (creek.types.typeOf(*state.types, firstMember.typeId).fnStage == creek.types.FunctionStage.alwaysComptime)
		return true;
	immutable fnDoirType = creek.emit_cxx.ensureCxxSpecialFnDoirType(state, firstMember.typeId, firstMember.cxxSpecialKind);
	if (fnDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting function type for overload mangling");
	creek.emit_ns.DeclAttrInfo retroAttrs;
	retroAttrs.isUnmangled = firstMember.isUnmangled;
	retroAttrs.isStaticMethod = firstMember.isStaticMethod;
	ecrs.registry.EntityId symEnt = ecrs.registry.invalidEntity;
	auto mangleOpts = creek.emit_ns.CxxMangleOptions(creek.emit_ns.MangleVarMutability.mutable_, creek.emit_ns.MangleGlobalPolicy.forceMangle, &symEnt);
	mangleOpts.specialKind = firstMember.cxxSpecialKind;
	mangleOpts.isVirtual = firstMember.isCxxVirtual;
	mangleOpts.selfRefKind = firstMember.methodRefKind;
	immutable ok = creek.emit_ns.applyCxxSymbolMangling(
		state, newRootId, fnDoirType, cName, firstMember.typeId, 0,
		firstMember.methodRecordType, firstMember.methodQuals, retroAttrs,
		creek.emit_ns.MangleEntityKind.function_, mangleOpts);
	if (ok) firstMember.doirSymNameEntity = symEnt;
	return ok;
}

private bool materializeOneOverloadExtern(ref creek.emit_state.EmitState state, size_t setIndex, size_t memberIndex) @trusted {
	auto member = &state.overloadSets[setIndex].members[memberIndex];
	if (fp.string.size(member.rootDoirName) == 0) {
		immutable freshRoot = creek.emit_state.freshName(state, "_c_ovx_");
		if (!replaceString(member.rootDoirName, doir.core.strings.text(*state.strings, freshRoot)))
			return creek.emit_state.failEmit(state, "out of memory naming overload extern");
	}
	if (!replaceString(member.doirName, fp.string.slice(member.rootDoirName)))
		return creek.emit_state.failEmit(state, "out of memory updating overload extern name");
	immutable fnDoirType = creek.emit_cxx.ensureCxxSpecialFnDoirType(state, member.typeId, member.cxxSpecialKind);
	if (fnDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting overload extern type");
	immutable rootId = doir.core.strings.intern(*state.strings, fp.string.slice(member.rootDoirName));
	immutable declEnt = doir.core.builders.pushValueless(state.rootBlock, rootId, fnDoirType);
	if (declEnt == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting overload extern");
	member.doirDefEntity = declEnt;
	member.doirMaterialized = true;

	creek.emit_ns.DeclAttrInfo attrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(attrs);
	attrs.isUnmangled = member.isUnmangled;
	attrs.isStaticMethod = member.isStaticMethod;
	if (fp.string.size(member.linkName) > 0) {
		const copy = fp.string.clone(fp.string.slice(member.linkName));
		if (!copy.isNull) {
			attrs.linkName = cast(fp.string.String) copy.get;
			attrs.hasLinkName = true;
		}
	}
	auto mangleOpts = creek.emit_ns.CxxMangleOptions(creek.emit_ns.MangleVarMutability.mutable_, creek.emit_ns.MangleGlobalPolicy.forceMangle);
	mangleOpts.specialKind = member.cxxSpecialKind;
	mangleOpts.isVirtual = member.isCxxVirtual;
	mangleOpts.selfRefKind = member.methodRefKind;
	if (!creek.emit_ns.applyCxxSymbolMangling(state, rootId, fnDoirType, fp.string.slice(member.name), member.typeId, member.ownerNamespace, member.methodRecordType, member.methodQuals, attrs, creek.emit_ns.MangleEntityKind.function_, mangleOpts))
		return false;
	if (member.isCxxNoexcept && !creek.emit_cxx.emitFunctionFlagMark(state, rootId, "std.symbols.mark_no_unwind"))
		return false;
	immutable inTypeRecord = member.methodRecordType != creek.types.invalidType
		|| (member.ownerNamespace != 0 && member.ownerNamespace < fp.dynarray.size(state.namespaces)
			&& state.namespaces[member.ownerNamespace].ownerTypeId != creek.types.invalidType);
	if (inTypeRecord && !member.isStaticMethod && !creek.emit_cxx.emitFunctionFlagMark(state, rootId, "creek.cxx.mark_member"))
		return false;
	if (state.mode == creek.emit_state.EmitMode.executable && !state.freestanding && state.hasLibcHandle && member.ownerNamespace == 0 && member.isUnmangled) {
		const probeSym = fp.string.size(member.linkName) > 0 ? fp.string.slice(member.linkName) : fp.string.slice(member.name);
		immutable libId = creek.emit_state.resolveExternLibraryHandle(state, probeSym);
		immutable doir.core.strings.StringId[2] bindArgs = [libId, rootId];
		if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, fnDoirType, doir.core.strings.intern(*state.strings, "std.functions.load_from_library"), bindArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory binding overload extern");
	}
	immutable ownerBlk = state.overloadSets[setIndex].ownerBlock;
	if (ownerBlk != ecrs.registry.invalidEntity)
		return emitAddOverloadDoirCall(state, ownerBlk, fp.string.slice(state.overloadSets[setIndex].doirName), fp.string.slice(member.rootDoirName));
	return true;
}


// --- internal helpers: DOIR `TF-Overload` AST emission -----------------------

private bool shouldExportRootOverload(ref const creek.emit_state.EmitState state) {
	immutable isStandaloneMod = state.mode == creek.emit_state.EmitMode.headerModule && fp.string.size(state.modulePrefix) == 0;
	return isStandaloneMod || state.mode == creek.emit_state.EmitMode.objectFile;
}

private ecrs.registry.EntityId emitCreateOverloadSetDoir(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, doir.core.strings.StringId nameId, bool markExport) @trusted {
	immutable setTypeId = doir.core.strings.intern(*state.strings, "std.functions.overload_set");
	immutable createCallee = doir.core.strings.intern(*state.strings, "std.functions.create_overload_set");
	immutable entity = doir.core.builders.pushCall(targetBlock, nameId, setTypeId, createCallee, null);
	if (entity == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory emitting `std.functions.create_overload_set`");
		return ecrs.registry.invalidEntity;
	}
	if (markExport && !doir.core.builders.addFlags(*state.store, entity, doir.core.components.ast.Flags.Export)) {
		cast(void) creek.emit_state.failEmit(state, "out of memory marking overload set Export");
		return ecrs.registry.invalidEntity;
	}
	return entity;
}

private ecrs.registry.EntityId emitAddOverloadDoirEntity(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, doir.core.strings.StringId setId, doir.core.strings.StringId fnId) @trusted {
	immutable setTypeId = doir.core.strings.intern(*state.strings, "std.functions.overload_set");
	immutable addCallee = doir.core.strings.intern(*state.strings, "std.functions.add_overload");
	immutable doir.core.strings.StringId[2] callArgs = [setId, fnId];
	immutable entity = doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, setTypeId, addCallee, callArgs[]);
	if (entity == ecrs.registry.invalidEntity)
		cast(void) creek.emit_state.failEmit(state, "out of memory emitting `std.functions.add_overload`");
	return entity;
}

private bool emitAddOverloadDoirCall(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockEnt, const(char)[] setName, const(char)[] fnName) @trusted {
	auto targetBlock = doir.core.builders.BlockBuilder(state.store, blockEnt);
	immutable setId = doir.core.strings.intern(*state.strings, setName);
	immutable fnId = doir.core.strings.intern(*state.strings, fnName);
	return emitAddOverloadDoirEntity(state, targetBlock, setId, fnId) != ecrs.registry.invalidEntity;
}

private void slideEntitiesAfter(ref ecrs.context.Context store, ecrs.registry.EntityId blockEnt, ecrs.registry.EntityId anchorEnt, ecrs.registry.EntityId firstEnt, ecrs.registry.EntityId secondEnt) @trusted {
	const blockComp = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEnt);
	if (blockComp is null) return;
	auto writable = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, blockEnt);
	auto items = fp.dynarray.slice(writable.related);
	size_t anchorIdx = fp.pointer.notFound;
	foreach (index, ent; items) {
		if (ent == anchorEnt) {
			anchorIdx = index;
			break;
		}
	}
	if (anchorIdx == fp.pointer.notFound) return;
	// Remove `firstEnt` and `secondEnt` from wherever they sit (typically the tail) and insert them right after `anchorIdx`.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reordered;
	scope(exit) fp.dynarray.free(reordered);
	foreach (ent; items) {
		if (ent == firstEnt || ent == secondEnt) continue;
		if (!fp.dynarray.pushBack(reordered, ent)) return;
		if (ent == anchorEnt) {
			if (!fp.dynarray.pushBack(reordered, firstEnt) || !fp.dynarray.pushBack(reordered, secondEnt))
				return;
		}
	}
	if (fp.dynarray.size(reordered) != items.length) return;
	foreach (index, ent; fp.dynarray.slice(reordered))
		items[index] = ent;
}


// --- internal helpers: explicit overload sets --------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, unwrapping initializer CST to explicit overload-set constructor call
private bool unwrapExplicitOverloadCall(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref ecrs.registry.EntityId headOut, ref ecrs.registry.EntityId suffixOut, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const kids = parse.cst.childrenOf(*state.store, node);
	if (rule == rules.postfixExpression && kids.length == 2) {
		const tailText = creek.emit_types.cstTrimmedText(state, kids[1]);
		if (tailText.length > 0 && tailText[0] == '(') {
			headOut = kids[0];
			suffixOut = kids[1];
			return true;
		}
		return false;
	}
	if (kids.length == 1)
		return unwrapExplicitOverloadCall(state, kids[0], headOut, suffixOut, depth + 1);
	return false;
}

private bool createExplicitOverloadSetEntity(ref creek.emit_state.EmitState state, const(char)[] varName, ref size_t setIndexOut) @trusted {
	creek.emit_state.OverloadSetEntry ovEntry;
	ovEntry.isExplicit = true;
	ovEntry.ownerNamespace = state.inFunction ? 0 : state.currentNamespace;
	if (varName.length > 0) {
		const nameCopy = fp.string.clone(varName);
		if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning overload set name");
		ovEntry.name = cast(fp.string.String) nameCopy.get;
	}

	auto emitBlock = state.inFunction ? state.activeBlock : state.rootBlock;
	ovEntry.ownerBlock = emitBlock.block;
	immutable useDirectName = !state.inFunction && state.currentNamespace == 0 && varName.length > 0 && !state.isCreekModule;
	immutable setDoirId = useDirectName
		? doir.core.strings.intern(*state.strings, varName)
		: creek.emit_state.freshName(state, "_c_ovs_");
	const setDoirCopy = fp.string.clone(doir.core.strings.text(*state.strings, setDoirId));
	if (setDoirCopy.isNull) {
		fp.string.free(ovEntry.name);
		return creek.emit_state.failEmit(state, "out of memory cloning overload set DOIR name");
	}
	ovEntry.doirName = cast(fp.string.String) setDoirCopy.get;

	immutable markExport = !state.inFunction && state.currentNamespace == 0 && varName.length > 0 && shouldExportRootOverload(state);
	immutable setEnt = emitCreateOverloadSetDoir(state, emitBlock, setDoirId, markExport);
	if (setEnt == ecrs.registry.invalidEntity) {
		fp.string.free(ovEntry.name);
		fp.string.free(ovEntry.doirName);
		return false;
	}
	ovEntry.doirSetEntity = setEnt;

	if (!state.inFunction && state.currentNamespace != 0 && varName.length > 0
		&& state.namespaces[state.currentNamespace].doirBlock != ecrs.registry.invalidEntity) {
		auto nsBlk = doir.core.builders.BlockBuilder(state.store, state.namespaces[state.currentNamespace].doirBlock);
		immutable aliasEnt = doir.core.builders.pushAlias(nsBlk, doir.core.strings.intern(*state.strings, varName), setDoirId);
		if (aliasEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, aliasEnt, doir.core.components.ast.Flags.Export)) {
			fp.string.free(ovEntry.name);
			fp.string.free(ovEntry.doirName);
			return creek.emit_state.failEmit(state, "out of memory aliasing explicit overload set in namespace");
		}
	}

	setIndexOut = fp.dynarray.size(state.overloadSets);
	if (!fp.dynarray.pushBack(state.overloadSets, ovEntry)) {
		fp.string.free(ovEntry.name);
		fp.string.free(ovEntry.doirName);
		return creek.emit_state.failEmit(state, "out of memory storing explicit overload set");
	}
	return true;
}

private bool appendExplicitMemberFromNode(ref creek.emit_state.EmitState state, size_t setIndex, ecrs.registry.EntityId argNode) @trusted {
	const targetName = creek.emit_types.extractIdentifierText(state, argNode);
	auto targetSym = targetName.length > 0 ? creek.emit_state.lookupSymbol(state, targetName) : null;
	if (targetSym is null || (targetSym.kind != creek.emit_state.SymbolKind.overloadSet
		&& targetSym.kind != creek.emit_state.SymbolKind.functionDecl
		&& targetSym.kind != creek.emit_state.SymbolKind.templateFunction)) {
		return appendCallableObjectToExplicitSet(state, setIndex, argNode);
	}
	if (targetSym.kind == creek.emit_state.SymbolKind.overloadSet) {
		immutable srcIdx = targetSym.overloadSetIndex;
		if (srcIdx == setIndex)
			return creek.emit_state.failEmit(state, "cannot add an overload set to itself");
		if (srcIdx >= fp.dynarray.size(state.overloadSets)) return false;
		immutable count = fp.dynarray.size(state.overloadSets[srcIdx].members);
		foreach (index; 0 .. count) {
			creek.emit_state.SymbolEntry cloned;
			if (!creek.emit_state.cloneSymbolEntry(state.overloadSets[srcIdx].members[index], cloned))
				return creek.emit_state.failEmit(state, "out of memory flattening overload set member");
			if (!appendClonedMemberToExplicitSet(state, setIndex, cloned)) return false;
		}
		return true;
	}
	if (targetSym.kind == creek.emit_state.SymbolKind.functionDecl && !creek.emit_state.materializeExternSymbol(state, *targetSym))
		return false;
	creek.emit_state.SymbolEntry cloned;
	if (!creek.emit_state.cloneSymbolEntry(*targetSym, cloned))
		return creek.emit_state.failEmit(state, "out of memory cloning function for overload set");
	return appendClonedMemberToExplicitSet(state, setIndex, cloned);
}

private bool appendCallableObjectToExplicitSet(ref creek.emit_state.EmitState state, size_t setIndex, ecrs.registry.EntityId argNode) @trusted {
	immutable rawVal = creek.emit_expr.emitExpression(state, argNode, 1);
	if (!rawVal.valid) return false;
	if (creek.types.typeOf(*state.types, rawVal.typeId).kind != creek.types.TypeKind.record)
		return creek.emit_state.failEmit(state, "`creek::overload_set` expects functions, lambdas, or callable structs");
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, rawVal.typeId);
	if (typeNs == 0 || typeNs >= fp.dynarray.size(state.namespaces))
		return creek.emit_state.failEmit(state, "struct passed to `creek::overload_set` defines no `operator()`");

	doir.core.strings.StringId recvAddr = doir.core.strings.unnamed;
	if (rawVal.isLvalue) {
		recvAddr = rawVal.doirName;
	} else if (state.inFunction) {
		immutable recDoir = creek.types.ensureDoirType(*state.types, rawVal.typeId, state.typesBlock, *state.strings);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, rawVal.typeId), state.typesBlock, *state.strings);
		recvAddr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", recDoir);
		if (recvAddr == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", recvAddr, rawVal.doirName) == doir.core.strings.refused)
			return creek.emit_state.failEmit(state, "out of memory materializing closure in `creek::overload_set`");
	} else if (!creek.types.typeOf(*state.types, rawVal.typeId).lambdaCaptureless) {
		return creek.emit_state.failEmit(state, "file-scope `creek::overload_set` only supports functions or captureless lambdas");
	}

	bool foundAny = false;
	foreach (ref sym; fp.dynarray.slice(state.namespaces[typeNs].symbols)) {
		if (fp.string.slice(sym.name) != "operator()") continue;
		if (sym.kind == creek.emit_state.SymbolKind.overloadSet && sym.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
			immutable count = fp.dynarray.size(state.overloadSets[sym.overloadSetIndex].members);
			foreach (index; 0 .. count) {
				if (!appendBoundCallableMember(state, setIndex, state.overloadSets[sym.overloadSetIndex].members[index], recvAddr, rawVal.typeId, rawVal.isConst))
					return false;
				foundAny = true;
			}
		} else if (sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.templateFunction) {
			if (!appendBoundCallableMember(state, setIndex, sym, recvAddr, rawVal.typeId, rawVal.isConst))
				return false;
			foundAny = true;
		}
	}
	if (!foundAny)
		return creek.emit_state.failEmit(state, "struct passed to `creek::overload_set` defines no `operator()`");
	return true;
}

private bool appendBoundCallableMember(ref creek.emit_state.EmitState state, size_t setIndex, ref const creek.emit_state.SymbolEntry opSym, doir.core.strings.StringId recvAddr, creek.types.TypeId recvType, bool recvConst) @trusted {
	creek.emit_state.SymbolEntry cloned;
	if (!creek.emit_state.cloneSymbolEntry(opSym, cloned))
		return creek.emit_state.failEmit(state, "out of memory cloning callable `operator()` for overload set");
	cloned.hasBoundReceiver = true;
	cloned.boundReceiverName = recvAddr;
	cloned.boundReceiverType = recvType;
	cloned.boundReceiverConst = recvConst;
	if (!fp.dynarray.pushBack(state.overloadSets[setIndex].members, cloned)) {
		creek.emit_state.freeSymbolEntry(cloned);
		return creek.emit_state.failEmit(state, "out of memory appending callable member to overload set");
	}
	return true;
}

private bool collectCallableRecordMembersForInference(ref const creek.emit_state.EmitState state, creek.types.TypeId recType, ref fp.dynarray.DynamicArray!(creek.emit_state.SymbolEntry) output) {
	if (recType == creek.types.invalidType || creek.types.typeOf(*state.types, recType).kind != creek.types.TypeKind.record)
		return false;
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, recType);
	if (typeNs == 0 || typeNs >= fp.dynarray.size(state.namespaces)) return false;
	bool found = false;
	foreach (ref sym; fp.dynarray.slice(state.namespaces[typeNs].symbols)) {
		if (fp.string.slice(sym.name) != "operator()") continue;
		if (sym.kind == creek.emit_state.SymbolKind.overloadSet && sym.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
			foreach (ref mem; fp.dynarray.slice(state.overloadSets[sym.overloadSetIndex].members)) {
				creek.emit_state.SymbolEntry cloned;
				if (!creek.emit_state.cloneSymbolEntry(mem, cloned)) return false;
				cloned.hasBoundReceiver = true;
				cloned.boundReceiverType = recType;
				if (!fp.dynarray.pushBack(output, cloned)) { creek.emit_state.freeSymbolEntry(cloned); return false; }
				found = true;
			}
		} else if (sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.templateFunction) {
			creek.emit_state.SymbolEntry cloned;
			if (!creek.emit_state.cloneSymbolEntry(sym, cloned)) return false;
			cloned.hasBoundReceiver = true;
			cloned.boundReceiverType = recType;
			if (!fp.dynarray.pushBack(output, cloned)) { creek.emit_state.freeSymbolEntry(cloned); return false; }
			found = true;
		}
	}
	return found;
}

private bool appendClonedMemberToExplicitSet(ref creek.emit_state.EmitState state, size_t setIndex, ref creek.emit_state.SymbolEntry cloned) @trusted {
	auto ovSet = &state.overloadSets[setIndex];
	if (!fp.dynarray.pushBack(ovSet.members, cloned)) {
		creek.emit_state.freeSymbolEntry(cloned);
		return creek.emit_state.failEmit(state, "out of memory adding member to overload set");
	}
	const stored = &ovSet.members[fp.dynarray.size(ovSet.members) - 1];
	if (stored.kind == creek.emit_state.SymbolKind.functionDecl) {
		const fnRef = fp.string.size(stored.rootDoirName) > 0
			? fp.string.slice(stored.rootDoirName)
			: fp.string.slice(stored.doirName);
		immutable targetBlk = state.inFunction ? state.activeBlock.block : ovSet.ownerBlock;
		if (fnRef.length > 0 && targetBlk != ecrs.registry.invalidEntity)
			return emitAddOverloadDoirCall(state, targetBlk, fp.string.slice(ovSet.doirName), fnRef);
	}
	return true;
}

private bool bindOverloadSetSymbol(ref creek.emit_state.EmitState state, const(char)[] varName, size_t setIndex) {
	creek.emit_state.SymbolEntry sym;
	const nameCopy = fp.string.clone(varName);
	const doirCopy = fp.string.clone(fp.string.slice(state.overloadSets[setIndex].doirName));
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering explicit overload set symbol");
	}
	sym.name = cast(fp.string.String) nameCopy.get;
	sym.doirName = cast(fp.string.String) doirCopy.get;
	sym.kind = creek.emit_state.SymbolKind.overloadSet;
	sym.ownerNamespace = state.inFunction ? 0 : state.currentNamespace;
	sym.overloadSetIndex = setIndex;
	sym.isDefined = true;
	sym.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, sym) !is null;
}

private bool collectMembersForInference(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym, ref fp.dynarray.DynamicArray!(creek.emit_state.SymbolEntry) output) {
	if (sym.kind == creek.emit_state.SymbolKind.overloadSet) {
		if (sym.overloadSetIndex >= fp.dynarray.size(state.overloadSets)) return false;
		foreach (ref mem; fp.dynarray.slice(state.overloadSets[sym.overloadSetIndex].members)) {
			creek.emit_state.SymbolEntry cloned;
			if (!creek.emit_state.cloneSymbolEntry(mem, cloned) || !fp.dynarray.pushBack(output, cloned)) {
				creek.emit_state.freeSymbolEntry(cloned);
				return false;
			}
		}
		return true;
	}
	if (sym.kind != creek.emit_state.SymbolKind.functionDecl && sym.kind != creek.emit_state.SymbolKind.templateFunction)
		return false;
	creek.emit_state.SymbolEntry cloned;
	if (!creek.emit_state.cloneSymbolEntry(sym, cloned) || !fp.dynarray.pushBack(output, cloned)) {
		creek.emit_state.freeSymbolEntry(cloned);
		return false;
	}
	return true;
}


// --- internal helpers: candidate ranking & dispatch --------------------------

/// Overload candidate match-quality tier ordered from best (`exact`) to non-viable (`incompatible`).
package enum MatchTier : ubyte {
	exact = 0,
	qualWidening = 1,
	numericConv = 2,
	genericStructured = 3,
	generic_ = 4,
	incompatible = 5,
}

/// Optional call-site argument flags passed to `scoreOneArgument`.
package struct ScoreArgFlags {
	bool isStrLit = false;
	bool cannotBindMutableRef = false;
	bool isVla = false;
}

/// Candidate rank sequence and tie-breaker flags passed to `isStrictlyBetterRankSequence`.
package struct RankSeqSpec {
	const(MatchTier)[] ranks;
	bool isGeneric = false;
	bool isVariadic = false;
}

private struct CandidateScore {
	size_t memberIndex = 0;
	fp.dynarray.DynamicArray!MatchTier ranks;
	bool isGeneric = false;
	bool isVariadic = false;
	bool viable = false;
}

private struct ArgRankInfo {
	creek.types.TypeId typeId = creek.types.invalidType;
	creek.types.TypeId rawTypeId = creek.types.invalidType;
	bool isStrLit = false;
	bool cannotBindMutableRef = false;
	bool isVla = false;
	bool isTypeArg = false;
}

private bool isNonMutableRefArg(ref creek.emit_state.EmitState state, const(char)[] raw) {
	if (raw.length == 0) return true;
	if ((raw[0] >= '0' && raw[0] <= '9') || raw[0] == '\'' || raw[0] == '"') return true;
	if (const sym = creek.emit_state.lookupSymbol(state, raw)) {
		if (sym.kind == creek.emit_state.SymbolKind.localSlot || sym.kind == creek.emit_state.SymbolKind.globalSlot || sym.kind == creek.emit_state.SymbolKind.externGlobal)
			return sym.isConst;
		return true;
	}
	return false;
}

private bool collectArgTypesForRanking(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, ref fp.dynarray.DynamicArray!ArgRankInfo infoOut, bool* hasTypeParamOut, size_t depth) @trusted {
	foreach (argNode; argNodes) {
		const raw = creek.emit_types.cstTrimmedText(state, argNode);
		immutable isStrLit = raw.length >= 2 && raw[0] == '"' && raw[$ - 1] == '"';
		immutable isTypeArg = creek.emit_comptime.isTypeExpressionArg(state, argNode);
		immutable rawInferred = isTypeArg
			? creek.types.builtinType(*state.types, creek.types.TypeKind.type_)
			: creek.emit_types.inferExpressionType(state, argNode, depth);
		immutable inferred = isTypeArg ? rawInferred : creek.emit_types.decayType(*state.types, rawInferred);
		if (hasTypeParamOut !is null && inferred != creek.types.invalidType && creek.types.typeOf(*state.types, inferred).kind == creek.types.TypeKind.typeParam)
			*hasTypeParamOut = true;
		const vlaSym = raw.length > 0 ? creek.emit_state.lookupSymbol(state, raw) : null;
		immutable isVla = vlaSym !is null && vlaSym.isVla;
		immutable entry = ArgRankInfo(inferred, rawInferred, isStrLit, isNonMutableRefArg(state, raw), isVla, isTypeArg);
		if (!fp.dynarray.pushBack(infoOut, entry))
			return creek.emit_state.failEmit(state, "out of memory collecting overload call argument types");
	}
	return true;
}

private bool selectBestOverload(ref creek.emit_state.EmitState state, size_t setIndex, const(creek.emit_state.EmittedValue)* receiver, creek.emit_ns.MemberAccessKind accessKind, const(ArgRankInfo)[] argInfo, ref size_t winnerOut) @trusted {
	const members = fp.dynarray.slice(state.overloadSets[setIndex].members);
	fp.dynarray.DynamicArray!CandidateScore scores;
	scope(exit) {
		foreach (ref sc; fp.dynarray.slice(scores)) fp.dynarray.free(sc.ranks);
		fp.dynarray.free(scores);
	}
	foreach (index; 0 .. members.length) {
		CandidateScore scored = scoreCandidate(state, index, members[index], receiver, accessKind, argInfo);
		if (!scored.viable) {
			fp.dynarray.free(scored.ranks);
			continue;
		}
		if (!fp.dynarray.pushBack(scores, scored)) {
			fp.dynarray.free(scored.ranks);
			return creek.emit_state.failEmit(state, "out of memory ranking overload candidates");
		}
	}
	const viableList = fp.dynarray.slice(scores);
	if (viableList.length == 0)
		return failNoMatchingOverload(state, members, receiver, accessKind, argInfo);
	size_t bestIdx = 0;
	foreach (index; 1 .. viableList.length) {
		if (isStrictlyBetterCandidate(viableList[index], viableList[bestIdx]))
			bestIdx = index;
	}
	foreach (index; 0 .. viableList.length) {
		if (index == bestIdx) continue;
		if (!isStrictlyBetterCandidate(viableList[bestIdx], viableList[index]))
			return creek.emit_state.failEmit(state, "ambiguous call to overloaded function");
	}
	winnerOut = viableList[bestIdx].memberIndex;
	return true;
}

private CandidateScore scoreCandidate(ref creek.emit_state.EmitState state, size_t memberIndex, ref const creek.emit_state.SymbolEntry member, const(creek.emit_state.EmittedValue)* receiver, creek.emit_ns.MemberAccessKind accessKind, const(ArgRankInfo)[] argInfo) {
	CandidateScore result;
	result.memberIndex = memberIndex;
	if (member.typeId == creek.types.invalidType || creek.types.typeOf(*state.types, member.typeId).kind != creek.types.TypeKind.function_)
		return result;

	immutable fnType = member.typeId;
	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnType).parameters);
	immutable isVariadic = creek.types.typeOf(*state.types, fnType).variadic == creek.types.VariadicKind.variadic;
	result.isVariadic = isVariadic;
	result.isGeneric = member.kind == creek.emit_state.SymbolKind.templateFunction || creek.types.isParameterizedFunction(*state.types, fnType);

	fp.dynarray.DynamicArray!(creek.types.TypeId) expectedParams;
	scope(exit) fp.dynarray.free(expectedParams);
	foreach (index; 0 .. paramCount) {
		immutable stage = index < fp.dynarray.size(creek.types.typeOf(*state.types, fnType).paramStages)
			? creek.types.typeOf(*state.types, fnType).paramStages[index]
			: creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType) continue;
		if (!fp.dynarray.pushBack(expectedParams, creek.types.typeOf(*state.types, fnType).parameters[index]))
			return result;
	}
	immutable hasBound = member.hasBoundReceiver && receiver is null;
	immutable rawFixed = fp.dynarray.size(expectedParams);
	immutable rawMinReq = creek.emit_state.minRequiredParams(state, fnType, member.defaultSetIndex);
	immutable totalArgs = argInfo.length + ((receiver !is null || hasBound) ? 1 : 0);
	immutable leadTypes = creek.emit_comptime.countLeadingComptimeTypeParams(*state.types, fnType);
	immutable firstIsType = argInfo.length > 0 && argInfo[0].isTypeArg;
	immutable omitLeading = leadTypes > 0
		&& ((totalArgs < rawMinReq && totalArgs + leadTypes >= rawMinReq)
			|| ((isVariadic ? totalArgs + leadTypes >= rawMinReq : totalArgs <= rawFixed - leadTypes) && !firstIsType));
	immutable canSkipLeading = omitLeading && leadTypes <= rawFixed;
	immutable skipCount = canSkipLeading ? leadTypes : 0;
	immutable fixedExpected = rawFixed - skipCount;
	immutable minRequired = rawMinReq > skipCount ? rawMinReq - skipCount : 0;
	if (totalArgs < minRequired || (!isVariadic && totalArgs > fixedExpected))
		return result;

	size_t paramCursor = skipCount;
	if (hasBound) {
		if (fixedExpected == 0) return result;
		immutable param0 = expectedParams[paramCursor++];
		if (creek.types.typeOf(*state.types, param0).kind == creek.types.TypeKind.pointer) {
			immutable paramConst = (cast(ubyte) creek.types.typeOf(*state.types, param0).pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
			if (member.boundReceiverConst && !paramConst) return result;
		}
	} else if (receiver !is null) {
		if (fixedExpected == 0) return result;
		immutable param0 = expectedParams[paramCursor++];
		immutable tier0 = scoreReceiverArg(state, *receiver, accessKind, param0);
		if (tier0 == MatchTier.incompatible || !fp.dynarray.pushBack(result.ranks, tier0))
			return result;
	}
	foreach (index; 0 .. argInfo.length) {
		MatchTier tier = MatchTier.generic_;
		if (paramCursor < rawFixed) {
			immutable paramType = expectedParams[paramCursor++];
			immutable useRawSlice = creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.slice && argInfo[index].rawTypeId != creek.types.invalidType;
			immutable effArgType = useRawSlice ? argInfo[index].rawTypeId : argInfo[index].typeId;
			tier = scoreOneArgument(*state.types, effArgType, paramType, ScoreArgFlags(argInfo[index].isStrLit, argInfo[index].cannotBindMutableRef, argInfo[index].isVla));
		}
		if (tier == MatchTier.incompatible || !fp.dynarray.pushBack(result.ranks, tier))
			return result;
	}
	result.viable = true;
	return result;
}

private bool failNoMatchingOverload(ref creek.emit_state.EmitState state, const(creek.emit_state.SymbolEntry)[] members, const(creek.emit_state.EmittedValue)* receiver, creek.emit_ns.MemberAccessKind accessKind, const(ArgRankInfo)[] argInfo) {
	if (receiver !is null && creek.types.typeOf(*state.types, receiver.typeId).kind != creek.types.TypeKind.pointer) {
		immutable flipped = accessKind == creek.emit_ns.MemberAccessKind.dot
			? creek.emit_ns.MemberAccessKind.arrow
			: creek.emit_ns.MemberAccessKind.dot;
		foreach (index; 0 .. members.length) {
			auto alt = scoreCandidate(state, index, members[index], receiver, flipped, argInfo);
			immutable altViable = alt.viable;
			fp.dynarray.free(alt.ranks);
			if (altViable) {
				const message = accessKind == creek.emit_ns.MemberAccessKind.dot
					? "mutating UFCS call on value requires `->` (write `obj->method(...)`)"
					: "read-only UFCS call on value requires `.` instead of `->`";
				return creek.emit_state.failEmit(state, message);
			}
		}
	}
	return creek.emit_state.failEmit(state, "no matching overload for function call");
}

private MatchTier scoreReceiverArg(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, creek.emit_ns.MemberAccessKind accessKind, creek.types.TypeId paramType) {
	if (creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.typeParam)
		return MatchTier.generic_;
	if (creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.slice)
		return accessKind == creek.emit_ns.MemberAccessKind.arrow
			? MatchTier.incompatible
			: scoreOneArgument(*state.types, receiver.typeId, paramType, ScoreArgFlags(receiver.isStringLiteral, receiver.isConst, receiver.vlaCountName != doir.core.strings.unnamed));
	immutable wantsPtr = creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.pointer;
	immutable recvIsPtr = creek.types.typeOf(*state.types, receiver.typeId).kind == creek.types.TypeKind.pointer;
	if (accessKind == creek.emit_ns.MemberAccessKind.arrow) {
		if (recvIsPtr) {
			if (!wantsPtr)
				return scoreOneArgument(*state.types, creek.types.typeOf(*state.types, receiver.typeId).inner, paramType);
			return scoreOneArgument(*state.types, receiver.typeId, paramType);
		}
		if (!wantsPtr) return MatchTier.incompatible;
		const paramInfo = &creek.types.typeOf(*state.types, paramType);
		immutable paramConst = (cast(ubyte) paramInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (paramConst) return MatchTier.incompatible;
		if (receiver.isLvalue && paramInfo.refKind == creek.types.RefKind.rvalueRef)
			return MatchTier.incompatible;
		if (receiver.isConst || (!receiver.isLvalue && paramInfo.refKind != creek.types.RefKind.rvalueRef))
			return MatchTier.incompatible;
		ubyte recvQuals = 0;
		if (receiver.isVolatile) recvQuals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
		immutable synthRef = !receiver.isLvalue
			? creek.types.RefKind.rvalueRef
			: (paramInfo.refKind == creek.types.RefKind.lvalueRef ? creek.types.RefKind.lvalueRef : creek.types.RefKind.pointer);
		immutable synthPtr = creek.types.makePointer(*state.types, receiver.typeId, cast(creek.types.PointerQualifiers) recvQuals, synthRef);
		return scoreOneArgument(*state.types, synthPtr, paramType);
	}
	if (recvIsPtr && !wantsPtr) return MatchTier.incompatible;
	immutable wantsPtrToPtr = wantsPtr && recvIsPtr
		&& creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, paramType).inner).kind == creek.types.TypeKind.pointer;
	if ((wantsPtr && !recvIsPtr) || wantsPtrToPtr) {
		const paramInfo = &creek.types.typeOf(*state.types, paramType);
		immutable paramConst = (cast(ubyte) paramInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (!paramConst) return MatchTier.incompatible;
		if (receiver.isLvalue && paramInfo.refKind == creek.types.RefKind.rvalueRef)
			return MatchTier.incompatible;
		ubyte recvQuals = cast(ubyte) creek.types.PointerQualifiers.const_;
		if (receiver.isVolatile) recvQuals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
		immutable synthRef = !receiver.isLvalue
			? creek.types.RefKind.rvalueRef
			: (paramInfo.refKind == creek.types.RefKind.lvalueRef ? creek.types.RefKind.lvalueRef : creek.types.RefKind.pointer);
		immutable synthPtr = creek.types.makePointer(*state.types, receiver.typeId, cast(creek.types.PointerQualifiers) recvQuals, synthRef);
		return scoreOneArgument(*state.types, synthPtr, paramType);
	}
	return scoreOneArgument(*state.types, receiver.typeId, paramType);
}

private MatchTier scoreCxxRefArgument(ref const creek.types.TypeTable types, creek.types.TypeId argType, ref const creek.types.CType aInfo, ref const creek.types.CType pInfo, bool cannotBindMutableRef) {
	immutable paramConst = (cast(ubyte) pInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	if (aInfo.kind == creek.types.TypeKind.pointer) {
		immutable argConst = (cast(ubyte) aInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (argConst && !paramConst) return MatchTier.incompatible;
		if (pInfo.refKind == creek.types.RefKind.rvalueRef && aInfo.refKind == creek.types.RefKind.lvalueRef)
			return MatchTier.incompatible;
		if (pInfo.refKind == creek.types.RefKind.lvalueRef && aInfo.refKind == creek.types.RefKind.rvalueRef && !paramConst)
			return MatchTier.incompatible;
		if (aInfo.inner != pInfo.inner) return MatchTier.incompatible;
		if (pInfo.refKind == creek.types.RefKind.rvalueRef)
			return (aInfo.refKind == creek.types.RefKind.rvalueRef && aInfo.pointerQuals == pInfo.pointerQuals) ? MatchTier.exact : MatchTier.qualWidening;
		if (aInfo.refKind == creek.types.RefKind.rvalueRef) return MatchTier.qualWidening;
		return aInfo.pointerQuals == pInfo.pointerQuals ? MatchTier.exact : MatchTier.qualWidening;
	}
	if (pInfo.refKind == creek.types.RefKind.rvalueRef) return MatchTier.incompatible;
	if (cannotBindMutableRef && !paramConst) return MatchTier.incompatible;
	if (argType == pInfo.inner)
		return paramConst ? MatchTier.numericConv : MatchTier.qualWidening;
	if (paramConst) {
		immutable aArith = creek.types.isIntegerKind(aInfo.kind) || creek.types.isFloatKind(aInfo.kind);
		immutable pInner = creek.types.typeOf(types, pInfo.inner).kind;
		if (aArith && (creek.types.isIntegerKind(pInner) || creek.types.isFloatKind(pInner)))
			return MatchTier.numericConv;
	}
	return MatchTier.incompatible;
}

// bounded: `16`, scoring nested `TypeKind.typeCtorPattern` parameters against concrete instantiated types
private MatchTier scoreTypeCtorPattern(ref const creek.types.TypeTable types, creek.types.TypeId pattern, creek.types.TypeId actual, size_t depth) {
	if (depth >= 16 || pattern == creek.types.invalidType || actual == creek.types.invalidType)
		return MatchTier.incompatible;
	const pInfo = &creek.types.typeOf(types, pattern);
	const aInfo = &creek.types.typeOf(types, actual);
	if (pInfo.kind == creek.types.TypeKind.typeParam) return MatchTier.genericStructured;
	if (pInfo.kind != creek.types.TypeKind.typeCtorPattern)
		return pattern == actual ? MatchTier.exact : MatchTier.incompatible;
	if (aInfo.typeCtorTemplate == ecrs.registry.invalidEntity || aInfo.typeCtorTemplate != pInfo.typeCtorTemplate)
		return MatchTier.incompatible;
	immutable nArgs = fp.dynarray.size(pInfo.typeCtorArgTypes);
	if (fp.dynarray.size(aInfo.typeCtorArgTypes) != nArgs) return MatchTier.incompatible;
	foreach (i; 0 .. nArgs) {
		if (pInfo.typeCtorArgIsType[i]) {
			if (scoreTypeCtorPattern(types, pInfo.typeCtorArgTypes[i], aInfo.typeCtorArgTypes[i], depth + 1) == MatchTier.incompatible)
				return MatchTier.incompatible;
		} else if (pInfo.typeCtorArgVals[i] != aInfo.typeCtorArgVals[i]) {
			return MatchTier.incompatible;
		}
	}
	return MatchTier.genericStructured;
}

private MatchTier scoreSliceArgument(ref const creek.types.TypeTable types, ref const creek.types.CType aInfo, bool argIsStrLit, bool argIsVla, ref const creek.types.CType pInfo) {
	immutable paramIsGenericElem = creek.types.typeOf(types, pInfo.inner).kind == creek.types.TypeKind.typeParam;
	immutable paramIsCtorPattern = creek.types.typeOf(types, pInfo.inner).kind == creek.types.TypeKind.typeCtorPattern;
	if (aInfo.kind == creek.types.TypeKind.slice) {
		if (aInfo.arrayConstElements && !pInfo.arrayConstElements) return MatchTier.incompatible;
		if (paramIsGenericElem) return MatchTier.genericStructured;
		if (paramIsCtorPattern) return scoreTypeCtorPattern(types, pInfo.inner, aInfo.inner, 0);
		if (aInfo.inner == pInfo.inner) return aInfo.arrayConstElements == pInfo.arrayConstElements ? MatchTier.exact : MatchTier.qualWidening;
		return MatchTier.incompatible;
	}
	if (aInfo.kind == creek.types.TypeKind.array) {
		if (aInfo.arrayConstElements && !pInfo.arrayConstElements) return MatchTier.incompatible;
		if (paramIsGenericElem) return MatchTier.genericStructured;
		if (paramIsCtorPattern) return scoreTypeCtorPattern(types, pInfo.inner, aInfo.inner, 0);
		return aInfo.inner == pInfo.inner ? MatchTier.numericConv : MatchTier.incompatible;
	}
	if (argIsVla && aInfo.kind == creek.types.TypeKind.pointer) {
		immutable vlaConst = (cast(ubyte) aInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (vlaConst && !pInfo.arrayConstElements) return MatchTier.incompatible;
		if (paramIsGenericElem) return MatchTier.genericStructured;
		return aInfo.inner == pInfo.inner ? MatchTier.numericConv : MatchTier.incompatible;
	}
	if ((aInfo.kind == creek.types.TypeKind.comptimeString || argIsStrLit) && pInfo.arrayConstElements) {
		if (paramIsGenericElem) return MatchTier.genericStructured;
		if (creek.types.typeOf(types, pInfo.inner).kind == creek.types.TypeKind.char_)
			return MatchTier.numericConv;
	}
	return MatchTier.incompatible;
}

private MatchTier scorePointerArgument(ref const creek.types.TypeTable types, creek.types.TypeId argType, ref const creek.types.CType aInfo, ref const creek.types.CType pInfo, bool cannotBindMutableRef) {
	if (pInfo.refKind != creek.types.RefKind.pointer)
		return scoreCxxRefArgument(types, argType, aInfo, pInfo, cannotBindMutableRef);
	if (aInfo.kind == creek.types.TypeKind.nullptrT) return MatchTier.numericConv;
	if (aInfo.kind != creek.types.TypeKind.pointer) return MatchTier.incompatible;
	immutable argConst = (cast(ubyte) aInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	immutable paramConst = (cast(ubyte) pInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	if (argConst && !paramConst) return MatchTier.incompatible;
	immutable paramInnerKind = creek.types.typeOf(types, pInfo.inner).kind;
	if (paramInnerKind == creek.types.TypeKind.typeParam) return MatchTier.genericStructured;
	if (paramInnerKind == creek.types.TypeKind.typeCtorPattern) return scoreTypeCtorPattern(types, pInfo.inner, aInfo.inner, 0);
	if (aInfo.inner == pInfo.inner)
		return aInfo.pointerQuals == pInfo.pointerQuals ? MatchTier.exact : MatchTier.qualWidening;
	if (paramInnerKind == creek.types.TypeKind.void_ || creek.types.typeOf(types, aInfo.inner).kind == creek.types.TypeKind.void_)
		return MatchTier.numericConv;
	return MatchTier.incompatible;
}

/// Scores a single argument type against parameter type `paramType` for overload and operator candidate ranking.
package MatchTier scoreOneArgument(ref const creek.types.TypeTable types, creek.types.TypeId argType, creek.types.TypeId paramType, ScoreArgFlags flags = ScoreArgFlags.init) {
	if (paramType == creek.types.invalidType) return MatchTier.incompatible;
	const pInfo = &creek.types.typeOf(types, paramType);
	if (pInfo.kind == creek.types.TypeKind.type_)
		return (argType != creek.types.invalidType && creek.types.typeOf(types, argType).kind == creek.types.TypeKind.type_)
			? MatchTier.exact
			: MatchTier.incompatible;
	if (pInfo.kind == creek.types.TypeKind.typeParam) return MatchTier.generic_;
	if (pInfo.kind == creek.types.TypeKind.comptimeString)
		return (flags.isStrLit || (argType != creek.types.invalidType && creek.types.typeOf(types, argType).kind == creek.types.TypeKind.comptimeString))
			? MatchTier.exact
			: MatchTier.incompatible;
	if (argType == creek.types.invalidType) return MatchTier.incompatible;
	if (argType == paramType) return MatchTier.exact;

	const aInfo = &creek.types.typeOf(types, argType);
	if (aInfo.kind == creek.types.TypeKind.comptimeString && pInfo.kind == creek.types.TypeKind.pointer
		&& creek.types.typeOf(types, pInfo.inner).kind == creek.types.TypeKind.char_
		&& (cast(ubyte) pInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0)
		return MatchTier.numericConv;

	if (pInfo.kind == creek.types.TypeKind.typeCtorPattern)
		return scoreTypeCtorPattern(types, paramType, argType, 0);
	if (pInfo.kind == creek.types.TypeKind.slice)
		return scoreSliceArgument(types, *aInfo, flags.isStrLit, flags.isVla, *pInfo);
	if (pInfo.kind == creek.types.TypeKind.pointer)
		return scorePointerArgument(types, argType, *aInfo, *pInfo, flags.cannotBindMutableRef);
	if (aInfo.kind == creek.types.TypeKind.nullptrT && pInfo.kind == creek.types.TypeKind.bool_)
		return MatchTier.numericConv;
	immutable aArith = creek.types.isIntegerKind(aInfo.kind) || creek.types.isFloatKind(aInfo.kind) || creek.types.isComplexKind(aInfo.kind);
	immutable pArith = creek.types.isIntegerKind(pInfo.kind) || creek.types.isFloatKind(pInfo.kind) || creek.types.isComplexKind(pInfo.kind);
	if (aArith && pArith)
		return MatchTier.numericConv;
	return MatchTier.incompatible;
}

/// Returns true when candidate rank sequence `first` dominates `second` (breaking ties by non-generic then non-variadic).
package bool isStrictlyBetterRankSequence(RankSeqSpec first, RankSeqSpec second) @safe {
	if (first.ranks.length != second.ranks.length) return false;
	bool sawStrictlyBetter = false;
	foreach (index; 0 .. first.ranks.length) {
		if (first.ranks[index] > second.ranks[index]) return false;
		if (first.ranks[index] < second.ranks[index]) sawStrictlyBetter = true;
	}
	if (sawStrictlyBetter) return true;
	if (!first.isGeneric && second.isGeneric) return true;
	if (first.isGeneric && !second.isGeneric) return false;
	return !first.isVariadic && second.isVariadic;
}

private bool isStrictlyBetterCandidate(ref const CandidateScore first, ref const CandidateScore second) {
	return isStrictlyBetterRankSequence(RankSeqSpec(fp.dynarray.slice(first.ranks), first.isGeneric, first.isVariadic), RankSeqSpec(fp.dynarray.slice(second.ranks), second.isGeneric, second.isVariadic));
}

private creek.emit_state.EmittedValue finishOverloadCallResult(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry winner, creek.emit_state.EmittedValue callResult, ecrs.registry.EntityId dtorTargetNode) @trusted {
	if (!callResult.valid) return callResult;
	if (winner.isDeprecated && state.warnings.wDeprecated) {
		fp.string.String depMsg;
		scope(exit) fp.string.free(depMsg);
		cast(void) fp.string.append(depMsg, "use of deprecated declaration `", fp.string.slice(winner.name), "` [-Wdeprecated-declarations]");
		creek.emit_state.emitWarning(state, fp.string.slice(depMsg));
	}
	if (winner.isNoreturn)
		state.blockTerminated = true;
	if (dtorTargetNode != ecrs.registry.invalidEntity)
		creek.emit_cxx.recordRaiiDestructorCall(state, winner, dtorTargetNode);
	callResult = creek.emit_cxx.applyCxxRefReturn(state, callResult);
	callResult.isNodiscard = !callResult.isVoid && (winner.isNodiscard || creek.types.typeOf(*state.types, callResult.typeId).isNodiscard);
	if (!callResult.isLvalue) creek.emit_cxx.warnUnnamedRaiiTemporary(state, callResult.typeId);
	return callResult;
}

private creek.emit_state.EmittedValue invokeWinningMember(ref creek.emit_state.EmitState state, size_t setIndex, size_t winnerIndex, const(creek.emit_state.EmittedValue)* receiver, creek.emit_ns.MemberAccessKind accessKind, const(ecrs.registry.EntityId)[] argNodes, size_t depth, ecrs.registry.EntityId receiverExprNode = ecrs.registry.invalidEntity) @trusted {
	auto winner = &state.overloadSets[setIndex].members[winnerIndex];
	creek.emit_state.EmittedValue boundRecv;
	const(creek.emit_state.EmittedValue)* effReceiver = receiver;
	creek.emit_ns.MemberAccessKind effAccess = accessKind;
	if (effReceiver is null && winner.hasBoundReceiver) {
		doir.core.strings.StringId recvAddr = winner.boundReceiverName;
		if (recvAddr == doir.core.strings.unnamed) {
			immutable recDoir = creek.types.ensureDoirType(*state.types, winner.boundReceiverType, state.typesBlock, *state.strings);
			immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, winner.boundReceiverType), state.typesBlock, *state.strings);
			recvAddr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", recDoir);
			if (recvAddr == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		}
		boundRecv = creek.emit_state.EmittedValue(recvAddr, winner.boundReceiverType, true, false, true);
		boundRecv.isConst = winner.boundReceiverConst;
		effReceiver = &boundRecv;
		effAccess = creek.emit_ns.MemberAccessKind.dot;
	}
	if (winner.kind == creek.emit_state.SymbolKind.templateFunction) {
		if (effReceiver !is null) {
			creek.emit_state.EmittedValue firstArg;
			if (!creek.emit_ns.prepareUfcsReceiverArg(state, *effReceiver, winner.typeId, effAccess, firstArg))
				return creek.emit_state.EmittedValue.init;
			return creek.emit_comptime.emitTemplateFunctionCall(state, *winner, &firstArg, argNodes, depth + 1);
		}
		return creek.emit_comptime.emitTemplateFunctionCall(state, *winner, null, argNodes, depth + 1);
	}
	winner.wasReferenced = true;
	const calleeText = fp.string.size(winner.rootDoirName) > 0
		? fp.string.slice(winner.rootDoirName)
		: fp.string.slice(winner.doirName);
	immutable calleeId = doir.core.strings.intern(*state.strings, calleeText);
	immutable fnType = winner.typeId;

	if (effReceiver !is null && winner.isCxxVirtual) {
		creek.emit_state.EmittedValue virtRes;
		immutable vAccess = effAccess == creek.emit_ns.MemberAccessKind.arrow ? creek.emit_cxx.VirtualAccessKind.arrow : creek.emit_cxx.VirtualAccessKind.dot;
		immutable vOut = creek.emit_cxx.tryEmitVirtualMethodCall(state, *winner, *effReceiver, vAccess, argNodes, depth + 1, virtRes);
		if (vOut == creek.emit_cxx.VirtualDispatchOutcome.failed) return creek.emit_state.EmittedValue.init;
		if (vOut == creek.emit_cxx.VirtualDispatchOutcome.matched) {
			creek.emit_cxx.recordRaiiDestructorCall(state, *winner, receiverExprNode);
			if (!virtRes.isLvalue) creek.emit_cxx.warnUnnamedRaiiTemporary(state, virtRes.typeId);
			return virtRes;
		}
	}
	if (effReceiver !is null) {
		creek.emit_state.EmittedValue firstArg;
		if (!creek.emit_ns.prepareUfcsReceiverArg(state, *effReceiver, fnType, effAccess, firstArg))
			return creek.emit_state.EmittedValue.init;
		auto callResult = emitDirectMemberCall(state, calleeId, fnType, winner.cxxSpecialKind, &firstArg, argNodes, depth + 1, winner.defaultSetIndex);
		return finishOverloadCallResult(state, *winner, callResult, receiverExprNode);
	}
	if (creek.types.isParameterizedFunction(*state.types, fnType))
		return creek.emit_comptime.emitParameterizedCall(state, calleeId, fnType, argNodes, depth + 1, winner.defaultSetIndex);
	auto callResult = emitDirectMemberCall(state, calleeId, fnType, winner.cxxSpecialKind, null, argNodes, depth + 1, winner.defaultSetIndex);
	immutable dtorNode = argNodes.length > 0 ? argNodes[0] : ecrs.registry.invalidEntity;
	return finishOverloadCallResult(state, *winner, callResult, dtorNode);
}

private creek.emit_state.EmittedValue emitDirectMemberCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeId, creek.types.TypeId fnType, creek.types.CxxSpecialKind specialKind, const(creek.emit_state.EmittedValue)* firstArg, const(ecrs.registry.EntityId)[] argNodes, size_t depth, uint defaultSetIndex = 0) @trusted {
	immutable returnType = creek.types.typeOf(*state.types, fnType).inner;
	immutable fixedCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnType).parameters);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);

	size_t paramCursor = 0;
	if (firstArg !is null) {
		immutable target0 = paramCursor < fixedCount ? creek.types.typeOf(*state.types, fnType).parameters[paramCursor++] : firstArg.typeId;
		immutable conv0 = creek.emit_state.emitConvertValue(state, *firstArg, target0);
		if (conv0 == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv0))
			return creek.emit_state.EmittedValue.init;
	}
	immutable dtorMark = fp.dynarray.size(state.pendingCallDtors);
	foreach (argNode; argNodes) {
		immutable savedExpected = state.expectedTargetType;
		state.expectedTargetType = paramCursor < fixedCount ? creek.types.typeOf(*state.types, fnType).parameters[paramCursor] : creek.types.invalidType;
		immutable bracedArg = creek.emit_init.findTargetBracedNode(state, argNode);
		immutable rawArg = (bracedArg != ecrs.registry.invalidEntity && paramCursor < fixedCount)
			? creek.emit_init.emitTargetBracedValue(state, creek.types.typeOf(*state.types, fnType).parameters[paramCursor], bracedArg, depth + 1)
			: creek.emit_expr.emitExpression(state, argNode, depth);
		state.expectedTargetType = savedExpected;
		if (!rawArg.valid) return creek.emit_state.EmittedValue.init;
		immutable conv = paramCursor < fixedCount
			? creek.emit_lambda.convertArgPreservingFnRef(state, rawArg, creek.types.typeOf(*state.types, fnType).parameters[paramCursor++], argNode, creek.emit_lambda.ArgConvertContext.callArg)
			: creek.emit_lambda.convertVariadicCallArg(state, rawArg, creek.types.typeOf(*state.types, fnType).variadic);
		if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv))
			return creek.emit_state.EmittedValue.init;
	}
	if (paramCursor < fixedCount
		&& !creek.emit_expr.emitOmittedDefaultArgs(state, fnType, defaultSetIndex, paramCursor, fixedCount, callArgs, depth))
		return creek.emit_state.EmittedValue.init;
	immutable isVoid = creek.types.typeOf(*state.types, returnType).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ovc_");
	immutable retDoir = creek.emit_cxx.callDoirReturnType(state, fnType, specialKind);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!creek.emit_cxx.flushPendingNonTrivialDtors(state, dtorMark))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, returnType, false, isVoid, true);
}

private creek.emit_state.EmittedValue emitDoirPerSpecializationCall(ref creek.emit_state.EmitState state, size_t setIndex, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	const ovSet = &state.overloadSets[setIndex];
	immutable setCallee = doir.core.strings.intern(*state.strings, fp.string.slice(ovSet.doirName));
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	creek.types.TypeId fallbackRet = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (fp.dynarray.size(ovSet.members) > 0)
		fallbackRet = creek.types.typeOf(*state.types, ovSet.members[0].typeId).inner;
	foreach (argNode; argNodes) {
		immutable evaluated = creek.emit_expr.emitRvalue(state, argNode, depth);
		if (!evaluated.valid || !fp.dynarray.pushBack(callArgs, evaluated.doirName))
			return creek.emit_state.EmittedValue.init;
	}
	immutable isVoid = creek.types.typeOf(*state.types, fallbackRet).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ovd_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, fallbackRet);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, setCallee, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, fallbackRet, false, isVoid, true);
}

private creek.types.TypeId inferParamMemberReturn(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, creek.types.TypeId recvType, bool isArrow, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	cast(void) recvType;
	cast(void) isArrow;
	cast(void) argNodes;
	cast(void) depth;
	return creek.types.typeOf(*state.types, fnType).inner;
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting `argument_expression` CST nodes inside `(...)`
private void collectArgNodes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.argumentExpression) {
		cast(void) fp.dynarray.pushBack(output, node);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectArgNodes(state, child, output, depth + 1);
}

private bool replaceString(ref fp.string.String target, const(char)[] text) {
	const copy = fp.string.clone(text);
	if (copy.isNull) return false;
	fp.string.free(target);
	target = cast(fp.string.String) copy.get;
	return true;
}


// --- unit tests --------------------------------------------------------------

version(unittest) {
	@system unittest {
		creek.types.TypeTable types;
		scope(exit) creek.types.free(types);
		assert(creek.types.initialize(types), "type table initializes");
		immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
		immutable dblId = creek.types.builtinType(types, creek.types.TypeKind.double_);
		immutable mutPtr = creek.types.makePointer(types, intId);
		immutable constPtr = creek.types.makePointer(types, intId, creek.types.PointerQualifiers.const_);
		immutable creek.types.TypeId[1] pMut = [mutPtr];
		immutable creek.types.TypeId[1] pConst = [constPtr];
		immutable fMut = creek.types.makeFunction(types, intId, pMut[], creek.types.VariadicKind.fixed);
		immutable fConst = creek.types.makeFunction(types, intId, pConst[], creek.types.VariadicKind.fixed);
		assert(!sameOverloadSignature(types, fMut, fConst), "mutable T* and constant T* are distinct overload signatures");
		assert(scoreOneArgument(types, mutPtr, mutPtr) == MatchTier.exact, "exact pointer match scores 0");
		assert(scoreOneArgument(types, mutPtr, constPtr) == MatchTier.qualWidening, "mut->const scores 1");
		assert(scoreOneArgument(types, constPtr, mutPtr) == MatchTier.incompatible, "const->mut is rejected");
		assert(scoreOneArgument(types, intId, dblId) == MatchTier.numericConv, "int->double scores 2");
	}
}
