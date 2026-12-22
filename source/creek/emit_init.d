/// Local, compound-literal, and comptime global/static initializer lowering over `libparse` CSTs (`C23 §6.7.10`, `MEM-Static`, `O-Reloc`).
module creek.emit_init;

static import creek.driver;
static import creek.emit_bitint;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_lambda;
static import creek.emit_state;
static import creek.emit_stmt;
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


// --- public types ------------------------------------------------------------

/// Controls whether a static/global allocation should be frozen read-only after comptime initialization (`MEM-Static`).
enum FreezeKind : ubyte {
	mutable_, /// Keep the static slot in writable data/BSS.
	readOnly, /// Call `std.static.freeze_read_only` after initialization (`.rodata` or `.data.rel.ro`).
}

/// Controls whether a global initializer belongs to a `constexpr` object (preserved in comptime probes) or a regular static/global.
enum GlobalInitKind : ubyte {
	regular, /// Regular static/global initializer (`_c_ginit_`; skipped in mid-frontend comptime probes).
	constexprObject, /// `constexpr` global initializer (`_c_ceinit_`; executed in comptime probes so `constexpr` aggregates are readable).
}


// --- public entry points -----------------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, incomplete array bound inference
/// Infers the element count of an incomplete array type (`T[]`) from `initNode` (braced list or string literal).
/// Returns `varType` unchanged if `varType` is not an incomplete array or if `initNode` is invalid.
///
/// Params:
///   state = Emitter state.
///   varType = Declared C23 type (possibly incomplete `T[]`).
///   initNode = Initializer CST node (`initializer` or `braced_initializer`).
///   depth = Recursion depth counter.
///
/// Returns: Complete array `TypeId` when inferred, otherwise `varType`.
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
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// immutable incomplete = creek.types.makeArray(types, creek.types.builtinType(types, creek.types.TypeKind.int_), 0);
/// assert(inferArrayTypeFromInitializer(state, incomplete, ecrs.registry.invalidEntity) == incomplete);
/// ---
creek.types.TypeId inferArrayTypeFromInitializer(ref creek.emit_state.EmitState state, creek.types.TypeId varType, ecrs.registry.EntityId initNode, size_t depth = 0) @trusted {
	if (initNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return varType;
	const typeInfo = creek.types.typeOf(*state.types, varType);
	if (typeInfo.kind != creek.types.TypeKind.array || typeInfo.arraySize != 0) return varType;

	immutable elemType = typeInfo.inner;
	immutable elemKind = creek.types.typeOf(*state.types, elemType).kind;
	if (elemKind == creek.types.TypeKind.char_ || elemKind == creek.types.TypeKind.schar || elemKind == creek.types.TypeKind.uchar) {
		fp.string.String decoded;
		scope(exit) fp.string.free(decoded);
		if (tryExtractStringInitializer(state, initNode, decoded))
			return creek.types.makeArray(*state.types, elemType, fp.string.size(decoded) + 1);
	}
	immutable braced = findBracedInitializer(state, initNode);
	if (braced == ecrs.registry.invalidEntity) return varType;
	fp.dynarray.DynamicArray!InitItem items;
	scope(exit) fp.dynarray.free(items);
	collectInitializerItems(state, braced, items);
	immutable elemScalars = countBracedSubSlots(*state.types, elemType, 0);
	size_t cursor = 0;
	size_t subSlot = 0;
	size_t maxLen = 0;
	foreach (ref item; fp.dynarray.slice(items)) {
		if (item.designation != ecrs.registry.invalidEntity) {
			immutable firstIndex = firstArrayDesignatorIndex(state, item.designation, depth + 1);
			if (firstIndex != fp.pointer.notFound) { cursor = firstIndex; subSlot = 0; }
			if (cursor + 1 > maxLen) maxLen = cursor + 1;
			++cursor;
			subSlot = 0;
			continue;
		}
		if (elemScalars > 1 && shouldElideBracesForItem(state, elemType, item.initializer, depth + 1)) {
			if (cursor + 1 > maxLen) maxLen = cursor + 1;
			++subSlot;
			if (subSlot >= elemScalars) {
				++cursor;
				subSlot = 0;
			}
		} else {
			if (subSlot > 0) { ++cursor; subSlot = 0; }
			if (cursor + 1 > maxLen) maxLen = cursor + 1;
			++cursor;
		}
	}
	return maxLen > 0 ? creek.types.makeArray(*state.types, elemType, maxLen) : varType;
}

// bounded: `32`, counting positional leaf initializer slots inside an aggregate for brace-elision length inference
private size_t countBracedSubSlots(ref const creek.types.TypeTable types, creek.types.TypeId typeId, size_t depth) {
	if (depth >= 32) return 1;
	const info = creek.types.typeOf(types, typeId);
	if (info.kind == creek.types.TypeKind.array)
		return info.arraySize > 0 ? info.arraySize * countBracedSubSlots(types, info.inner, depth + 1) : 0;
	if (info.kind == creek.types.TypeKind.record && info.specialRecord == creek.types.SpecialRecordKind.plain && !info.isTaggedUnion) {
		if (info.recordKind == creek.types.RecordKind.union_) {
			foreach (ref field; fp.dynarray.slice(info.fields))
				if (!isSkippedInitField(field)) return countBracedSubSlots(types, field.fieldType, depth + 1);
			return 0;
		}
		size_t total = 0;
		foreach (ref field; fp.dynarray.slice(info.fields))
			if (!isSkippedInitField(field)) total += countBracedSubSlots(types, field.fieldType, depth + 1);
		return total;
	}
	return 1;
}

// bounded: `creek.emit_state.maxEmitDepth`, local aggregate & scalar initialization
/// Emits runtime initialization of stack slot `slotPtr` (of type `pointer(varType)`) from `initNode`.
/// Supports scalar expressions, string-to-`char[]`, empty `{}`, nested braced aggregates, and C23 designated initializers.
///
/// Params:
///   state = Emitter state positioned inside the active function body.
///   slotPtr = Interned runtime pointer SSA binding pointing to the target object.
///   varType = Canonical C23 type of the target object.
///   initNode = Initializer CST entity (`initializer`, `braced_initializer`, or expression).
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on lowering error or allocation refusal.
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
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// assert(emitLocalInitializer(state, doir.core.strings.unnamed, creek.types.builtinType(types, creek.types.TypeKind.int_), ecrs.registry.invalidEntity));
/// ---
bool emitLocalInitializer(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, ecrs.registry.EntityId initNode, size_t depth = 0) @trusted {
	if (initNode == ecrs.registry.invalidEntity) return true;
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "initializer nesting limit exceeded");

	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (kind == creek.types.TypeKind.array) {
		if (tryEmitLocalCharArrayString(state, slotPtr, varType, initNode))
			return !state.failed;
	}

	immutable braced = findBracedInitializer(state, initNode);
	if (braced != ecrs.registry.invalidEntity)
		return emitLocalBraced(state, slotPtr, varType, braced, depth + 1);

	immutable savedAllowDiv = state.allowDivergingOr;
	state.allowDivergingOr = true;
	scope(exit) state.allowDivergingOr = savedAllowDiv;

	if (kind == creek.types.TypeKind.slice || creek.types.typeOf(*state.types, varType).specialRecord == creek.types.SpecialRecordKind.functionRef) {
		immutable rawInit = creek.emit_expr.emitExpression(state, initNode, depth + 1);
		if (!rawInit.valid) return false;
		if (creek.types.typeOf(*state.types, varType).specialRecord == creek.types.SpecialRecordKind.functionRef)
			state.lastInitBindsLocal = creek.emit_lambda.isLocalBackedFnRefInit(state, rawInit, initNode);
		immutable converted = creek.emit_lambda.convertArgPreservingFnRef(state, rawInit, varType);
		if (converted == doir.core.strings.refused) return false;
		immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
		return creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotPtr, converted) != doir.core.strings.refused;
	}

	immutable savedExpected = state.expectedTargetType;
	state.expectedTargetType = varType;
	scope(exit) state.expectedTargetType = savedExpected;
	if (kind == creek.types.TypeKind.record && creek.types.typeOf(*state.types, varType).isMoveOnly) {
		immutable rawInit = creek.emit_expr.emitExpression(state, initNode, depth + 1);
		if (!rawInit.valid) return false;
		doir.core.strings.StringId movedDoir = doir.core.strings.refused;
		if (!creek.emit_cxx.emitMoveOnlyTransfer(state, rawInit, varType, movedDoir)) return false;
		immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
		return creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotPtr, movedDoir) != doir.core.strings.refused;
	}
	immutable initValue = creek.emit_expr.emitRvalue(state, initNode, depth + 1);
	if (!initValue.valid) return false;
	if (initValue.isVoid || initValue.doirName == doir.core.strings.unnamed)
		return creek.emit_state.failEmit(state, "cannot initialize variable from a `void` expression");
	immutable converted = initValue.isRawDoirReturn
		? initValue.doirName
		: creek.emit_state.emitConvertValue(state, initValue, varType);
	if (converted == doir.core.strings.refused) return false;
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	return creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotPtr, converted) != doir.core.strings.refused;
}

// bounded: `creek.emit_state.maxEmitDepth`, unwrapping single-child wrappers to find a target-typed braced initializer
/// Returns the wrapped `target_braced_initializer`, `designated_braced_initializer`, or `braced_initializer` CST node, or `invalidEntity`.
package ecrs.registry.EntityId findTargetBracedNode(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.targetBracedInitializer || rule == rules.designatedBracedInitializer || rule == rules.bracedInitializer)
		return node;
	if (rule == rules.jumpStatement || rule == rules.orJumpExpr || rule == rules.orJumpPayload) {
		immutable directTarget = creek.emit_types.findDirectChild(state, node, rules.targetBracedInitializer);
		if (directTarget != ecrs.registry.invalidEntity) return directTarget;
		immutable directDesig = creek.emit_types.findDirectChild(state, node, rules.designatedBracedInitializer);
		if (directDesig != ecrs.registry.invalidEntity) return directDesig;
		immutable payload = creek.emit_types.findDirectChild(state, node, rules.orJumpPayload);
		if (payload != ecrs.registry.invalidEntity) return findTargetBracedNode(state, payload, depth + 1);
		immutable expr = creek.emit_types.findDirectChild(state, node, rules.expression);
		if (expr != ecrs.registry.invalidEntity) return findTargetBracedNode(state, expr, depth + 1);
		immutable assign = creek.emit_types.findDirectChild(state, node, rules.assignmentExpression);
		if (assign != ecrs.registry.invalidEntity) return findTargetBracedNode(state, assign, depth + 1);
		return ecrs.registry.invalidEntity;
	}
	const children = parse.cst.childrenOf(*state.store, node);
	if (children.length == 1)
		return findTargetBracedNode(state, children[0], depth + 1);
	return ecrs.registry.invalidEntity;
}

// bounded: `creek.emit_state.maxEmitDepth`, target-typed braced initializer (`{ .field = val }` or `{}`)
/// Lowers a target-typed Creek braced initializer (`target_braced_initializer` / `designated_braced_initializer`) directly against `targetType` (`CK-DefaultFields`).
///
/// Params:
///   state = Emitter state.
///   targetType = Expected destination `struct`, `union`, `array`, or `slice` `TypeId`.
///   bracedNode = `target_braced_initializer`, `designated_braced_initializer`, or `braced_initializer` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Initialized lvalue (or pure comptime aggregate) `EmittedValue`, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitTargetBracedValue(state, creek.types.invalidType, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitTargetBracedValue(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, ecrs.registry.EntityId bracedNode, size_t depth = 0) @trusted {
	if (bracedNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	if (targetType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "target-typed braced initializer requires a known target type");
		return creek.emit_state.EmittedValue.init;
	}
	immutable kind = creek.types.typeOf(*state.types, targetType).kind;
	if (kind != creek.types.TypeKind.record && kind != creek.types.TypeKind.array && kind != creek.types.TypeKind.slice) {
		cast(void) creek.emit_state.failEmit(state, "target-typed braced initializer requires a struct, union, array, or slice target type");
		return creek.emit_state.EmittedValue.init;
	}
	if (kind == creek.types.TypeKind.record && !validateTargetRecordDesignated(state, bracedNode))
		return creek.emit_state.EmittedValue.init;
	if (state.emitPureComptime && kind == creek.types.TypeKind.record) {
		immutable pureRecord = emitPureComptimeRecordBraced(state, targetType, bracedNode, depth + 1);
		if (pureRecord == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		auto value = creek.emit_state.EmittedValue(pureRecord, targetType, false, false, true);
		value.isComptimeValue = true;
		return value;
	}
	immutable valDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, targetType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable slotId = creek.emit_state.freshName(state, "_tlit_");
	immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
	immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
	if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory allocating target-typed braced initializer");
		return creek.emit_state.EmittedValue.init;
	}
	if (!emitLocalBraced(state, slotId, targetType, bracedNode, depth + 1))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(slotId, targetType, true, false, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering positional expression list `{ e1, ... }` as a target-typed braced aggregate/slice
/// Lowers a positional list of expression CST nodes against a target record, array, or slice `targetType`.
package creek.emit_state.EmittedValue emitTargetBracedExprList(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, const(ecrs.registry.EntityId)[] exprNodes, size_t depth = 0) @trusted {
	if (targetType == creek.types.invalidType || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	immutable kind = creek.types.typeOf(*state.types, targetType).kind;
	if (kind != creek.types.TypeKind.record && kind != creek.types.TypeKind.array && kind != creek.types.TypeKind.slice)
		return creek.emit_state.EmittedValue.init;
	if (kind == creek.types.TypeKind.record && exprNodes.length > 0) {
		cast(void) creek.emit_state.failEmit(state, "target-typed struct literal requires designated fields (`{ .field = value }`); use `(Type){ ... }` for positional initialization");
		return creek.emit_state.EmittedValue.init;
	}
	fp.dynarray.DynamicArray!InitItem items;
	scope(exit) fp.dynarray.free(items);
	foreach (exprNode; exprNodes)
		if (!fp.dynarray.pushBack(items, InitItem(ecrs.registry.invalidEntity, exprNode)))
			return creek.emit_state.EmittedValue.init;
	immutable valDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, targetType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable slotId = creek.emit_state.freshName(state, "_tlit_");
	immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
	if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, doir.core.strings.intern(*state.strings, "std.stack.allocate"), allocArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!emitLocalBracedItems(state, slotId, targetType, fp.dynarray.slice(items), depth + 1))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(slotId, targetType, true, false, true);
}

private bool validateTargetRecordDesignated(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bracedNode) @trusted {
	fp.dynarray.DynamicArray!InitItem items;
	scope(exit) fp.dynarray.free(items);
	collectInitializerItems(state, bracedNode, items);
	foreach (ref item; fp.dynarray.slice(items)) {
		if (item.designation == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "target-typed struct literal requires designated fields (`{ .field = value }`); use `(Type){ ... }` for positional initialization");
	}
	return true;
}

private struct CompoundStorageSpec {
	bool isStatic = false;
	bool isConstexpr = false;
	bool isThreadLocal = false;
	bool isConst = false;
}

private CompoundStorageSpec extractCompoundStorage(ref creek.emit_state.EmitState state, ecrs.registry.EntityId compLitNode) @trusted {
	CompoundStorageSpec spec;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, compLitNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.storageClassSpecifier) {
			const kw = creek.emit_types.cstTrimmedText(state, child);
			if (kw == "static") spec.isStatic = true;
			else if (kw == "constexpr") spec.isConstexpr = true;
			else if (kw == "thread_local" || kw == "_Thread_local") spec.isThreadLocal = true;
		} else if (rule == rules.typeName) {
			immutable sql = creek.emit_types.findDirectChild(state, child, rules.specifierQualifierList);
			if (sql != ecrs.registry.invalidEntity) {
				immutable declSpec = creek.emit_types.resolveDeclSpecifiers(state, sql, 0);
				if (declSpec.ok && declSpec.isConst) spec.isConst = true;
			}
		}
	}
	return spec;
}

// bounded: `creek.emit_state.maxEmitDepth`, compound literal stack allocation and initialization
/// Lowers a C23 compound literal `(type_name){ ... }` into an initialized anonymous stack slot returned as an lvalue.
///
/// Params:
///   state = Emitter state.
///   compLitNode = `compound_literal` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Lvalue `EmittedValue` pointing at the initialized compound literal storage.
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
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// assert(!emitCompoundLiteral(state, ecrs.registry.invalidEntity).valid);
/// ---
private creek.emit_state.EmittedValue emitStaticCompoundLiteral(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, ecrs.registry.EntityId bracedNode, ref const CompoundStorageSpec storageSpec, doir.core.strings.StringId valDoir, doir.core.strings.StringId ptrDoir, size_t depth) @trusted {
	immutable staticSlot = creek.emit_state.freshName(state, "_c_sclit_");
	const allocName = storageSpec.isThreadLocal ? "std.static.allocate_thread_local" : "std.static.allocate";
	immutable doir.core.strings.StringId[1] sAllocArgs = [valDoir];
	if (doir.core.builders.pushCall(state.rootBlock, staticSlot, ptrDoir, doir.core.strings.intern(*state.strings, allocName), sAllocArgs[]) == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory allocating static compound literal");
		return creek.emit_state.EmittedValue.init;
	}
	immutable isRo = (storageSpec.isConst || storageSpec.isConstexpr) && !storageSpec.isThreadLocal;
	if (!emitGlobalInitializer(state, staticSlot, targetType, bracedNode, isRo ? FreezeKind.readOnly : FreezeKind.mutable_, depth + 1))
		return creek.emit_state.EmittedValue.init;
	immutable resPtr = (state.inComptimeExpr || !state.inFunction)
		? staticSlot
		: creek.emit_state.emitUnaryCall(state, ptrDoir, "std.comptime_to_runtime", staticSlot);
	auto staticVal = creek.emit_state.EmittedValue(resPtr, targetType, true, false, resPtr != doir.core.strings.refused);
	staticVal.isConst = isRo;
	return staticVal;
}

/// Lowers a C23 compound literal `(Type){ ... }` or `(static Type){ ... }` (`CK-CompoundLit`).
///
/// Params:
///   state = Emitter state.
///   compLitNode = `compound_literal` or `type_braced_literal` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Addressable lvalue `EmittedValue`, or invalid on failure.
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
/// assert(!emitCompoundLiteral(state, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitCompoundLiteral(ref creek.emit_state.EmitState state, ecrs.registry.EntityId compLitNode, size_t depth = 0) @trusted {
	if (compLitNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	const rules = &state.grammar.rules;
	immutable typeNode = creek.emit_types.findDirectChild(state, compLitNode, rules.typeName);
	immutable bracedNode = creek.emit_types.findDirectChild(state, compLitNode, rules.bracedInitializer);
	if (typeNode == ecrs.registry.invalidEntity || bracedNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed compound literal");
		return creek.emit_state.EmittedValue.init;
	}
	auto storageSpec = extractCompoundStorage(state, compLitNode);
	creek.types.TypeId targetType = creek.emit_types.resolveTypeName(state, typeNode, depth + 1);
	if (targetType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "unresolved type in compound literal");
		return creek.emit_state.EmittedValue.init;
	}
	if (creek.types.typeOf(*state.types, targetType).kind == creek.types.TypeKind.slice) {
		immutable elemType = creek.types.typeOf(*state.types, targetType).inner;
		immutable elemConst = creek.types.typeOf(*state.types, targetType).arrayConstElements;
		immutable incompleteArr = creek.types.makeArray(*state.types, elemType, 0);
		immutable inferredArr = inferArrayTypeFromInitializer(state, incompleteArr, bracedNode, depth + 1);
		if (inferredArr != incompleteArr) {
			targetType = inferredArr;
			if (elemConst) storageSpec.isConst = true;
		}
	}
	targetType = inferArrayTypeFromInitializer(state, targetType, bracedNode, depth + 1);
	if (state.emitPureComptime && creek.types.typeOf(*state.types, targetType).kind == creek.types.TypeKind.record) {
		immutable pureRecord = emitPureComptimeLocalValue(state, targetType, bracedNode, depth + 1);
		if (pureRecord == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		auto value = creek.emit_state.EmittedValue(pureRecord, targetType, false, false, true);
		value.isComptimeValue = true;
		return value;
	}
	immutable valDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, targetType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (storageSpec.isStatic || storageSpec.isConstexpr || storageSpec.isThreadLocal)
		return emitStaticCompoundLiteral(state, targetType, bracedNode, storageSpec, valDoir, ptrDoir, depth);
	immutable slotId = creek.emit_state.freshName(state, "_clit_");
	immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
	immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
	if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory allocating compound literal");
		return creek.emit_state.EmittedValue.init;
	}
	if (!emitLocalBraced(state, slotId, targetType, bracedNode, depth + 1))
		return creek.emit_state.EmittedValue.init;
	auto litVal = creek.emit_state.EmittedValue(slotId, targetType, true, false, true);
	litVal.isConst = storageSpec.isConst;
	return litVal;
}

// bounded: `creek.emit_state.maxEmitDepth`, comptime static storage initialization & relocations
/// Emits an `always_comptime` DOIR initializer function at `state.rootBlock` populating static slot `slotName` from `initNode`.
/// Handles scalar constants, string literals, global/function address relocations (`O-Reloc`), nested/designated aggregates, and `std.static.freeze_read_only`.
///
/// Params:
///   state = Emitter state.
///   slotName = Interned root static slot binding name (`pointer(varType)`).
///   varType = Canonical C23 type of the static object.
///   initNode = Initializer CST entity (may be `invalidEntity` when only freezing zeroed `const` data).
///   freeze = Whether to seal the initialized slot read-only via `std.static.freeze_read_only`.
///   depth = Recursion depth counter.
///   initKind = Whether this initializer belongs to a `constexpr` global object (`_c_ceinit_`) or a regular static (`_c_ginit_`).
///
/// Returns: True on success, or false on unsupported initializer or allocation refusal.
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
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// assert(emitGlobalInitializer(state, doir.core.strings.unnamed, creek.types.builtinType(types, creek.types.TypeKind.int_), ecrs.registry.invalidEntity, FreezeKind.mutable_));
/// ---
bool emitGlobalInitializer(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotName, creek.types.TypeId varType, ecrs.registry.EntityId initNode, FreezeKind freeze, size_t depth = 0, GlobalInitKind initKind = GlobalInitKind.regular) @trusted {
	if (initNode == ecrs.registry.invalidEntity && freeze == FreezeKind.mutable_) return true;

	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable fnTypeName = creek.emit_state.freshName(state, "_c_ginit_t_");
	immutable fnName = creek.emit_state.freshName(state, initKind == GlobalInitKind.constexprObject ? "_c_ceinit_" : "_c_ginit_");
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable fnTypeEntity = doir.core.builders.pushFunctionType(state.rootBlock, fnTypeName, typeId);
	if (fnTypeEntity == ecrs.registry.invalidEntity) return creek.emit_state.failEmit(state, "out of memory creating global initializer type");

	immutable slotParam = doir.core.strings.intern(*state.strings, "_slot");
	if (doir.core.builders.pushParameter(*state.store, fnTypeEntity, slotParam, ptrDoir) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory adding global initializer slot parameter");
	if (!doir.core.builders.setReturnType(*state.store, fnTypeEntity, intDoir))
		return creek.emit_state.failEmit(state, "out of memory setting global initializer return type");
	immutable alwaysComp = doir.core.strings.intern(*state.strings, "std.types.always_comptime");
	immutable doir.core.strings.StringId[1] flagArgs = [fnTypeName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, typeId, alwaysComp, flagArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory marking global initializer always_comptime");

	auto bodyBlock = doir.core.builders.pushBlock(state.rootBlock, fnName, fnTypeName);
	if (bodyBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory creating global initializer block");

	GlobalInitContext context;
	context.fnTypeEntity = fnTypeEntity;
	context.bodyBlock = bodyBlock;
	scope(exit) fp.dynarray.free(context.rootArgs);
	if (!fp.dynarray.pushBack(context.rootArgs, slotName))
		return creek.emit_state.failEmit(state, "out of memory recording global slot arg");

	if (initNode != ecrs.registry.invalidEntity && !emitComptimeIntoSlot(state, context, slotParam, varType, initNode, depth + 1))
		return false;

	if (freeze == FreezeKind.readOnly) {
		immutable freezeCallee = doir.core.strings.intern(*state.strings, "std.static.freeze_read_only");
		immutable doir.core.strings.StringId[1] freezeArgs = [slotParam];
		if (doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, ptrDoir, freezeCallee, freezeArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting freeze_read_only");
	}
	immutable okName = doir.core.strings.intern(*state.strings, "_ok");
	if (doir.core.builders.pushConstant(bodyBlock, okName, intDoir, doir.core.components.ast.integerConstant(1)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting global initializer result");
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable doir.core.strings.StringId[1] retArgs = [okName];
	if (doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), retCallee, retArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting global initializer return");
	return doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, intDoir, fnName, fp.dynarray.slice(context.rootArgs)) != ecrs.registry.invalidEntity;
}

// bounded: `creek.emit_state.maxEmitDepth`, pure-SSA comptime local/record construction without stack allocation
/// Emits a pure-SSA comptime DOIR value for `targetType` from `initNode` without allocating stack slots.
/// For struct records, emits a DOIR aggregate constructor so DOIR's comptime folder preserves `ComptimeAggregate` values for `std.meta.attributes.set` and `std.meta.field_of`.
///
/// Params:
///   state = Emitter state in pure-comptime mode.
///   targetType = Canonical C23/Creek type of the value to construct.
///   initNode = Initializer CST entity (`initializer`, `braced_initializer`, or expression), or `invalidEntity` for zero default.
///   depth = Recursion depth counter.
///
/// Returns: Interned DOIR SSA binding name, or `doir.core.strings.refused` on failure.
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
/// state.emitPureComptime = true;
/// assert(emitPureComptimeLocalValue(state, creek.types.builtinType(types, creek.types.TypeKind.int_), ecrs.registry.invalidEntity) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitPureComptimeLocalValue(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, ecrs.registry.EntityId initNode, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) {
		cast(void) creek.emit_state.failEmit(state, "comptime initializer nesting limit exceeded");
		return doir.core.strings.refused;
	}
	if (initNode == ecrs.registry.invalidEntity)
		return emitPureComptimeZero(state, targetType, depth + 1);

	immutable targetKind = creek.types.typeOf(*state.types, targetType).kind;
	immutable braced = findBracedInitializer(state, initNode);
	if (targetKind == creek.types.TypeKind.record && braced != ecrs.registry.invalidEntity)
		return emitPureComptimeRecordBraced(state, targetType, braced, depth + 1);

	ecrs.registry.EntityId effectiveNode = initNode;
	if (braced != ecrs.registry.invalidEntity) {
		fp.dynarray.DynamicArray!InitItem items;
		scope(exit) fp.dynarray.free(items);
		collectInitializerItems(state, braced, items);
		if (fp.dynarray.size(items) == 0)
			return emitPureComptimeZero(state, targetType, depth + 1);
		effectiveNode = items[0].initializer;
	}

	immutable emitted = creek.emit_expr.emitRvalue(state, effectiveNode, depth + 1);
	if (!emitted.valid) return doir.core.strings.refused;
	if (emitted.isVoid || emitted.doirName == doir.core.strings.unnamed) {
		cast(void) creek.emit_state.failEmit(state, "cannot initialize comptime local from a `void` expression");
		return doir.core.strings.refused;
	}
	return creek.emit_state.emitConvertValue(state, emitted, targetType);
}


// --- CST initializer list helpers --------------------------------------------

private struct InitItem {
	ecrs.registry.EntityId designation = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId initializer = ecrs.registry.invalidEntity;
}

private struct GlobalInitContext {
	ecrs.registry.EntityId fnTypeEntity = ecrs.registry.invalidEntity;
	doir.core.builders.BlockBuilder bodyBlock;
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) rootArgs;
	uint nextParamIndex = 0;
}

private ecrs.registry.EntityId findBracedInitializer(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.bracedInitializer || rule == rules.designatedBracedInitializer || rule == rules.targetBracedInitializer)
		return node;
	immutable direct = creek.emit_types.findDirectChild(state, node, rules.bracedInitializer);
	if (direct != ecrs.registry.invalidEntity) return direct;
	immutable desig = creek.emit_types.findDirectChild(state, node, rules.designatedBracedInitializer);
	if (desig != ecrs.registry.invalidEntity) return desig;
	return creek.emit_types.findDirectChild(state, node, rules.targetBracedInitializer);
}

private void collectInitializerItems(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId bracedNode, ref fp.dynarray.DynamicArray!InitItem output) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId container = bracedNode;
	immutable innerDesig = creek.emit_types.findDirectChild(state, bracedNode, rules.designatedBracedInitializer);
	if (innerDesig != ecrs.registry.invalidEntity)
		container = innerDesig;
	else {
		immutable listNode = creek.emit_types.findDirectChild(state, bracedNode, rules.initializerList);
		if (listNode != ecrs.registry.invalidEntity) container = listNode;
	}
	ecrs.registry.EntityId pendingDesig = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, container)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.designation) {
			pendingDesig = child;
		} else if (rule == rules.initializer) {
			cast(void) fp.dynarray.pushBack(output, InitItem(pendingDesig, child));
			pendingDesig = ecrs.registry.invalidEntity;
		}
	}
}

private size_t firstArrayDesignatorIndex(ref creek.emit_state.EmitState state, ecrs.registry.EntityId desigNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, desigNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.designator) continue;
		immutable constExpr = creek.emit_types.findDirectChild(state, child, rules.constantExpression);
		if (constExpr == ecrs.registry.invalidEntity) return fp.pointer.notFound;
		auto folded = creek.emit_types.evaluateConstantExpr(state, constExpr, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind == creek.emit_types.ConstantKind.integer && folded.signedValue >= 0)
			return cast(size_t) folded.signedValue;
		return fp.pointer.notFound;
	}
	return fp.pointer.notFound;
}

private bool tryExtractStringInitializer(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId initNode, ref fp.string.String output) @trusted {
	const trimmed = creek.emit_types.cstTrimmedText(state, initNode);
	if (trimmed.length < 2) return false;
	if (trimmed[0] == '"'
		|| (trimmed.length >= 3 && (trimmed[0] == 'u' || trimmed[0] == 'U' || trimmed[0] == 'L') && trimmed[1] == '"')
		|| (trimmed.length >= 4 && trimmed[0] == 'u' && trimmed[1] == '8' && trimmed[2] == '"'))
		return creek.emit_types.decodeAdjacentStrings(state, initNode, output);
	return false;
}


// --- local runtime aggregate initialization ----------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, zero-initializing omitted fields/elements
private struct InitCursorFrame {
	doir.core.strings.StringId slotPtr = doir.core.strings.unnamed;
	creek.types.TypeId typeId = creek.types.invalidType;
	size_t index = 0;
	bool unionWritten = false;
}

private bool isSkippedInitField(ref const creek.types.FieldEntry field) @safe {
	return field.isBackingStorage || (field.bitWidth > 0 && fp.string.size(field.name) == 0);
}

private size_t nextInitRecordField(ref const creek.types.TypeTable types, creek.types.TypeId recordId, size_t startIndex) {
	const fields = fp.dynarray.slice(creek.types.typeOf(types, recordId).fields);
	size_t fieldCursor = startIndex;
	while (fieldCursor < fields.length && isSkippedInitField(fields[fieldCursor]))
		++fieldCursor;
	return fieldCursor;
}

private bool initFrameExhausted(ref const creek.types.TypeTable types, ref const InitCursorFrame frame) {
	const info = creek.types.typeOf(types, frame.typeId);
	if (info.kind == creek.types.TypeKind.array)
		return info.arraySize > 0 && frame.index >= info.arraySize;
	if (info.kind == creek.types.TypeKind.record) {
		if (info.recordKind == creek.types.RecordKind.union_) return frame.unionWritten;
		return nextInitRecordField(types, frame.typeId, frame.index) >= fp.dynarray.size(info.fields);
	}
	return frame.index > 0;
}

private bool shouldElideBracesForItem(ref creek.emit_state.EmitState state, creek.types.TypeId subType, ecrs.registry.EntityId initNode, size_t depth) @trusted {
	if (findBracedInitializer(state, initNode) != ecrs.registry.invalidEntity) return false;
	const info = creek.types.typeOf(*state.types, subType);
	if (info.kind == creek.types.TypeKind.array) {
		if (info.arraySize == 0) return false;
		immutable elemKind = creek.types.typeOf(*state.types, info.inner).kind;
		if (elemKind == creek.types.TypeKind.char_ || elemKind == creek.types.TypeKind.schar || elemKind == creek.types.TypeKind.uchar) {
			fp.string.String probeString;
			scope(exit) fp.string.free(probeString);
			if (tryExtractStringInitializer(state, initNode, probeString)) return false;
		}
		return true;
	}
	if (info.kind == creek.types.TypeKind.record && info.specialRecord == creek.types.SpecialRecordKind.plain && !info.isTaggedUnion) {
		if (nextInitRecordField(*state.types, subType, 0) >= fp.dynarray.size(info.fields)) return false;
		immutable inferred = creek.emit_types.inferExpressionType(state, initNode, depth + 1);
		if (inferred == subType) return false;
		return true;
	}
	return false;
}

private void advanceInitCursorStack(ref const creek.types.TypeTable types, ref InitCursorFrame[16] stack, ref size_t stackLen) {
	while (stackLen > 1 && initFrameExhausted(types, stack[stackLen - 1])) {
		--stackLen;
		if (creek.types.typeOf(types, stack[stackLen - 1].typeId).kind == creek.types.TypeKind.record
			&& creek.types.typeOf(types, stack[stackLen - 1].typeId).recordKind == creek.types.RecordKind.union_)
			stack[stackLen - 1].unionWritten = true;
		else
			++stack[stackLen - 1].index;
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, zero-initializing omitted local fields and elements
/// Zero-initializes local stack slot `slotPtr` of type `varType`.
package bool zeroInitializeLocalSlot(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, size_t depth = 0) {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (kind == creek.types.TypeKind.array) {
		immutable elemCount = creek.types.typeOf(*state.types, varType).arraySize;
		if (elemCount == 0) return true;
		immutable elemType = creek.types.typeOf(*state.types, varType).inner;
		immutable basePtr = decayLocalArraySlot(state, slotPtr, elemType);
		if (basePtr == doir.core.strings.refused) return false;
		foreach (index; 0 .. elemCount) {
			immutable elemPtr = indexLocalPointer(state, basePtr, elemType, index);
			if (elemPtr == doir.core.strings.refused || !zeroInitializeLocalSlot(state, elemPtr, elemType, depth + 1))
				return false;
		}
		return true;
	}
	if (kind == creek.types.TypeKind.record && creek.types.typeOf(*state.types, varType).recordKind == creek.types.RecordKind.union_) {
		immutable unionBytes = creek.types.typeSizeBytes(*state.types, varType);
		if (unionBytes == 0) return true;
		if (!state.emitPureComptime) {
			immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
			immutable rawPtr = creek.emit_state.emitUnaryCall(state, bpDoir, "std.reinterpret_bits", slotPtr);
			immutable zeroByte = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.uchar), 0UL, creek.emit_state.SignKind.positive);
			immutable lenRt = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_), cast(ulong) unionBytes, creek.emit_state.SignKind.positive);
			return creek.emit_state.emitTernaryCall(state, bpDoir, "std.memory.set", rawPtr, zeroByte, lenRt) != doir.core.strings.refused;
		}
		foreach (index; 0 .. fp.dynarray.size(creek.types.typeOf(*state.types, varType).fields)) {
			if (creek.types.typeOf(*state.types, varType).fields[index].bitWidth > 0) continue;
			creek.types.TypeId fieldType = creek.types.invalidType;
			immutable fieldPtr = localFieldPointer(state, slotPtr, varType, index, fieldType);
			if (fieldPtr == doir.core.strings.refused || !zeroInitializeLocalSlot(state, fieldPtr, fieldType, depth + 1))
				return false;
		}
		return true;
	}
	if (kind == creek.types.TypeKind.record || kind == creek.types.TypeKind.slice) {
		immutable fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, varType).fields);
		foreach (index; 0 .. fieldCount) {
			if (creek.types.typeOf(*state.types, varType).fields[index].bitWidth > 0) continue;
			creek.types.TypeId fieldType = creek.types.invalidType;
			immutable fieldPtr = localFieldPointer(state, slotPtr, varType, index, fieldType);
			if (fieldPtr == doir.core.strings.refused || !zeroInitializeLocalSlot(state, fieldPtr, fieldType, depth + 1))
				return false;
		}
		return true;
	}
	return storeLocalZeroScalar(state, slotPtr, varType);
}

private bool storeLocalZeroScalar(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId varType) {
	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	doir.core.strings.StringId zeroVal = doir.core.strings.refused;
	if (kind == creek.types.TypeKind.pointer || kind == creek.types.TypeKind.nullptrT) {
		immutable compNull = creek.emit_state.freshName(state, "_znp_");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.activeBlock, compNull, valDoir, doir.core.strings.intern(*state.strings, "std.pointers.null"), emptyArgs[]) == ecrs.registry.invalidEntity)
			return false;
		zeroVal = creek.emit_state.emitUnaryCall(state, valDoir, "std.comptime_to_runtime", compNull);
	} else if (creek.types.isWideBitInt(*state.types, varType)) {
		creek.emit_types.ConstantValue zeroLit;
		zeroLit.kind = creek.emit_types.ConstantKind.integer;
		zeroLit.typeId = varType;
		zeroVal = creek.emit_bitint.emitBitIntLiteral(state, zeroLit).doirName;
	} else if (creek.types.isComplexKind(kind)) {
		immutable elemType = creek.types.complexElementType(*state.types, varType);
		immutable zElem = creek.emit_state.emitRuntimeFloat(state, elemType, 0.0);
		zeroVal = creek.emit_state.emitBinaryCall(state, valDoir, creek.emit_state.complexOpName(kind, "make"), zElem, zElem);
	} else if (kind == creek.types.TypeKind.vector_) {
		immutable elemType = creek.types.typeOf(*state.types, varType).inner;
		immutable elemKind = creek.types.typeOf(*state.types, elemType).kind;
		immutable zeroElem = creek.types.isFloatKind(elemKind)
			? creek.emit_state.emitRuntimeFloat(state, elemType, 0.0)
			: creek.emit_state.emitRuntimeInteger(state, elemType, 0UL, creek.emit_state.SignKind.positive);
		zeroVal = creek.emit_state.emitUnaryCall(state, valDoir, "std.vector.splat", zeroElem);
	} else if (creek.types.isFloatKind(kind)) {
		zeroVal = creek.emit_state.emitRuntimeFloat(state, varType, 0.0);
	} else {
		zeroVal = creek.emit_state.emitRuntimeInteger(state, varType, 0UL, creek.emit_state.SignKind.positive);
	}
	return creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotPtr, zeroVal) != doir.core.strings.refused;
}

private bool tryEmitLocalCharArrayString(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId arrayType, ecrs.registry.EntityId initNode) {
	immutable elemType = creek.types.typeOf(*state.types, arrayType).inner;
	immutable elemKind = creek.types.typeOf(*state.types, elemType).kind;
	if (elemKind != creek.types.TypeKind.char_ && elemKind != creek.types.TypeKind.schar && elemKind != creek.types.TypeKind.uchar)
		return false;
	fp.string.String decoded;
	scope(exit) fp.string.free(decoded);
	if (!tryExtractStringInitializer(state, initNode, decoded)) return false;

	immutable arrayLen = creek.types.typeOf(*state.types, arrayType).arraySize == 0
		? fp.string.size(decoded) + 1
		: creek.types.typeOf(*state.types, arrayType).arraySize;
	immutable basePtr = decayLocalArraySlot(state, slotPtr, elemType);
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	const bytes = fp.string.slice(decoded);
	foreach (index; 0 .. arrayLen) {
		immutable byteVal = index < bytes.length ? cast(ulong) cast(ubyte) bytes[index] : 0UL;
		immutable elemPtr = indexLocalPointer(state, basePtr, elemType, index);
		immutable rtByte = creek.emit_state.emitRuntimeInteger(state, elemType, byteVal, creek.emit_state.SignKind.positive);
		if (creek.emit_state.emitBinaryCall(state, elemDoir, "std.pointers.store", elemPtr, rtByte) == doir.core.strings.refused) {
			cast(void) creek.emit_state.failEmit(state, "out of memory storing char array string initializer");
			return true;
		}
	}
	return true;
}

private bool emitLocalVectorBracedItems(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId vecType, const(InitItem)[] items, size_t depth) @trusted {
	if (items.length == 0) return true;
	const info = &creek.types.typeOf(*state.types, vecType);
	immutable elemType = info.inner;
	immutable laneCount = info.arraySize;
	if (items.length > laneCount)
		return creek.emit_state.failEmit(state, "excess elements in `creek::Vector` initializer");
	immutable vecDoir = creek.types.ensureDoirType(*state.types, vecType, state.typesBlock, *state.strings);
	if (items.length == 1 && items[0].designation == ecrs.registry.invalidEntity) {
		immutable elemVal = creek.emit_expr.emitRvalue(state, items[0].initializer, depth + 1);
		if (!elemVal.valid) return false;
		immutable conv = creek.emit_state.emitConvertValue(state, elemVal, elemType);
		if (conv == doir.core.strings.refused) return false;
		immutable splatted = creek.emit_state.emitUnaryCall(state, vecDoir, "std.vector.splat", conv);
		return splatted != doir.core.strings.refused
			&& creek.emit_state.emitBinaryCall(state, vecDoir, "std.pointers.store", slotPtr, splatted) != doir.core.strings.refused;
	}
	immutable psType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	auto acc = creek.emit_state.emitUnaryCall(state, vecDoir, "std.pointers.load", slotPtr);
	if (acc == doir.core.strings.refused) return false;
	foreach (index, ref item; items) {
		if (item.designation != ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "designated initializers are not supported on `creek::Vector`");
		immutable itemVal = creek.emit_expr.emitRvalue(state, item.initializer, depth + 1);
		if (!itemVal.valid) return false;
		immutable conv = creek.emit_state.emitConvertValue(state, itemVal, elemType);
		immutable laneIdx = creek.emit_state.emitRuntimeInteger(state, psType, cast(ulong) index, creek.emit_state.SignKind.positive);
		immutable lanePs = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.pointer_sized"), "std.reinterpret_bits", laneIdx);
		if (conv == doir.core.strings.refused || lanePs == doir.core.strings.refused) return false;
		acc = creek.emit_state.emitTernaryCall(state, vecDoir, "std.vector.insert_lane", acc, conv, lanePs);
		if (acc == doir.core.strings.refused) return false;
	}
	return creek.emit_state.emitBinaryCall(state, vecDoir, "std.pointers.store", slotPtr, acc) != doir.core.strings.refused;
}

private bool emitComptimeVectorBraced(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId slotPtr, creek.types.TypeId vecType, const(InitItem)[] items, size_t depth) @trusted {
	if (!zeroInitializeComptimeSlot(state, context, slotPtr, vecType, depth)) return false;
	if (items.length == 0) return true;
	const info = &creek.types.typeOf(*state.types, vecType);
	immutable elemType = info.inner;
	immutable laneCount = info.arraySize;
	if (items.length > laneCount)
		return creek.emit_state.failEmit(state, "excess elements in static `creek::Vector` initializer");
	immutable vecDoir = creek.types.ensureDoirType(*state.types, vecType, state.typesBlock, *state.strings);
	if (items.length == 1 && items[0].designation == ecrs.registry.invalidEntity) {
		immutable elemVal = emitComptimeScalarOrReloc(state, context, elemType, items[0].initializer, depth + 1);
		if (elemVal == doir.core.strings.refused) return false;
		immutable splatName = creek.emit_state.freshName(state, "_cvsp_");
		immutable doir.core.strings.StringId[1] splatArgs = [elemVal];
		immutable doir.core.strings.StringId[2] storeArgs = [slotPtr, splatName];
		return doir.core.builders.pushCall(context.bodyBlock, splatName, vecDoir, doir.core.strings.intern(*state.strings, "std.vector.splat"), splatArgs[]) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, vecDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), storeArgs[]) != ecrs.registry.invalidEntity;
	}
	immutable loadName = creek.emit_state.freshName(state, "_cvld_");
	immutable doir.core.strings.StringId[1] loadArgs = [slotPtr];
	if (doir.core.builders.pushCall(context.bodyBlock, loadName, vecDoir, doir.core.strings.intern(*state.strings, "std.pointers.load"), loadArgs[]) == ecrs.registry.invalidEntity)
		return false;
	doir.core.strings.StringId acc = loadName;
	immutable psDoir = doir.core.strings.intern(*state.strings, "std.pointer_sized");
	foreach (index, ref item; items) {
		immutable elemVal = emitComptimeScalarOrReloc(state, context, elemType, item.initializer, depth + 1);
		if (elemVal == doir.core.strings.refused) return false;
		immutable idxName = creek.emit_state.freshName(state, "_cvidx_");
		immutable nextAcc = creek.emit_state.freshName(state, "_cvins_");
		immutable doir.core.strings.StringId[3] insArgs = [acc, elemVal, idxName];
		if (doir.core.builders.pushConstant(context.bodyBlock, idxName, psDoir, doir.core.components.ast.integerConstant(cast(ulong) index)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(context.bodyBlock, nextAcc, vecDoir, doir.core.strings.intern(*state.strings, "std.vector.insert_lane"), insArgs[]) == ecrs.registry.invalidEntity)
			return false;
		acc = nextAcc;
	}
	immutable doir.core.strings.StringId[2] storeArgs = [slotPtr, acc];
	return doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, vecDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), storeArgs[]) != ecrs.registry.invalidEntity;
}

// bounded: `creek.emit_state.maxEmitDepth`, local braced initializer list
private bool emitLocalBraced(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, ecrs.registry.EntityId bracedNode, size_t depth) @trusted {
	fp.dynarray.DynamicArray!InitItem items;
	scope(exit) fp.dynarray.free(items);
	collectInitializerItems(state, bracedNode, items);
	return emitLocalBracedItems(state, slotPtr, varType, fp.dynarray.slice(items), depth);
}

private bool emitLocalBracedItems(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, const(InitItem)[] items, size_t depth) @trusted {
	if (!zeroInitializeLocalSlot(state, slotPtr, varType, depth))
		return creek.emit_state.failEmit(state, "out of memory zero-initializing local aggregate");

	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (kind == creek.types.TypeKind.slice)
		return emitLocalSliceBracedItems(state, slotPtr, varType, items, depth);
	if (kind == creek.types.TypeKind.vector_)
		return emitLocalVectorBracedItems(state, slotPtr, varType, items, depth);
	if (kind == creek.types.TypeKind.record && creek.types.typeOf(*state.types, varType).recordKind == creek.types.RecordKind.struct_) {
		if (!emitLocalRecordDefaults(state, slotPtr, varType, items, depth))
			return false;
	}
	if (items.length == 0) return true;

	if (kind != creek.types.TypeKind.array && kind != creek.types.TypeKind.record) {
		if (items.length > 1)
			return creek.emit_state.failEmit(state, "excess elements in scalar initializer");
		return emitLocalInitializer(state, slotPtr, varType, items[0].initializer, depth + 1);
	}

	InitCursorFrame[16] stack;
	size_t stackLen = 1;
	stack[0] = InitCursorFrame(slotPtr, varType, 0, false);
	foreach (ref item; items) {
		if (item.designation != ecrs.registry.invalidEntity) {
			if (!emitLocalDesignatedItem(state, slotPtr, varType, item, stack, stackLen, depth + 1)) return false;
			continue;
		}
		if (!emitLocalPositionalItem(state, item.initializer, stack, stackLen, depth + 1)) return false;
	}
	return true;
}

// bounded: `16`, descending positional local initializer items with C23 brace elision
private bool emitLocalPositionalItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId initNode, ref InitCursorFrame[16] stack, ref size_t stackLen, size_t depth) @trusted {
	advanceInitCursorStack(*state.types, stack, stackLen);
	if (initFrameExhausted(*state.types, stack[stackLen - 1]))
		return creek.emit_state.failEmit(state, "excess elements in initializer");
	foreach (descentStep; 0 .. 16) {
		auto frame = &stack[stackLen - 1];
		const frameInfo = creek.types.typeOf(*state.types, frame.typeId);
		if (frameInfo.kind == creek.types.TypeKind.array) {
			immutable elemType = frameInfo.inner;
			immutable basePtr = decayLocalArraySlot(state, frame.slotPtr, elemType);
			immutable elemPtr = indexLocalPointer(state, basePtr, elemType, frame.index);
			if (stackLen < 16 && shouldElideBracesForItem(state, elemType, initNode, depth)) {
				stack[stackLen++] = InitCursorFrame(elemPtr, elemType, 0, false);
				continue;
			}
			if (!emitLocalInitializer(state, elemPtr, elemType, initNode, depth)) return false;
			++frame.index;
			return true;
		}
		immutable fieldIdx = nextInitRecordField(*state.types, frame.typeId, frame.index);
		if (fieldIdx >= fp.dynarray.size(frameInfo.fields))
			return creek.emit_state.failEmit(state, "excess elements in struct initializer");
		const fieldInfo = frameInfo.fields[fieldIdx];
		if (fieldInfo.bitWidth == 0 && stackLen < 16 && shouldElideBracesForItem(state, fieldInfo.fieldType, initNode, depth)) {
			creek.types.TypeId subType = creek.types.invalidType;
			immutable subPtr = localFieldPointer(state, frame.slotPtr, frame.typeId, fieldIdx, subType);
			frame.index = fieldIdx;
			stack[stackLen++] = InitCursorFrame(subPtr, subType, 0, false);
			continue;
		}
		if (!emitLocalRecordFieldInit(state, frame.slotPtr, frame.typeId, fieldIdx, initNode, depth)) return false;
		if (frameInfo.recordKind == creek.types.RecordKind.union_) frame.unionWritten = true;
		else frame.index = fieldIdx + 1;
		return true;
	}
	return creek.emit_state.failEmit(state, "initializer brace elision depth limit exceeded");
}

private bool emitLocalSliceBracedItems(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId sliceType, const(InitItem)[] items, size_t depth) @trusted {
	if (items.length == 0) return true;
	immutable elemType = creek.types.typeOf(*state.types, sliceType).inner;
	immutable arrType = creek.types.makeArray(*state.types, elemType, items.length);
	immutable arrDoir = creek.types.ensureDoirType(*state.types, arrType, state.typesBlock, *state.strings);
	immutable arrPtrType = creek.types.makePointer(*state.types, arrType);
	immutable arrPtrDoir = creek.types.ensureDoirType(*state.types, arrPtrType, state.typesBlock, *state.strings);
	immutable arrSlot = creek.emit_state.freshName(state, "_slarr_");
	immutable doir.core.strings.StringId[1] allocArgs = [arrDoir];
	if (doir.core.builders.pushCall(state.activeBlock, arrSlot, arrPtrDoir, doir.core.strings.intern(*state.strings, "std.stack.allocate"), allocArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating temporary slice backing array");
	immutable basePtr = decayLocalArraySlot(state, arrSlot, elemType);
	foreach (index, ref item; items) {
		if (item.designation != ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "designated initializers are not supported in braced slice literals");
		immutable elemPtr = indexLocalPointer(state, basePtr, elemType, index);
		if (!emitLocalInitializer(state, elemPtr, elemType, item.initializer, depth + 1))
			return false;
	}
	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable lenVal = creek.emit_state.emitRuntimeInteger(state, sizeType, cast(ulong) items.length, creek.emit_state.SignKind.positive);
	creek.types.TypeId ptrFieldType = creek.types.invalidType;
	immutable ptrFieldSlot = localFieldPointer(state, slotPtr, sliceType, 0, ptrFieldType);
	immutable ptrFieldDoir = creek.types.ensureDoirType(*state.types, ptrFieldType, state.typesBlock, *state.strings);
	immutable basePtrType = creek.types.makePointer(*state.types, elemType);
	immutable convertedPtr = creek.emit_state.emitConvert(state, basePtr, basePtrType, ptrFieldType);
	creek.types.TypeId lenFieldType = creek.types.invalidType;
	immutable lenFieldSlot = localFieldPointer(state, slotPtr, sliceType, 1, lenFieldType);
	immutable lenFieldDoir = creek.types.ensureDoirType(*state.types, lenFieldType, state.typesBlock, *state.strings);
	return ptrFieldSlot != doir.core.strings.refused && lenFieldSlot != doir.core.strings.refused
		&& convertedPtr != doir.core.strings.refused
		&& creek.emit_state.emitBinaryCall(state, ptrFieldDoir, "std.pointers.store", ptrFieldSlot, convertedPtr) != doir.core.strings.refused
		&& creek.emit_state.emitBinaryCall(state, lenFieldDoir, "std.pointers.store", lenFieldSlot, lenVal) != doir.core.strings.refused;
}

private void markDirectlyOverriddenRecordFields(ref const creek.emit_state.EmitState state, creek.types.TypeId recordId, const(InitItem)[] items, bool[] overridden) @trusted {
	immutable fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, recordId).fields);
	size_t cursor = 0;
	foreach (ref item; items) {
		if (item.designation != ecrs.registry.invalidEntity) {
			const fieldName = extractSingleFieldDesignator(state, item.designation);
			immutable fieldIndex = fieldName.length > 0 ? creek.types.findField(*state.types, recordId, fieldName) : fp.pointer.notFound;
			if (fieldIndex != fp.pointer.notFound && fieldIndex < overridden.length) {
				overridden[fieldIndex] = true;
				cursor = fieldIndex + 1;
			}
		} else {
			while (cursor < fieldCount && creek.types.typeOf(*state.types, recordId).fields[cursor].isBackingStorage)
				++cursor;
			if (cursor < overridden.length) {
				overridden[cursor] = true;
				++cursor;
			}
		}
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting default struct field values in local braced initializers
private bool emitLocalRecordDefaults(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId recordId, const(InitItem)[] items, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return true;
	immutable fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, recordId).fields);
	fp.dynarray.DynamicArray!bool overridden;
	scope(exit) fp.dynarray.free(overridden);
	foreach (_; 0 .. fieldCount)
		if (!fp.dynarray.pushBack(overridden, false)) return false;
	markDirectlyOverriddenRecordFields(state, recordId, items, fp.dynarray.slice(overridden));
	foreach (index; 0 .. fieldCount) {
		const fieldInfo = creek.types.typeOf(*state.types, recordId).fields[index];
		if (fieldInfo.isBackingStorage || overridden[index]) continue;
		if (fieldInfo.defaultInitNode != ecrs.registry.invalidEntity) {
			immutable savedRoot = state.cstRoot;
			if (fieldInfo.defaultInitCstRoot != ecrs.registry.invalidEntity)
				state.cstRoot = fieldInfo.defaultInitCstRoot;
			scope(exit) state.cstRoot = savedRoot;
			if (!emitLocalRecordFieldInit(state, slotPtr, recordId, index, fieldInfo.defaultInitNode, depth + 1))
				return false;
		} else if (fieldInfo.bitWidth == 0 && creek.types.typeOf(*state.types, fieldInfo.fieldType).kind == creek.types.TypeKind.record
			&& creek.types.typeOf(*state.types, fieldInfo.fieldType).recordKind == creek.types.RecordKind.struct_) {
			creek.types.TypeId subType = creek.types.invalidType;
			immutable subPtr = localFieldPointer(state, slotPtr, recordId, index, subType);
			if (!emitLocalRecordDefaults(state, subPtr, subType, null, depth + 1))
				return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, local designated initializer chain (`.a[2].b = v`)
private bool emitLocalDesignatedItem(ref creek.emit_state.EmitState state, doir.core.strings.StringId rootPtr, creek.types.TypeId rootType, ref const InitItem item, ref InitCursorFrame[16] stack, ref size_t stackLen, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	stackLen = 1;
	stack[0] = InitCursorFrame(rootPtr, rootType, 0, false);
	doir.core.strings.StringId currentPtr = rootPtr;
	creek.types.TypeId currentType = rootType;
	foreach (child; parse.cst.childrenOf(*state.store, item.designation)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.designator) continue;
		immutable idxExpr = creek.emit_types.findDirectChild(state, child, rules.constantExpression);
		if (idxExpr != ecrs.registry.invalidEntity) {
			const arrInfo = creek.types.typeOf(*state.types, currentType);
			if (arrInfo.kind != creek.types.TypeKind.array)
				return creek.emit_state.failEmit(state, "array designator applied to non-array type");
			auto folded = creek.emit_types.evaluateConstantExpr(state, idxExpr, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer || folded.signedValue < 0)
				return creek.emit_state.failEmit(state, "array designator index must be a non-negative integer constant");
			immutable index = cast(size_t) folded.signedValue;
			if (arrInfo.arraySize > 0 && index >= arrInfo.arraySize)
				return creek.emit_state.failEmit(state, "array designator index out of bounds");
			stack[stackLen - 1].index = index;
			immutable elemType = arrInfo.inner;
			immutable basePtr = decayLocalArraySlot(state, currentPtr, elemType);
			currentPtr = indexLocalPointer(state, basePtr, elemType, index);
			currentType = elemType;
			if (stackLen < 16) stack[stackLen++] = InitCursorFrame(currentPtr, currentType, 0, false);
		} else {
			immutable fieldIdent = creek.emit_types.findDirectChild(state, child, rules.identifier);
			const fieldName = creek.emit_types.extractIdentifierText(state, fieldIdent);
			if (creek.types.typeOf(*state.types, currentType).kind != creek.types.TypeKind.record)
				return creek.emit_state.failEmit(state, "field designator applied to non-record type");
			immutable resolved = creek.types.resolvePromotedField(*state.types, currentType, fieldName);
			if (resolved.status == creek.types.FieldLookupStatus.ambiguous)
				return creek.emit_state.failEmit(state, "ambiguous promoted field in designated initializer");
			if (resolved.status != creek.types.FieldLookupStatus.found)
				return creek.emit_state.failEmit(state, "unknown field in designated initializer");
			foreach (hop; 0 .. resolved.stepCount) {
				immutable stepField = resolved.steps[hop];
				immutable isUnionRec = creek.types.typeOf(*state.types, currentType).recordKind == creek.types.RecordKind.union_;
				if (isUnionRec && !zeroInitializeLocalSlot(state, currentPtr, currentType, depth + 1))
					return false;
				stack[stackLen - 1].index = stepField;
				if (hop + 1 == resolved.stepCount && creek.types.typeOf(*state.types, currentType).fields[stepField].bitWidth > 0) {
					if (!emitLocalRecordFieldInit(state, currentPtr, currentType, stepField, item.initializer, depth + 1)) return false;
					if (isUnionRec) stack[stackLen - 1].unionWritten = true;
					else stack[stackLen - 1].index = stepField + 1;
					return true;
				}
				creek.types.TypeId fieldType = creek.types.invalidType;
				currentPtr = localFieldPointer(state, currentPtr, currentType, stepField, fieldType);
				currentType = fieldType;
				if (stackLen < 16) stack[stackLen++] = InitCursorFrame(currentPtr, currentType, 0, false);
			}
		}
	}
	if (!emitLocalInitializer(state, currentPtr, currentType, item.initializer, depth + 1)) return false;
	if (stackLen > 1) {
		--stackLen;
		if (creek.types.typeOf(*state.types, stack[stackLen - 1].typeId).kind == creek.types.TypeKind.record
			&& creek.types.typeOf(*state.types, stack[stackLen - 1].typeId).recordKind == creek.types.RecordKind.union_)
			stack[stackLen - 1].unionWritten = true;
		else
			++stack[stackLen - 1].index;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, initializing one regular or bitfield struct/union member locally
private bool emitLocalRecordFieldInit(ref creek.emit_state.EmitState state, doir.core.strings.StringId recordPtr, creek.types.TypeId recordId, size_t fieldIndex, ecrs.registry.EntityId initNode, size_t depth) {
	const fieldInfo = creek.types.typeOf(*state.types, recordId).fields[fieldIndex];
	if (fieldInfo.bitWidth > 0) {
		creek.types.TypeId backingType = creek.types.invalidType;
		immutable backingPtr = localFieldPointer(state, recordPtr, recordId, fieldInfo.backingFieldIndex, backingType);
		immutable initVal = creek.emit_expr.emitRvalue(state, initNode, depth);
		if (!initVal.valid) return false;
		immutable bfTarget = creek.emit_state.EmittedValue(backingPtr, fieldInfo.fieldType, true, false, backingPtr != doir.core.strings.refused, false, false, true, fieldInfo.bitOffset, fieldInfo.bitWidth, backingType);
		return creek.emit_expr.emitBitfieldStore(state, bfTarget, initVal).valid;
	}
	creek.types.TypeId fieldType = creek.types.invalidType;
	immutable fieldPtr = localFieldPointer(state, recordPtr, recordId, fieldIndex, fieldType);
	return emitLocalInitializer(state, fieldPtr, fieldType, initNode, depth);
}

private doir.core.strings.StringId decayLocalArraySlot(ref creek.emit_state.EmitState state, doir.core.strings.StringId arraySlotPtr, creek.types.TypeId elemType) {
	immutable elemPtrType = creek.types.makePointer(*state.types, elemType);
	immutable elemPtrDoir = creek.types.ensureDoirType(*state.types, elemPtrType, state.typesBlock, *state.strings);
	return creek.emit_state.emitUnaryCall(state, elemPtrDoir, "std.reinterpret_bits", arraySlotPtr);
}

private doir.core.strings.StringId indexLocalPointer(ref creek.emit_state.EmitState state, doir.core.strings.StringId basePtr, creek.types.TypeId elemType, size_t index) {
	if (index == 0) return basePtr;
	immutable elemPtrType = creek.types.makePointer(*state.types, elemType);
	immutable elemPtrDoir = creek.types.ensureDoirType(*state.types, elemPtrType, state.typesBlock, *state.strings);
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable idxVal = creek.emit_state.emitRuntimeInteger(state, u64Id, cast(ulong) index, creek.emit_state.SignKind.positive);
	return creek.emit_state.emitBinaryCall(state, elemPtrDoir, "std.pointers.element_pointer", basePtr, idxVal);
}

private doir.core.strings.StringId localFieldPointer(ref creek.emit_state.EmitState state, doir.core.strings.StringId recordPtr, creek.types.TypeId recordId, size_t fieldIndex, ref creek.types.TypeId fieldTypeOut) {
	fieldTypeOut = creek.types.typeOf(*state.types, recordId).fields[fieldIndex].fieldType;
	immutable isErased = creek.types.typeOf(*state.types, recordId).fields[fieldIndex].erasedPointer;
	immutable fieldPtrType = creek.types.makePointer(*state.types, fieldTypeOut);
	immutable fieldPtrDoir = creek.types.ensureDoirType(*state.types, fieldPtrType, state.typesBlock, *state.strings);
	immutable fieldEntity = creek.emit_state.ensureFieldEntity(state, recordId, fieldIndex);
	if (isErased) {
		immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
		immutable voidPtrPtr = creek.types.makePointer(*state.types, voidPtr);
		immutable voidPtrPtrDoir = creek.types.ensureDoirType(*state.types, voidPtrPtr, state.typesBlock, *state.strings);
		immutable rawAddr = creek.emit_state.emitBinaryCall(state, voidPtrPtrDoir, "std.types.field_pointer", recordPtr, fieldEntity);
		return creek.emit_state.emitUnaryCall(state, fieldPtrDoir, "std.reinterpret_bits", rawAddr);
	}
	return creek.emit_state.emitBinaryCall(state, fieldPtrDoir, "std.types.field_pointer", recordPtr, fieldEntity);
}


// --- comptime global/static initialization & relocations ---------------------

private doir.core.strings.StringId addGlobalInitParam(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId paramTypeDoir, doir.core.strings.StringId rootArgName) {
	fp.string.String paramText;
	scope(exit) fp.string.free(paramText);
	if (!fp.string.concatenate(paramText, "_ga_") || !fp.string.numbers.appendUnsigned(paramText, context.nextParamIndex++))
		return doir.core.strings.refused;
	immutable paramId = doir.core.strings.intern(*state.strings, fp.string.slice(paramText));
	if (doir.core.builders.pushParameter(*state.store, context.fnTypeEntity, paramId, paramTypeDoir) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	if (!fp.dynarray.pushBack(context.rootArgs, rootArgName))
		return doir.core.strings.refused;
	return paramId;
}

// bounded: `creek.emit_state.maxEmitDepth`, comptime initializer lowering into `context.bodyBlock`
private bool emitComptimeIntoSlot(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, ecrs.registry.EntityId initNode, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "static initializer nesting limit exceeded");

	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (creek.types.typeOf(*state.types, varType).specialRecord == creek.types.SpecialRecordKind.lambdaClosure
		&& creek.types.typeOf(*state.types, varType).lambdaCaptureless)
		return true;
	if (kind == creek.types.TypeKind.array && tryEmitComptimeCharArrayString(state, context, slotPtr, varType, initNode))
		return !state.failed;

	immutable braced = findBracedInitializer(state, initNode);
	if (braced != ecrs.registry.invalidEntity)
		return emitComptimeBraced(state, context, slotPtr, varType, braced, depth + 1);
	if (creek.types.isWideBitInt(*state.types, varType)) {
		auto folded = creek.emit_types.evaluateConstantExpr(state, initNode, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind != creek.emit_types.ConstantKind.integer)
			return creek.emit_state.failEmit(state, "non-constant expression in static `_BitInt` initializer");
		return creek.emit_bitint.emitComptimeWideBitIntStore(state, context.bodyBlock, slotPtr, varType, folded);
	}

	doir.core.strings.StringId valName = emitComptimeScalarOrReloc(state, context, varType, initNode, depth + 1);
	if (valName == doir.core.strings.refused && (state.grammar.dialect == creek.driver.Dialect.creek || creek.types.isComplexKind(kind)))
		valName = emitComptimeGeneralExpr(state, context, varType, initNode, depth + 1);
	if (valName == doir.core.strings.refused)
		return state.failed ? false : creek.emit_state.failEmit(state, "non-constant expression in static initializer");
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable storeCallee = doir.core.strings.intern(*state.strings, "std.pointers.store");
	immutable doir.core.strings.StringId[2] storeArgs = [slotPtr, valName];
	return doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, valDoir, storeCallee, storeArgs[]) != ecrs.registry.invalidEntity;
}

private doir.core.strings.StringId emitComptimeGeneralExpr(ref creek.emit_state.EmitState state, ref GlobalInitContext context, creek.types.TypeId targetType, ecrs.registry.EntityId initNode, size_t depth) @trusted {
	immutable savedBlockId = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedInCt = state.inComptimeExpr;
	immutable savedPureCt = state.emitPureComptime;
	immutable savedCtFloor = state.comptimeScopeFloor;
	immutable savedExpected = state.expectedTargetType;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = context.bodyBlock.block;
	state.inFunction = true;
	state.inComptimeExpr = true;
	if (creek.types.isComplexKind(creek.types.typeOf(*state.types, targetType).kind))
		state.emitPureComptime = true;
	state.comptimeScopeFloor = fp.dynarray.size(state.scopes);
	state.expectedTargetType = targetType;
	state.blockTerminated = false;
	scope(exit) {
		state.activeBlock.block = savedBlockId;
		state.inFunction = savedInFn;
		state.inComptimeExpr = savedInCt;
		state.emitPureComptime = savedPureCt;
		state.comptimeScopeFloor = savedCtFloor;
		state.expectedTargetType = savedExpected;
		state.blockTerminated = savedTerm;
	}
	immutable emitted = creek.emit_expr.emitRvalue(state, initNode, depth + 1);
	if (!emitted.valid || emitted.isVoid || emitted.doirName == doir.core.strings.unnamed)
		return doir.core.strings.refused;
	if (creek.types.typeOf(*state.types, targetType).kind == creek.types.TypeKind.slice)
		return creek.emit_lambda.convertArgPreservingFnRef(state, emitted, targetType);
	return creek.emit_state.emitConvertValue(state, emitted, targetType);
}

private bool tryEmitComptimeCharArrayString(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId slotPtr, creek.types.TypeId arrayType, ecrs.registry.EntityId initNode) {
	immutable elemType = creek.types.typeOf(*state.types, arrayType).inner;
	immutable elemKind = creek.types.typeOf(*state.types, elemType).kind;
	if (elemKind != creek.types.TypeKind.char_ && elemKind != creek.types.TypeKind.schar && elemKind != creek.types.TypeKind.uchar)
		return false;
	fp.string.String decoded;
	scope(exit) fp.string.free(decoded);
	if (!tryExtractStringInitializer(state, initNode, decoded)) return false;

	immutable arrayLen = creek.types.typeOf(*state.types, arrayType).arraySize == 0
		? fp.string.size(decoded) + 1
		: creek.types.typeOf(*state.types, arrayType).arraySize;
	immutable basePtr = decayComptimeArraySlot(state, context, slotPtr, elemType);
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	const bytes = fp.string.slice(decoded);
	immutable storeCallee = doir.core.strings.intern(*state.strings, "std.pointers.store");
	foreach (index; 0 .. bytes.length) {
		if (index >= arrayLen) break;
		immutable elemPtr = indexComptimePointer(state, context, basePtr, elemType, index);
		immutable byteName = creek.emit_state.freshName(state, "_cb_");
		if (doir.core.builders.pushConstant(context.bodyBlock, byteName, elemDoir, doir.core.components.ast.integerConstant(cast(ubyte) bytes[index])) == ecrs.registry.invalidEntity)
			return !creek.emit_state.failEmit(state, "out of memory emitting static char byte");
		immutable doir.core.strings.StringId[2] storeArgs = [elemPtr, byteName];
		if (doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, elemDoir, storeCallee, storeArgs[]) == ecrs.registry.invalidEntity)
			return !creek.emit_state.failEmit(state, "out of memory storing static char byte");
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, comptime braced initializer list
private bool emitComptimeBraced(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, ecrs.registry.EntityId bracedNode, size_t depth) @trusted {
	fp.dynarray.DynamicArray!InitItem items;
	scope(exit) fp.dynarray.free(items);
	collectInitializerItems(state, bracedNode, items);

	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (kind == creek.types.TypeKind.slice)
		return emitComptimeSliceBraced(state, context, slotPtr, varType, fp.dynarray.slice(items), depth + 1);
	if (kind == creek.types.TypeKind.vector_)
		return emitComptimeVectorBraced(state, context, slotPtr, varType, fp.dynarray.slice(items), depth + 1);
	if (kind == creek.types.TypeKind.record && creek.types.typeOf(*state.types, varType).recordKind == creek.types.RecordKind.struct_) {
		if (!emitComptimeRecordDefaults(state, context, slotPtr, varType, fp.dynarray.slice(items), depth))
			return false;
	}
	if (fp.dynarray.size(items) == 0) return true;

	if (kind != creek.types.TypeKind.array && kind != creek.types.TypeKind.record) {
		if (fp.dynarray.size(items) > 1)
			return creek.emit_state.failEmit(state, "excess elements in static scalar initializer");
		return emitComptimeIntoSlot(state, context, slotPtr, varType, items[0].initializer, depth + 1);
	}

	InitCursorFrame[16] stack;
	size_t stackLen = 1;
	stack[0] = InitCursorFrame(slotPtr, varType, 0, false);
	bool[64] topWritten = false;
	bool unionTouched = false;
	foreach (ref item; fp.dynarray.slice(items)) {
		if (item.designation != ecrs.registry.invalidEntity) {
			if (!emitComptimeDesignatedItem(state, context, slotPtr, varType, item, stack, stackLen, topWritten, unionTouched, depth + 1)) return false;
			continue;
		}
		if (!emitComptimePositionalItem(state, context, item.initializer, stack, stackLen, topWritten, unionTouched, depth + 1)) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, zeroing a comptime aggregate/scalar slot before a designated overwrite
private bool zeroInitializeComptimeSlot(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	const info = creek.types.typeOf(*state.types, varType);
	if (info.kind == creek.types.TypeKind.array) {
		if (info.arraySize == 0) return true;
		immutable basePtr = decayComptimeArraySlot(state, context, slotPtr, info.inner);
		foreach (i; 0 .. info.arraySize) {
			immutable elemPtr = indexComptimePointer(state, context, basePtr, info.inner, i);
			if (!zeroInitializeComptimeSlot(state, context, elemPtr, info.inner, depth + 1)) return false;
		}
		return true;
	}
	if (info.kind == creek.types.TypeKind.record || info.kind == creek.types.TypeKind.slice) {
		foreach (fieldIndex; 0 .. fp.dynarray.size(info.fields)) {
			if (info.fields[fieldIndex].bitWidth > 0) continue;
			creek.types.TypeId fieldType = creek.types.invalidType;
			immutable fieldPtr = comptimeFieldPointer(state, context, slotPtr, varType, fieldIndex, fieldType);
			if (!zeroInitializeComptimeSlot(state, context, fieldPtr, fieldType, depth + 1)) return false;
		}
		return true;
	}
	if (info.kind == creek.types.TypeKind.vector_) {
		immutable elemType = info.inner;
		immutable elemKind = creek.types.typeOf(*state.types, elemType).kind;
		immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
		immutable zeroElem = creek.emit_state.freshName(state, "_czve_");
		immutable zeroConst = creek.types.isFloatKind(elemKind)
			? doir.core.components.ast.floatConstant(0.0)
			: doir.core.components.ast.integerConstant(0UL);
		immutable splatName = creek.emit_state.freshName(state, "_czv_");
		immutable vecDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
		immutable doir.core.strings.StringId[1] splatArgs = [zeroElem];
		immutable doir.core.strings.StringId[2] storeArgs = [slotPtr, splatName];
		return doir.core.builders.pushConstant(context.bodyBlock, zeroElem, elemDoir, zeroConst) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushCall(context.bodyBlock, splatName, vecDoir, doir.core.strings.intern(*state.strings, "std.vector.splat"), splatArgs[]) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, vecDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), storeArgs[]) != ecrs.registry.invalidEntity;
	}
	if (creek.types.isWideBitInt(*state.types, varType)) {
		creek.emit_types.ConstantValue zeroLit;
		zeroLit.kind = creek.emit_types.ConstantKind.integer;
		zeroLit.typeId = varType;
		return creek.emit_bitint.emitComptimeWideBitIntStore(state, context.bodyBlock, slotPtr, varType, zeroLit);
	}
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	doir.core.strings.StringId zeroId = doir.core.strings.refused;
	if (info.kind == creek.types.TypeKind.pointer || info.kind == creek.types.TypeKind.nullptrT) {
		zeroId = emitComptimeNull(state, context, valDoir);
	} else if (creek.types.isComplexKind(info.kind)) {
		immutable elemType = creek.types.complexElementType(*state.types, varType);
		immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
		immutable zf = creek.emit_state.freshName(state, "_czf_");
		zeroId = creek.emit_state.freshName(state, "_czc_");
		immutable doir.core.strings.StringId[2] mkArgs = [zf, zf];
		if (doir.core.builders.pushConstant(context.bodyBlock, zf, elemDoir, doir.core.components.ast.floatConstant(0.0)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(context.bodyBlock, zeroId, valDoir, doir.core.strings.intern(*state.strings, creek.emit_state.complexOpName(info.kind, "make")), mkArgs[]) == ecrs.registry.invalidEntity)
			return false;
	} else if (creek.types.isFloatKind(info.kind)) {
		zeroId = creek.emit_state.freshName(state, "_czf_");
		if (doir.core.builders.pushConstant(context.bodyBlock, zeroId, valDoir, doir.core.components.ast.floatConstant(0.0)) == ecrs.registry.invalidEntity) return false;
	} else {
		zeroId = creek.emit_state.freshName(state, "_czi_");
		if (doir.core.builders.pushConstant(context.bodyBlock, zeroId, valDoir, doir.core.components.ast.integerConstant(0UL)) == ecrs.registry.invalidEntity) return false;
	}
	immutable doir.core.strings.StringId[2] stArgs = [slotPtr, zeroId];
	return doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, valDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), stArgs[]) != ecrs.registry.invalidEntity;
}

// bounded: `16`, descending positional static initializer items with C23 brace elision
private bool emitComptimePositionalItem(ref creek.emit_state.EmitState state, ref GlobalInitContext context, ecrs.registry.EntityId initNode, ref InitCursorFrame[16] stack, ref size_t stackLen, ref bool[64] topWritten, ref bool unionTouched, size_t depth) @trusted {
	advanceInitCursorStack(*state.types, stack, stackLen);
	if (initFrameExhausted(*state.types, stack[stackLen - 1]))
		return creek.emit_state.failEmit(state, "excess elements in static initializer");
	foreach (descentStep; 0 .. 16) {
		auto frame = &stack[stackLen - 1];
		const frameInfo = creek.types.typeOf(*state.types, frame.typeId);
		if (frameInfo.kind == creek.types.TypeKind.array) {
			immutable elemType = frameInfo.inner;
			immutable basePtr = decayComptimeArraySlot(state, context, frame.slotPtr, elemType);
			immutable elemPtr = indexComptimePointer(state, context, basePtr, elemType, frame.index);
			if (stackLen == 1 && frame.index < 64) topWritten[frame.index] = true;
			if (stackLen < 16 && shouldElideBracesForItem(state, elemType, initNode, depth)) {
				stack[stackLen++] = InitCursorFrame(elemPtr, elemType, 0, false);
				continue;
			}
			if (!emitComptimeIntoSlot(state, context, elemPtr, elemType, initNode, depth)) return false;
			++frame.index;
			return true;
		}
		immutable fieldIdx = nextInitRecordField(*state.types, frame.typeId, frame.index);
		if (fieldIdx >= fp.dynarray.size(frameInfo.fields))
			return creek.emit_state.failEmit(state, "excess elements in static struct initializer");
		const fieldInfo = frameInfo.fields[fieldIdx];
		if (stackLen == 1) {
			if (frameInfo.recordKind == creek.types.RecordKind.union_) unionTouched = true;
			else if (fieldIdx < 64) topWritten[fieldIdx] = true;
		}
		if (fieldInfo.bitWidth == 0 && stackLen < 16 && shouldElideBracesForItem(state, fieldInfo.fieldType, initNode, depth)) {
			creek.types.TypeId subType = creek.types.invalidType;
			immutable subPtr = comptimeFieldPointer(state, context, frame.slotPtr, frame.typeId, fieldIdx, subType);
			frame.index = fieldIdx;
			stack[stackLen++] = InitCursorFrame(subPtr, subType, 0, false);
			continue;
		}
		if (!emitComptimeRecordFieldInit(state, context, frame.slotPtr, frame.typeId, fieldIdx, initNode, depth)) return false;
		if (frameInfo.recordKind == creek.types.RecordKind.union_) frame.unionWritten = true;
		else frame.index = fieldIdx + 1;
		return true;
	}
	return creek.emit_state.failEmit(state, "static initializer brace elision depth limit exceeded");
}

private bool emitComptimeSliceBraced(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId slotPtr, creek.types.TypeId sliceType, const(InitItem)[] items, size_t depth) @trusted {
	if (items.length == 0) return true;
	immutable elemType = creek.types.typeOf(*state.types, sliceType).inner;
	immutable arrType = creek.types.makeArray(*state.types, elemType, items.length);
	immutable arrDoir = creek.types.ensureDoirType(*state.types, arrType, state.typesBlock, *state.strings);
	immutable arrPtrType = creek.types.makePointer(*state.types, arrType);
	immutable arrPtrDoir = creek.types.ensureDoirType(*state.types, arrPtrType, state.typesBlock, *state.strings);
	immutable backingName = creek.emit_state.freshName(state, "_c_sarr_");
	immutable doir.core.strings.StringId[1] allocArgs = [arrDoir];
	if (doir.core.builders.pushCall(state.rootBlock, backingName, arrPtrDoir, doir.core.strings.intern(*state.strings, "std.static.allocate"), allocArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating static slice backing array");
	immutable backingParam = addGlobalInitParam(state, context, arrPtrDoir, backingName);
	if (backingParam == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory binding static slice backing array");
	immutable basePtr = decayComptimeArraySlot(state, context, backingParam, elemType);
	foreach (index, ref item; items) {
		immutable elemPtr = indexComptimePointer(state, context, basePtr, elemType, index);
		if (!emitComptimeIntoSlot(state, context, elemPtr, elemType, item.initializer, depth + 1))
			return false;
	}
	if (creek.types.typeOf(*state.types, sliceType).arrayConstElements) {
		immutable doir.core.strings.StringId[1] freezeArgs = [backingParam];
		if (doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, arrPtrDoir, doir.core.strings.intern(*state.strings, "std.static.freeze_read_only"), freezeArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory freezing static slice backing array");
	}
	immutable sliceDoir = creek.types.ensureDoirType(*state.types, sliceType, state.typesBlock, *state.strings);
	immutable ptrFieldType = creek.types.typeOf(*state.types, sliceType).fields[0].fieldType;
	immutable elemPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, elemType), state.typesBlock, *state.strings);
	immutable fieldPtrDoir = creek.types.ensureDoirType(*state.types, ptrFieldType, state.typesBlock, *state.strings);
	immutable slicePtrVal = castComptimePointer(state, context, basePtr, elemPtrDoir, fieldPtrDoir);
	immutable sizeDoir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	immutable lenConst = creek.emit_state.freshName(state, "_c_slen_");
	immutable sliceVal = creek.emit_state.freshName(state, "_c_sval_");
	immutable doir.core.strings.StringId[2] ctorArgs = [slicePtrVal, lenConst];
	immutable doir.core.strings.StringId[2] storeArgs = [slotPtr, sliceVal];
	return doir.core.builders.pushConstant(context.bodyBlock, lenConst, sizeDoir, doir.core.components.ast.integerConstant(cast(ulong) items.length)) != ecrs.registry.invalidEntity
		&& doir.core.builders.pushCall(context.bodyBlock, sliceVal, sliceDoir, sliceDoir, ctorArgs[]) != ecrs.registry.invalidEntity
		&& doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, sliceDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), storeArgs[]) != ecrs.registry.invalidEntity;
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting default struct field values in static initializers
private bool emitComptimeRecordDefaults(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId slotPtr, creek.types.TypeId recordId, const(InitItem)[] items, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return true;
	immutable fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, recordId).fields);
	fp.dynarray.DynamicArray!bool overridden;
	scope(exit) fp.dynarray.free(overridden);
	foreach (_; 0 .. fieldCount)
		if (!fp.dynarray.pushBack(overridden, false)) return false;
	markDirectlyOverriddenRecordFields(state, recordId, items, fp.dynarray.slice(overridden));
	foreach (index; 0 .. fieldCount) {
		const fieldInfo = creek.types.typeOf(*state.types, recordId).fields[index];
		if (fieldInfo.isBackingStorage || overridden[index]) continue;
		if (fieldInfo.defaultInitNode != ecrs.registry.invalidEntity) {
			immutable savedRoot = state.cstRoot;
			if (fieldInfo.defaultInitCstRoot != ecrs.registry.invalidEntity)
				state.cstRoot = fieldInfo.defaultInitCstRoot;
			scope(exit) state.cstRoot = savedRoot;
			if (!emitComptimeRecordFieldInit(state, context, slotPtr, recordId, index, fieldInfo.defaultInitNode, depth + 1))
				return false;
		} else if (fieldInfo.bitWidth == 0 && creek.types.typeOf(*state.types, fieldInfo.fieldType).kind == creek.types.TypeKind.record
			&& creek.types.typeOf(*state.types, fieldInfo.fieldType).recordKind == creek.types.RecordKind.struct_) {
			creek.types.TypeId subType = creek.types.invalidType;
			immutable subPtr = comptimeFieldPointer(state, context, slotPtr, recordId, index, subType);
			if (!emitComptimeRecordDefaults(state, context, subPtr, subType, null, depth + 1))
				return false;
		}
	}
	return true;
}

private struct ComptimeDesigState {
	doir.core.strings.StringId currentPtr = doir.core.strings.unnamed;
	creek.types.TypeId currentType = creek.types.invalidType;
	bool needClearTarget = false;
	bool firstStep = true;
	bool handledLeafBitfield = false;
}

private bool stepComptimeArrayDesignator(ref creek.emit_state.EmitState state, ref GlobalInitContext context, ecrs.registry.EntityId idxExpr, ref ComptimeDesigState desig, ref InitCursorFrame[16] stack, ref size_t stackLen, ref bool[64] topWritten, size_t depth) @trusted {
	const arrInfo = creek.types.typeOf(*state.types, desig.currentType);
	if (arrInfo.kind != creek.types.TypeKind.array)
		return creek.emit_state.failEmit(state, "static array designator applied to non-array type");
	auto folded = creek.emit_types.evaluateConstantExpr(state, idxExpr, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind != creek.emit_types.ConstantKind.integer || folded.signedValue < 0)
		return creek.emit_state.failEmit(state, "static array designator index must be a non-negative integer constant");
	immutable index = cast(size_t) folded.signedValue;
	if (arrInfo.arraySize > 0 && index >= arrInfo.arraySize)
		return creek.emit_state.failEmit(state, "static array designator index out of bounds");
	if (desig.firstStep && index < 64) { if (topWritten[index]) desig.needClearTarget = true; topWritten[index] = true; }
	stack[stackLen - 1].index = index;
	immutable elemType = arrInfo.inner;
	immutable basePtr = decayComptimeArraySlot(state, context, desig.currentPtr, elemType);
	desig.currentPtr = indexComptimePointer(state, context, basePtr, elemType, index);
	desig.currentType = elemType;
	if (stackLen < 16) stack[stackLen++] = InitCursorFrame(desig.currentPtr, desig.currentType, 0, false);
	return true;
}

private bool stepComptimeFieldDesignator(ref creek.emit_state.EmitState state, ref GlobalInitContext context, ecrs.registry.EntityId child, ref const InitItem item, ref ComptimeDesigState desig, ref InitCursorFrame[16] stack, ref size_t stackLen, ref bool[64] topWritten, ref bool unionTouched, size_t depth) @trusted {
	immutable fieldIdent = creek.emit_types.findDirectChild(state, child, state.grammar.rules.identifier);
	const fieldName = creek.emit_types.extractIdentifierText(state, fieldIdent);
	if (creek.types.typeOf(*state.types, desig.currentType).kind != creek.types.TypeKind.record)
		return creek.emit_state.failEmit(state, "static field designator applied to non-record type");
	immutable resolved = creek.types.resolvePromotedField(*state.types, desig.currentType, fieldName);
	if (resolved.status == creek.types.FieldLookupStatus.ambiguous)
		return creek.emit_state.failEmit(state, "ambiguous promoted field in static designated initializer");
	if (resolved.status != creek.types.FieldLookupStatus.found)
		return creek.emit_state.failEmit(state, "unknown field in static designated initializer");
	foreach (hop; 0 .. resolved.stepCount) {
		immutable stepField = resolved.steps[hop];
		immutable isUnionRec = creek.types.typeOf(*state.types, desig.currentType).recordKind == creek.types.RecordKind.union_;
		if (isUnionRec && ((desig.firstStep && hop == 0 && unionTouched) || !desig.firstStep)) {
			if (!zeroInitializeComptimeSlot(state, context, desig.currentPtr, desig.currentType, depth + 1)) return false;
		}
		if (desig.firstStep && hop == 0) {
			if (isUnionRec) unionTouched = true;
			else if (stepField < 64) { if (topWritten[stepField]) desig.needClearTarget = true; topWritten[stepField] = true; }
		}
		stack[stackLen - 1].index = stepField;
		if (hop + 1 == resolved.stepCount && creek.types.typeOf(*state.types, desig.currentType).fields[stepField].bitWidth > 0) {
			if (!emitComptimeRecordFieldInit(state, context, desig.currentPtr, desig.currentType, stepField, item.initializer, depth + 1)) return false;
			if (isUnionRec) stack[stackLen - 1].unionWritten = true;
			else stack[stackLen - 1].index = stepField + 1;
			desig.handledLeafBitfield = true;
			return true;
		}
		creek.types.TypeId fieldType = creek.types.invalidType;
		desig.currentPtr = comptimeFieldPointer(state, context, desig.currentPtr, desig.currentType, stepField, fieldType);
		desig.currentType = fieldType;
		if (stackLen < 16) stack[stackLen++] = InitCursorFrame(desig.currentPtr, desig.currentType, 0, false);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, comptime designated initializer chain
private bool emitComptimeDesignatedItem(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId rootPtr, creek.types.TypeId rootType, ref const InitItem item, ref InitCursorFrame[16] stack, ref size_t stackLen, ref bool[64] topWritten, ref bool unionTouched, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	stackLen = 1;
	stack[0] = InitCursorFrame(rootPtr, rootType, 0, false);
	auto desig = ComptimeDesigState(rootPtr, rootType, false, true, false);
	foreach (child; parse.cst.childrenOf(*state.store, item.designation)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.designator) continue;
		immutable idxExpr = creek.emit_types.findDirectChild(state, child, rules.constantExpression);
		if (idxExpr != ecrs.registry.invalidEntity) {
			if (!stepComptimeArrayDesignator(state, context, idxExpr, desig, stack, stackLen, topWritten, depth)) return false;
		} else {
			if (!stepComptimeFieldDesignator(state, context, child, item, desig, stack, stackLen, topWritten, unionTouched, depth)) return false;
			if (desig.handledLeafBitfield) return true;
		}
		desig.firstStep = false;
	}
	if (desig.needClearTarget && findBracedInitializer(state, item.initializer) != ecrs.registry.invalidEntity) {
		if (!zeroInitializeComptimeSlot(state, context, desig.currentPtr, desig.currentType, depth + 1)) return false;
	}
	if (!emitComptimeIntoSlot(state, context, desig.currentPtr, desig.currentType, item.initializer, depth + 1)) return false;
	if (stackLen > 1) {
		--stackLen;
		if (creek.types.typeOf(*state.types, stack[stackLen - 1].typeId).kind == creek.types.TypeKind.record
			&& creek.types.typeOf(*state.types, stack[stackLen - 1].typeId).recordKind == creek.types.RecordKind.union_)
			stack[stackLen - 1].unionWritten = true;
		else
			++stack[stackLen - 1].index;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, initializing one regular or bitfield struct/union member at comptime
private bool emitComptimeRecordFieldInit(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId recordPtr, creek.types.TypeId recordId, size_t fieldIndex, ecrs.registry.EntityId initNode, size_t depth) @trusted {
	const fieldInfo = creek.types.typeOf(*state.types, recordId).fields[fieldIndex];
	if (fieldInfo.bitWidth > 0) {
		auto folded = creek.emit_types.evaluateConstantExpr(state, initNode, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind != creek.emit_types.ConstantKind.integer)
			return creek.emit_state.failEmit(state, "static bitfield initializer must be an integer constant");
		creek.types.TypeId backingType = creek.types.invalidType;
		immutable backingPtr = comptimeFieldPointer(state, context, recordPtr, recordId, fieldInfo.backingFieldIndex, backingType);
		immutable u8Type = creek.types.builtinType(*state.types, creek.types.TypeKind.uchar);
		immutable u8Doir = creek.types.ensureDoirType(*state.types, u8Type, state.typesBlock, *state.strings);
		immutable basePtr = decayComptimeArraySlot(state, context, backingPtr, u8Type);
		immutable ulong widthMask = fieldInfo.bitWidth >= 64 ? ~0UL : ((1UL << fieldInfo.bitWidth) - 1UL);
		immutable ulong valBits = creek.types.typeOf(*state.types, fieldInfo.fieldType).kind == creek.types.TypeKind.bool_
			? (folded.signedValue != 0 ? 1UL : 0UL)
			: (cast(ulong) folded.signedValue & widthMask);
		immutable uint byteOff = fieldInfo.bitOffset / 8;
		immutable uint bitInByte = fieldInfo.bitOffset % 8;
		immutable uint spanBytes = (bitInByte + fieldInfo.bitWidth + 7) / 8;
		uint consumed = 0;
		foreach (k; 0 .. spanBytes) {
			immutable uint startBit = k == 0 ? bitInByte : 0;
			immutable uint remBits = fieldInfo.bitWidth - consumed;
			immutable uint bitsHere = (8 - startBit) < remBits ? (8 - startBit) : remBits;
			immutable ubyte byteMask = cast(ubyte) (((1u << bitsHere) - 1u) << startBit);
			immutable ubyte clearMask = cast(ubyte) (~byteMask);
			immutable ubyte orBits = cast(ubyte) ((((valBits >> consumed) & ((1UL << bitsHere) - 1UL)) << startBit) & byteMask);
			immutable elemPtr = indexComptimePointer(state, context, basePtr, u8Type, byteOff + k);
			immutable oldName = creek.emit_state.freshName(state, "_cbo_");
			immutable clearName = creek.emit_state.freshName(state, "_cbc_");
			immutable clearVal = creek.emit_state.freshName(state, "_cbcm_");
			immutable orVal = creek.emit_state.freshName(state, "_cbom_");
			immutable mergedName = creek.emit_state.freshName(state, "_cbm_");
			immutable doir.core.strings.StringId[1] loadArgs = [elemPtr];
			immutable doir.core.strings.StringId[2] andArgs = [oldName, clearVal];
			immutable doir.core.strings.StringId[2] orArgs = [clearName, orVal];
			immutable doir.core.strings.StringId[2] storeArgs = [elemPtr, mergedName];
			if (doir.core.builders.pushCall(context.bodyBlock, oldName, u8Doir, doir.core.strings.intern(*state.strings, "std.pointers.load"), loadArgs[]) == ecrs.registry.invalidEntity
				|| doir.core.builders.pushConstant(context.bodyBlock, clearVal, u8Doir, doir.core.components.ast.integerConstant(clearMask)) == ecrs.registry.invalidEntity
				|| doir.core.builders.pushCall(context.bodyBlock, clearName, u8Doir, doir.core.strings.intern(*state.strings, "std.bitwise_and"), andArgs[]) == ecrs.registry.invalidEntity
				|| doir.core.builders.pushConstant(context.bodyBlock, orVal, u8Doir, doir.core.components.ast.integerConstant(orBits)) == ecrs.registry.invalidEntity
				|| doir.core.builders.pushCall(context.bodyBlock, mergedName, u8Doir, doir.core.strings.intern(*state.strings, "std.bitwise_or"), orArgs[]) == ecrs.registry.invalidEntity
				|| doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, u8Doir, doir.core.strings.intern(*state.strings, "std.pointers.store"), storeArgs[]) == ecrs.registry.invalidEntity)
				return false;
			consumed += bitsHere;
		}
		return true;
	}
	creek.types.TypeId fieldType = creek.types.invalidType;
	immutable fieldPtr = comptimeFieldPointer(state, context, recordPtr, recordId, fieldIndex, fieldType);
	return emitComptimeIntoSlot(state, context, fieldPtr, fieldType, initNode, depth);
}

private doir.core.strings.StringId emitWrappedComptimeInt(ref creek.emit_state.EmitState state, ref GlobalInitContext context, creek.types.TypeId targetType, creek.types.TypeKind targetKind, doir.core.strings.StringId targetDoir, long rawSigned) {
	immutable name = creek.emit_state.freshName(state, "_ci_");
	if (targetKind == creek.types.TypeKind.bool_) {
		immutable boolBits = rawSigned != 0 ? 1UL : 0UL;
		return doir.core.builders.pushConstant(context.bodyBlock, name, targetDoir, doir.core.components.ast.integerConstant(boolBits)) != ecrs.registry.invalidEntity
			? name : doir.core.strings.refused;
	}
	immutable bits = creek.types.integerTypeBits(*state.types, targetType);
	immutable ulong mask = bits >= 64 ? ~0UL : ((1UL << bits) - 1UL);
	immutable ulong wrapped = cast(ulong) rawSigned & mask;
	if (creek.types.isSignedIntegerType(*state.types, targetType)) {
		immutable ulong signBit = 1UL << (bits - 1);
		if ((wrapped & signBit) != 0) {
			immutable ulong mag = (0UL - wrapped) & mask;
			return doir.core.builders.pushConstant(context.bodyBlock, name, targetDoir, doir.core.components.ast.negativeIntegerConstant(mag)) != ecrs.registry.invalidEntity
				? name : doir.core.strings.refused;
		}
	}
	return doir.core.builders.pushConstant(context.bodyBlock, name, targetDoir, doir.core.components.ast.integerConstant(wrapped)) != ecrs.registry.invalidEntity
		? name : doir.core.strings.refused;
}

private doir.core.strings.StringId emitComptimeRealToComplex(ref creek.emit_state.EmitState state, ref GlobalInitContext context, creek.types.TypeId complexType, creek.types.TypeKind complexKind, doir.core.strings.StringId complexDoir, double realVal) {
	immutable elemType = creek.types.complexElementType(*state.types, complexType);
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	immutable reName = creek.emit_state.freshName(state, "_cre_");
	immutable imName = creek.emit_state.freshName(state, "_cim_");
	immutable outName = creek.emit_state.freshName(state, "_cc_");
	immutable doir.core.strings.StringId[2] mkArgs = [reName, imName];
	if (doir.core.builders.pushConstant(context.bodyBlock, reName, elemDoir, doir.core.components.ast.floatConstant(realVal)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(context.bodyBlock, imName, elemDoir, doir.core.components.ast.floatConstant(0.0)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(context.bodyBlock, outName, complexDoir, doir.core.strings.intern(*state.strings, creek.emit_state.complexOpName(complexKind, "make")), mkArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return outName;
}

// bounded: `creek.emit_state.maxEmitDepth`, comptime scalar, string, and relocation value emission
private doir.core.strings.StringId emitComptimeScalarOrReloc(ref creek.emit_state.EmitState state, ref GlobalInitContext context, creek.types.TypeId targetType, ecrs.registry.EntityId exprNode, size_t depth) @trusted {
	immutable targetKind = creek.types.typeOf(*state.types, targetType).kind;
	immutable targetDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	if (targetDoir == doir.core.strings.refused) return doir.core.strings.refused;

	// 1. Try pure constant evaluation (integers, floats, strings, null pointers).
	auto folded = creek.emit_types.evaluateConstantExpr(state, exprNode, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		if ((targetKind == creek.types.TypeKind.pointer || targetKind == creek.types.TypeKind.nullptrT) && folded.signedValue == 0)
			return emitComptimeNull(state, context, targetDoir);
		if (creek.types.isComplexKind(targetKind)) {
			immutable realVal = folded.isUnsigned ? cast(double) cast(ulong) folded.signedValue : cast(double) folded.signedValue;
			return emitComptimeRealToComplex(state, context, targetType, targetKind, targetDoir, realVal);
		}
		if (creek.types.isFloatKind(targetKind)) {
			immutable name = creek.emit_state.freshName(state, "_ci_");
			immutable floatVal = folded.isUnsigned ? cast(double) cast(ulong) folded.signedValue : cast(double) folded.signedValue;
			if (doir.core.builders.pushConstant(context.bodyBlock, name, targetDoir, doir.core.components.ast.floatConstant(floatVal)) == ecrs.registry.invalidEntity)
				return doir.core.strings.refused;
			return name;
		}
		return emitWrappedComptimeInt(state, context, targetType, targetKind, targetDoir, folded.signedValue);
	}
	if (folded.kind == creek.emit_types.ConstantKind.floating) {
		if (targetKind == creek.types.TypeKind.bool_)
			return emitWrappedComptimeInt(state, context, targetType, targetKind, targetDoir, folded.floatValue != 0.0 ? 1L : 0L);
		if (creek.types.isIntegerKind(targetKind)) {
			immutable long intVal = creek.types.isSignedIntegerType(*state.types, targetType) ? cast(long) folded.floatValue : cast(long) cast(ulong) folded.floatValue;
			return emitWrappedComptimeInt(state, context, targetType, targetKind, targetDoir, intVal);
		}
		if (creek.types.isComplexKind(targetKind))
			return emitComptimeRealToComplex(state, context, targetType, targetKind, targetDoir, folded.floatValue);
		immutable name = creek.emit_state.freshName(state, "_cf_");
		immutable useRaw = targetKind == creek.types.TypeKind.ldouble && folded.rawFloatText.length > 0;
		immutable rawId = useRaw ? doir.core.strings.intern(*state.strings, folded.rawFloatText) : doir.core.strings.unnamed;
		if (doir.core.builders.pushConstant(context.bodyBlock, name, targetDoir, doir.core.components.ast.floatConstant(folded.floatValue, rawId)) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return name;
	}
	if (folded.kind == creek.emit_types.ConstantKind.nullPointer) {
		if (targetKind == creek.types.TypeKind.bool_)
			return emitWrappedComptimeInt(state, context, targetType, targetKind, targetDoir, 0L);
		if (targetKind == creek.types.TypeKind.pointer || targetKind == creek.types.TypeKind.nullptrT)
			return emitComptimeNull(state, context, targetDoir);
		cast(void) creek.emit_state.failEmit(state, "cannot initialize non-pointer, non-`bool` static object with `nullptr`");
		return doir.core.strings.refused;
	}
	if (folded.kind == creek.emit_types.ConstantKind.stringBytes && targetKind == creek.types.TypeKind.pointer)
		return emitComptimeStringReloc(state, context, fp.string.slice(folded.textValue), targetDoir);

	// 2. Try symbolic static relocation (`&global`, `&arr[k]`, `fn`, `&fn`, `arr`, captureless lambda).
	if (targetKind == creek.types.TypeKind.pointer) {
		immutable innerType = creek.types.typeOf(*state.types, targetType).inner;
		if (creek.types.typeOf(*state.types, innerType).kind == creek.types.TypeKind.function_) {
			immutable lamNode = findDirectLambdaExpr(state, exprNode, 0);
			if (lamNode != ecrs.registry.invalidEntity)
				return emitComptimeLambdaFnPtrReloc(state, context, lamNode, innerType, targetDoir, depth + 1);
		}
		return emitComptimeAddressReloc(state, context, exprNode, targetDoir, depth + 1);
	}
	return doir.core.strings.refused;
}

// bounded: `32`, unwrapping single-child expression wrappers to detect a captureless lambda initializer
private ecrs.registry.EntityId findDirectLambdaExpr(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return ecrs.registry.invalidEntity;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.lambdaExpression)
		return node;
	const children = parse.cst.childrenOf(*state.store, node);
	if (children.length == 1)
		return findDirectLambdaExpr(state, children[0], depth + 1);
	return ecrs.registry.invalidEntity;
}

private doir.core.strings.StringId emitComptimeLambdaFnPtrReloc(ref creek.emit_state.EmitState state, ref GlobalInitContext context, ecrs.registry.EntityId lamNode, creek.types.TypeId targetFnType, doir.core.strings.StringId targetDoir, size_t depth) @trusted {
	immutable thunkId = creek.emit_lambda.resolveGlobalLambdaCThunk(state, lamNode, targetFnType, depth);
	if (thunkId == doir.core.strings.refused) return doir.core.strings.refused;
	immutable fpType = creek.types.makePointer(*state.types, targetFnType);
	immutable fpDoir = creek.types.ensureDoirType(*state.types, fpType, state.typesBlock, *state.strings);
	immutable rootFpName = creek.emit_state.freshName(state, "_c_lfp_");
	immutable doir.core.strings.StringId[1] addrArgs = [thunkId];
	if (doir.core.builders.pushCall(state.rootBlock, rootFpName, fpDoir, doir.core.strings.intern(*state.strings, "std.functions.address"), addrArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable parameter = addGlobalInitParam(state, context, fpDoir, rootFpName);
	return castComptimePointer(state, context, parameter, fpDoir, targetDoir);
}

private doir.core.strings.StringId emitComptimeNull(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId ptrDoir) {
	immutable name = creek.emit_state.freshName(state, "_cnp_");
	immutable doir.core.strings.StringId[0] emptyArgs;
	if (doir.core.builders.pushCall(context.bodyBlock, name, ptrDoir, doir.core.strings.intern(*state.strings, "std.pointers.null"), emptyArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return name;
}

private doir.core.strings.StringId emitComptimeStringReloc(ref creek.emit_state.EmitState state, ref GlobalInitContext context, const(char)[] decodedText, doir.core.strings.StringId targetDoir) {
	immutable litName = creek.emit_state.freshName(state, "_c_slit_");
	immutable slotName = creek.emit_state.freshName(state, "_c_sptr_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable bytePtrType = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable textId = doir.core.strings.intern(*state.strings, decodedText);
	if (doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(textId)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable allocRo = doir.core.strings.intern(*state.strings, "std.static.allocate_read_only");
	immutable doir.core.strings.StringId[1] roArgs = [litName];
	if (doir.core.builders.pushCall(state.rootBlock, slotName, bytePtrType, allocRo, roArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable parameter = addGlobalInitParam(state, context, bytePtrType, slotName);
	if (parameter == doir.core.strings.refused) return doir.core.strings.refused;
	return castComptimePointer(state, context, parameter, bytePtrType, targetDoir);
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving static address expressions (`&g`, `&arr[k]`, `fn`, `&fn`)
private doir.core.strings.StringId emitComptimeAddressReloc(ref creek.emit_state.EmitState state, ref GlobalInitContext context, ecrs.registry.EntityId node, doir.core.strings.StringId targetDoir, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return doir.core.strings.refused;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const children = parse.cst.childrenOf(*state.store, node);

	if (rule == rules.castExpression && children.length == 2)
		return emitComptimeAddressReloc(state, context, children[1], targetDoir, depth + 1);
	if (rule == rules.unaryExpression && children.length == 2 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == rules.unaryOperator) {
		if (creek.emit_types.cstTrimmedText(state, children[0]) == "&")
			return emitComptimeAddressOf(state, context, children[1], targetDoir, depth + 1);
	}
	if (rule == rules.qualifiedIdentifier)
		return emitComptimeSymbolReloc(state, context, creek.emit_types.extractIdentifierText(state, node), false, targetDoir);
	if (children.length == 1)
		return emitComptimeAddressReloc(state, context, children[0], targetDoir, depth + 1);
	return doir.core.strings.refused;
}

// bounded: `creek.emit_state.maxEmitDepth`, `&sym` and `&arr[const_idx]` static relocations
private doir.core.strings.StringId emitComptimeAddressOf(ref creek.emit_state.EmitState state, ref GlobalInitContext context, ecrs.registry.EntityId node, doir.core.strings.StringId targetDoir, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return doir.core.strings.refused;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const children = parse.cst.childrenOf(*state.store, node);

	if (rule == rules.qualifiedIdentifier)
		return emitComptimeSymbolReloc(state, context, creek.emit_types.extractIdentifierText(state, node), true, targetDoir);
	if (rule == rules.postfixExpression && children.length >= 2) {
		const symName = creek.emit_types.extractIdentifierText(state, children[0]);
		auto sym = creek.emit_state.lookupSymbol(state, symName);
		if (sym !is null && (sym.kind == creek.emit_state.SymbolKind.globalSlot || sym.kind == creek.emit_state.SymbolKind.externGlobal)) {
			if (!creek.emit_state.materializeExternSymbol(state, *sym)) return doir.core.strings.refused;
			immutable symPtrType = creek.types.makePointer(*state.types, sym.typeId);
			immutable symPtrDoir = creek.types.ensureDoirType(*state.types, symPtrType, state.typesBlock, *state.strings);
			immutable rootSym = doir.core.strings.intern(*state.strings, fp.string.slice(sym.doirName));
			doir.core.strings.StringId curPtr = addGlobalInitParam(state, context, symPtrDoir, rootSym);
			creek.types.TypeId curType = sym.typeId;
			foreach (suffix; children[1 .. $]) {
				const text = creek.emit_types.cstTrimmedText(state, suffix);
				if (text.length > 0 && text[0] == '[' && creek.types.typeOf(*state.types, curType).kind == creek.types.TypeKind.array) {
					immutable idxNode = creek.emit_types.findDirectChild(state, suffix, rules.expression);
					auto folded = creek.emit_types.evaluateConstantExpr(state, idxNode, depth + 1);
					scope(exit) creek.emit_types.freeConstantValue(folded);
					if (folded.kind != creek.emit_types.ConstantKind.integer || folded.signedValue < 0)
						return doir.core.strings.refused;
					immutable elemType = creek.types.typeOf(*state.types, curType).inner;
					immutable basePtr = decayComptimeArraySlot(state, context, curPtr, elemType);
					curPtr = indexComptimePointer(state, context, basePtr, elemType, cast(size_t) folded.signedValue);
					curType = elemType;
				} else if (text.length > 0 && text[0] == '.' && creek.types.typeOf(*state.types, curType).kind == creek.types.TypeKind.record) {
					immutable identNode = creek.emit_types.findDirectChild(state, suffix, rules.identifier);
					immutable fieldIndex = creek.types.findField(*state.types, curType, creek.emit_types.extractIdentifierText(state, identNode));
					if (fieldIndex == fp.pointer.notFound) return doir.core.strings.refused;
					creek.types.TypeId nextType = creek.types.invalidType;
					curPtr = comptimeFieldPointer(state, context, curPtr, curType, fieldIndex, nextType);
					curType = nextType;
				} else {
					return doir.core.strings.refused;
				}
			}
			immutable curPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, curType), state.typesBlock, *state.strings);
			return castComptimePointer(state, context, curPtr, curPtrDoir, targetDoir);
		}
	}
	if (children.length == 1)
		return emitComptimeAddressOf(state, context, children[0], targetDoir, depth + 1);
	return doir.core.strings.refused;
}

private doir.core.strings.StringId emitComptimeSymbolReloc(ref creek.emit_state.EmitState state, ref GlobalInitContext context, const(char)[] symName, bool explicitAddressOf, doir.core.strings.StringId targetDoir) {
	auto sym = creek.emit_state.lookupSymbol(state, symName);
	if (sym is null) return doir.core.strings.refused;
	if (!creek.emit_state.materializeExternSymbol(state, *sym)) return doir.core.strings.refused;

	if (sym.kind == creek.emit_state.SymbolKind.functionDecl) {
		immutable fpType = creek.types.makePointer(*state.types, sym.typeId);
		immutable fpDoir = creek.types.ensureDoirType(*state.types, fpType, state.typesBlock, *state.strings);
		immutable rootFpName = creek.emit_state.freshName(state, "_c_fp_addr_");
		immutable fnId = doir.core.strings.intern(*state.strings, fp.string.slice(sym.doirName));
		immutable addrCallee = doir.core.strings.intern(*state.strings, "std.functions.address");
		immutable doir.core.strings.StringId[1] addrArgs = [fnId];
		if (doir.core.builders.pushCall(state.rootBlock, rootFpName, fpDoir, addrCallee, addrArgs[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		immutable parameter = addGlobalInitParam(state, context, fpDoir, rootFpName);
		return castComptimePointer(state, context, parameter, fpDoir, targetDoir);
	}
	if (sym.kind == creek.emit_state.SymbolKind.globalSlot || sym.kind == creek.emit_state.SymbolKind.externGlobal) {
		immutable isArray = creek.types.typeOf(*state.types, sym.typeId).kind == creek.types.TypeKind.array;
		if (!explicitAddressOf && !isArray) return doir.core.strings.refused;
		immutable symPtrType = creek.types.makePointer(*state.types, sym.typeId);
		immutable symPtrDoir = creek.types.ensureDoirType(*state.types, symPtrType, state.typesBlock, *state.strings);
		immutable rootSym = doir.core.strings.intern(*state.strings, fp.string.slice(sym.doirName));
		immutable parameter = addGlobalInitParam(state, context, symPtrDoir, rootSym);
		return castComptimePointer(state, context, parameter, symPtrDoir, targetDoir);
	}
	return doir.core.strings.refused;
}

private doir.core.strings.StringId castComptimePointer(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId sourcePtr, doir.core.strings.StringId fromDoir, doir.core.strings.StringId toDoir) {
	if (sourcePtr == doir.core.strings.refused || fromDoir == toDoir) return sourcePtr;
	immutable name = creek.emit_state.freshName(state, "_cp_");
	immutable callee = doir.core.strings.intern(*state.strings, "std.reinterpret_bits");
	immutable doir.core.strings.StringId[1] arguments = [sourcePtr];
	if (doir.core.builders.pushCall(context.bodyBlock, name, toDoir, callee, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return name;
}

private doir.core.strings.StringId decayComptimeArraySlot(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId arraySlotPtr, creek.types.TypeId elemType) {
	immutable elemPtrType = creek.types.makePointer(*state.types, elemType);
	immutable elemPtrDoir = creek.types.ensureDoirType(*state.types, elemPtrType, state.typesBlock, *state.strings);
	immutable name = creek.emit_state.freshName(state, "_ca_");
	immutable callee = doir.core.strings.intern(*state.strings, "std.reinterpret_bits");
	immutable doir.core.strings.StringId[1] arguments = [arraySlotPtr];
	if (doir.core.builders.pushCall(context.bodyBlock, name, elemPtrDoir, callee, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return name;
}

private doir.core.strings.StringId indexComptimePointer(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId basePtr, creek.types.TypeId elemType, size_t index) {
	if (index == 0) return basePtr;
	immutable elemPtrType = creek.types.makePointer(*state.types, elemType);
	immutable elemPtrDoir = creek.types.ensureDoirType(*state.types, elemPtrType, state.typesBlock, *state.strings);
	immutable idxName = creek.emit_state.freshName(state, "_cidx_");
	immutable ptrSzDoir = doir.core.strings.intern(*state.strings, "std.pointer_sized");
	if (doir.core.builders.pushConstant(context.bodyBlock, idxName, ptrSzDoir, doir.core.components.ast.integerConstant(cast(ulong) index)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable outName = creek.emit_state.freshName(state, "_cel_");
	immutable callee = doir.core.strings.intern(*state.strings, "std.pointers.element_pointer");
	immutable doir.core.strings.StringId[2] arguments = [basePtr, idxName];
	if (doir.core.builders.pushCall(context.bodyBlock, outName, elemPtrDoir, callee, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return outName;
}

private doir.core.strings.StringId comptimeFieldPointer(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId recordPtr, creek.types.TypeId recordId, size_t fieldIndex, ref creek.types.TypeId fieldTypeOut) {
	fieldTypeOut = creek.types.typeOf(*state.types, recordId).fields[fieldIndex].fieldType;
	immutable isErased = creek.types.typeOf(*state.types, recordId).fields[fieldIndex].erasedPointer;
	immutable fieldPtrType = creek.types.makePointer(*state.types, fieldTypeOut);
	immutable fieldPtrDoir = creek.types.ensureDoirType(*state.types, fieldPtrType, state.typesBlock, *state.strings);
	immutable fieldEntity = creek.emit_state.ensureFieldEntity(state, recordId, fieldIndex);
	immutable fpCallee = doir.core.strings.intern(*state.strings, "std.types.field_pointer");
	immutable doir.core.strings.StringId[2] arguments = [recordPtr, fieldEntity];
	if (isErased) {
		immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
		immutable voidPtrPtr = creek.types.makePointer(*state.types, voidPtr);
		immutable voidPtrPtrDoir = creek.types.ensureDoirType(*state.types, voidPtrPtr, state.typesBlock, *state.strings);
		immutable rawName = creek.emit_state.freshName(state, "_crf_");
		if (doir.core.builders.pushCall(context.bodyBlock, rawName, voidPtrPtrDoir, fpCallee, arguments[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return castComptimePointer(state, context, rawName, voidPtrPtrDoir, fieldPtrDoir);
	}
	immutable outName = creek.emit_state.freshName(state, "_cfp_");
	if (doir.core.builders.pushCall(context.bodyBlock, outName, fieldPtrDoir, fpCallee, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return outName;
}


// --- pure-SSA comptime value & record helpers --------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, constructing a pure-SSA zero value or zero-filled record aggregate
private doir.core.strings.StringId emitPureComptimeZero(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return doir.core.strings.refused;
	immutable targetKind = creek.types.typeOf(*state.types, targetType).kind;
	if (targetKind == creek.types.TypeKind.record) {
		immutable recDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
		if (recDoir == doir.core.strings.refused) return doir.core.strings.refused;
		fp.dynarray.DynamicArray!(doir.core.strings.StringId) fieldIds;
		scope(exit) fp.dynarray.free(fieldIds);
		foreach (ref fieldInfo; fp.dynarray.slice(creek.types.typeOf(*state.types, targetType).fields)) {
			if (fieldInfo.bitWidth > 0) continue;
			immutable zeroField = emitPureComptimeZero(state, fieldInfo.fieldType, depth + 1);
			if (zeroField == doir.core.strings.refused || !fp.dynarray.pushBack(fieldIds, zeroField))
				return doir.core.strings.refused;
		}
		immutable aggName = creek.emit_state.freshName(state, "_c_agg_");
		if (doir.core.builders.pushCall(state.activeBlock, aggName, recDoir, recDoir, fp.dynarray.slice(fieldIds)) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return aggName;
	}
	if (targetKind == creek.types.TypeKind.pointer) {
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
		immutable nullName = creek.emit_state.freshName(state, "_c_znp_");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.activeBlock, nullName, ptrDoir, doir.core.strings.intern(*state.strings, "std.pointers.null"), emptyArgs[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return nullName;
	}
	if (creek.types.isFloatKind(targetKind))
		return creek.emit_state.emitRuntimeFloat(state, targetType, 0.0);
	return creek.emit_state.emitRuntimeInteger(state, targetType, 0UL, creek.emit_state.SignKind.positive);
}

// bounded: `creek.emit_state.maxEmitDepth`, constructing a pure-SSA DOIR aggregate (`Rec(f0, f1, ...)`) from a braced initializer
private doir.core.strings.StringId emitPureComptimeRecordBraced(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId bracedNode, size_t depth) @trusted {
	immutable recDoir = creek.types.ensureDoirType(*state.types, recordId, state.typesBlock, *state.strings);
	if (recDoir == doir.core.strings.refused) return doir.core.strings.refused;

	fp.dynarray.DynamicArray!size_t doirFieldIndices;
	scope(exit) fp.dynarray.free(doirFieldIndices);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) fieldValues;
	scope(exit) fp.dynarray.free(fieldValues);
	const recordFields = fp.dynarray.slice(creek.types.typeOf(*state.types, recordId).fields);
	foreach (fieldIndex, ref fieldInfo; recordFields) {
		if (fieldInfo.bitWidth > 0) continue;
		if (!fp.dynarray.pushBack(doirFieldIndices, fieldIndex) || !fp.dynarray.pushBack(fieldValues, doir.core.strings.refused))
			return doir.core.strings.refused;
	}

	fp.dynarray.DynamicArray!InitItem items;
	scope(exit) fp.dynarray.free(items);
	collectInitializerItems(state, bracedNode, items);

	size_t cursor = 0;
	foreach (ref item; fp.dynarray.slice(items)) {
		size_t chosenSlot = fp.pointer.notFound;
		if (item.designation != ecrs.registry.invalidEntity) {
			const fieldName = extractSingleFieldDesignator(state, item.designation);
			immutable foundIndex = fieldName.length > 0 ? creek.types.findField(*state.types, recordId, fieldName) : fp.pointer.notFound;
			if (foundIndex == fp.pointer.notFound) {
				cast(void) creek.emit_state.failEmit(state, "unknown field in comptime designated record initializer");
				return doir.core.strings.refused;
			}
			chosenSlot = mapFieldToDoirSlot(fp.dynarray.slice(doirFieldIndices), foundIndex);
			cursor = chosenSlot == fp.pointer.notFound ? fp.dynarray.size(doirFieldIndices) : chosenSlot + 1;
		} else if (cursor < fp.dynarray.size(doirFieldIndices)) {
			chosenSlot = cursor++;
		}
		if (chosenSlot == fp.pointer.notFound) continue;
		immutable memberType = recordFields[doirFieldIndices[chosenSlot]].fieldType;
		immutable lowered = emitPureComptimeLocalValue(state, memberType, item.initializer, depth + 1);
		if (lowered == doir.core.strings.refused) return doir.core.strings.refused;
		fieldValues[chosenSlot] = lowered;
	}

	foreach (slotIndex; 0 .. fp.dynarray.size(doirFieldIndices)) {
		if (fieldValues[slotIndex] != doir.core.strings.refused) continue;
		immutable memberType = recordFields[doirFieldIndices[slotIndex]].fieldType;
		immutable zeroMember = emitPureComptimeZero(state, memberType, depth + 1);
		if (zeroMember == doir.core.strings.refused) return doir.core.strings.refused;
		fieldValues[slotIndex] = zeroMember;
	}

	immutable aggName = creek.emit_state.freshName(state, "_c_agg_");
	if (doir.core.builders.pushCall(state.activeBlock, aggName, recDoir, recDoir, fp.dynarray.slice(fieldValues)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return aggName;
}

private const(char)[] extractSingleFieldDesignator(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId designationNode) @trusted {
	const rules = &state.grammar.rules;
	const(char)[] found;
	size_t count = 0;
	foreach (child; parse.cst.childrenOf(*state.store, designationNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.designator) continue;
		++count;
		if (count > 1) return null;
		immutable identNode = creek.emit_types.findDirectChild(state, child, rules.identifier);
		if (identNode != ecrs.registry.invalidEntity)
			found = creek.emit_types.extractIdentifierText(state, identNode);
	}
	return count == 1 ? found : null;
}

private size_t mapFieldToDoirSlot(const(size_t)[] doirFieldIndices, size_t fieldIndex) @safe {
	foreach (slotIndex, mapped; doirFieldIndices)
		if (mapped == fieldIndex) return slotIndex;
	return fp.pointer.notFound;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Braced, designated, string-array, and compound-literal initializers infer bounds and lower cleanly.
	static import creek.driver;
	static import creek.emit_stmt;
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

	static immutable string source =
		"struct Pair { int x; int y; };\n" ~
		"int add(int a, int b) { return a + b; }\n" ~
		"const struct Pair g_pair = { .y = 9, .x = 4 };\n" ~
		"int (*const g_fn)(int, int) = &add;\n" ~
		"int main(void) {\n" ~
		"	int arr[] = { [2] = 5, 6 };\n" ~
		"	char msg[] = \"hi\";\n" ~
		"	struct Pair p = (struct Pair){ .x = arr[2], .y = msg[0] };\n" ~
		"	return g_fn(p.x, g_pair.y);\n" ~
		"}\n";
	auto parsed = creek.syntax.grammar.parseInto(grammar, store, source);
	assert(parsed.ok, "initializer fixture parses");
	assert(creek.emit_stmt.emitTranslationUnit(state, parsed.root), "initializer fixture lowers cleanly");
}
