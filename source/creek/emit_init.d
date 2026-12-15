/// Local, compound-literal, and comptime global/static initializer lowering over `libparse` CSTs (`C23 §6.7.10`, `MEM-Static`, `O-Reloc`).
module creek.emit_init;

static import creek.emit_expr;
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
	size_t cursor = 0;
	size_t maxLen = 0;
	foreach (ref item; fp.dynarray.slice(items)) {
		if (item.designation != ecrs.registry.invalidEntity) {
			immutable firstIndex = firstArrayDesignatorIndex(state, item.designation, depth + 1);
			if (firstIndex != fp.pointer.notFound) cursor = firstIndex;
		}
		if (cursor + 1 > maxLen) maxLen = cursor + 1;
		++cursor;
	}
	return maxLen > 0 ? creek.types.makeArray(*state.types, elemType, maxLen) : varType;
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
		immutable loopExpr = findDirectLoopInitializer(state, initNode);
		if (loopExpr != ecrs.registry.invalidEntity) {
			immutable rule = parse.cst.syntaxNodeOf(*state.store, loopExpr).ruleId;
			immutable emitted = rule == state.grammar.rules.labeledExpression
				? creek.emit_stmt.emitLabeledExprValue(state, loopExpr, varType, slotPtr, depth + 1)
				: creek.emit_stmt.emitLoopExprValue(state, loopExpr, null, varType, slotPtr, depth + 1);
			return emitted.valid;
		}
	}

	immutable braced = findBracedInitializer(state, initNode);
	if (braced != ecrs.registry.invalidEntity)
		return emitLocalBraced(state, slotPtr, varType, braced, depth + 1);

	immutable initValue = creek.emit_expr.emitRvalue(state, initNode, depth + 1);
	if (!initValue.valid) return false;
	if (initValue.isVoid || initValue.doirName == doir.core.strings.unnamed)
		return creek.emit_state.failEmit(state, "cannot initialize variable from a `void` expression");
	immutable converted = creek.emit_state.emitConvert(state, initValue.doirName, initValue.typeId, varType);
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	return creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotPtr, converted) != doir.core.strings.refused;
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
	creek.types.TypeId targetType = creek.emit_types.resolveTypeName(state, typeNode, depth + 1);
	if (targetType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "unresolved type in compound literal");
		return creek.emit_state.EmittedValue.init;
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
	immutable slotId = creek.emit_state.freshName(state, "_clit_");
	immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
	immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
	if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory allocating compound literal");
		return creek.emit_state.EmittedValue.init;
	}
	if (!emitLocalBraced(state, slotId, targetType, bracedNode, depth + 1))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(slotId, targetType, true, false, true);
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
bool emitGlobalInitializer(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotName, creek.types.TypeId varType, ecrs.registry.EntityId initNode, FreezeKind freeze, size_t depth = 0) @trusted {
	if (initNode == ecrs.registry.invalidEntity && freeze == FreezeKind.mutable_) return true;

	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable fnTypeName = creek.emit_state.freshName(state, "_c_ginit_t_");
	immutable fnName = creek.emit_state.freshName(state, "_c_ginit_");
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
	return creek.emit_state.emitConvert(state, emitted.doirName, emitted.typeId, targetType);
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
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.bracedInitializer) return node;
	return creek.emit_types.findDirectChild(state, node, rules.bracedInitializer);
}

// bounded: `creek.emit_state.maxEmitDepth`, unwrapping single-child expression wrappers to detect `T a[N] = [lbl:] for/while (...) { ... };`
private ecrs.registry.EntityId findDirectLoopInitializer(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.loopExpression) return node;
	if (rule == rules.labeledExpression) {
		if (creek.emit_types.findDirectChild(state, node, rules.loopExpression) != ecrs.registry.invalidEntity)
			return node;
		return ecrs.registry.invalidEntity;
	}
	const children = parse.cst.childrenOf(*state.store, node);
	if (children.length == 1)
		return findDirectLoopInitializer(state, children[0], depth + 1);
	return ecrs.registry.invalidEntity;
}

private void collectInitializerItems(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId bracedNode, ref fp.dynarray.DynamicArray!InitItem output) @trusted {
	const rules = &state.grammar.rules;
	immutable listNode = creek.emit_types.findDirectChild(state, bracedNode, rules.initializerList);
	if (listNode == ecrs.registry.invalidEntity) return;
	ecrs.registry.EntityId pendingDesig = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, listNode)) {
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
	if (trimmed[0] == '"' || (trimmed.length >= 3 && (trimmed[0] == 'u' || trimmed[0] == 'U' || trimmed[0] == 'L') && trimmed[1] == '"'))
		return creek.emit_types.decodeAdjacentStrings(state, initNode, output);
	return false;
}


// --- local runtime aggregate initialization ----------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, zero-initializing omitted fields/elements
private bool zeroInitializeLocalSlot(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, size_t depth) {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (kind == creek.types.TypeKind.array) {
		immutable elemCount = creek.types.typeOf(*state.types, varType).arraySize == 0 ? 1 : creek.types.typeOf(*state.types, varType).arraySize;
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
	if (kind == creek.types.TypeKind.record) {
		immutable fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, varType).fields);
		immutable limit = creek.types.typeOf(*state.types, varType).recordKind == creek.types.RecordKind.union_
			? (fieldCount > 0 ? 1 : 0)
			: fieldCount;
		foreach (index; 0 .. limit) {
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
	if (kind == creek.types.TypeKind.pointer) {
		immutable compNull = creek.emit_state.freshName(state, "_znp_");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.activeBlock, compNull, valDoir, doir.core.strings.intern(*state.strings, "std.pointers.null"), emptyArgs[]) == ecrs.registry.invalidEntity)
			return false;
		zeroVal = creek.emit_state.emitUnaryCall(state, valDoir, "std.comptime_to_runtime", compNull);
	} else if (creek.types.isComplexKind(kind)) {
		immutable elemType = creek.types.complexElementType(*state.types, varType);
		immutable zElem = creek.emit_state.emitRuntimeFloat(state, elemType, 0.0);
		zeroVal = creek.emit_state.emitBinaryCall(state, valDoir, creek.emit_state.complexOpName(kind, "make"), zElem, zElem);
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

// bounded: `creek.emit_state.maxEmitDepth`, local braced initializer list
private bool emitLocalBraced(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId varType, ecrs.registry.EntityId bracedNode, size_t depth) @trusted {
	if (!zeroInitializeLocalSlot(state, slotPtr, varType, depth))
		return creek.emit_state.failEmit(state, "out of memory zero-initializing local aggregate");

	fp.dynarray.DynamicArray!InitItem items;
	scope(exit) fp.dynarray.free(items);
	collectInitializerItems(state, bracedNode, items);
	if (fp.dynarray.size(items) == 0) return true;

	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (kind != creek.types.TypeKind.array && kind != creek.types.TypeKind.record)
		return emitLocalInitializer(state, slotPtr, varType, items[0].initializer, depth + 1);

	size_t cursor = 0;
	foreach (ref item; fp.dynarray.slice(items)) {
		if (item.designation != ecrs.registry.invalidEntity) {
			if (!emitLocalDesignatedItem(state, slotPtr, varType, item, cursor, depth + 1)) return false;
			continue;
		}
		if (kind == creek.types.TypeKind.array) {
			immutable elemType = creek.types.typeOf(*state.types, varType).inner;
			immutable basePtr = decayLocalArraySlot(state, slotPtr, elemType);
			immutable elemPtr = indexLocalPointer(state, basePtr, elemType, cursor);
			if (!emitLocalInitializer(state, elemPtr, elemType, item.initializer, depth + 1)) return false;
			++cursor;
		} else {
			immutable fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, varType).fields);
			while (cursor < fieldCount && creek.types.typeOf(*state.types, varType).fields[cursor].isBackingStorage)
				++cursor;
			if (cursor >= fieldCount) continue;
			if (!emitLocalRecordFieldInit(state, slotPtr, varType, cursor, item.initializer, depth + 1)) return false;
			++cursor;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, local designated initializer chain (`.a[2].b = v`)
private bool emitLocalDesignatedItem(ref creek.emit_state.EmitState state, doir.core.strings.StringId rootPtr, creek.types.TypeId rootType, ref const InitItem item, ref size_t topCursor, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	doir.core.strings.StringId currentPtr = rootPtr;
	creek.types.TypeId currentType = rootType;
	bool firstStep = true;
	foreach (child; parse.cst.childrenOf(*state.store, item.designation)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.designator) continue;
		immutable idxExpr = creek.emit_types.findDirectChild(state, child, rules.constantExpression);
		if (idxExpr != ecrs.registry.invalidEntity) {
			if (creek.types.typeOf(*state.types, currentType).kind != creek.types.TypeKind.array)
				return creek.emit_state.failEmit(state, "array designator applied to non-array type");
			auto folded = creek.emit_types.evaluateConstantExpr(state, idxExpr, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer || folded.signedValue < 0)
				return creek.emit_state.failEmit(state, "array designator index must be a non-negative integer constant");
			immutable index = cast(size_t) folded.signedValue;
			if (firstStep) topCursor = index + 1;
			immutable elemType = creek.types.typeOf(*state.types, currentType).inner;
			immutable basePtr = decayLocalArraySlot(state, currentPtr, elemType);
			currentPtr = indexLocalPointer(state, basePtr, elemType, index);
			currentType = elemType;
		} else {
			immutable fieldIdent = creek.emit_types.findDirectChild(state, child, rules.identifier);
			const fieldName = creek.emit_types.extractIdentifierText(state, fieldIdent);
			if (creek.types.typeOf(*state.types, currentType).kind != creek.types.TypeKind.record)
				return creek.emit_state.failEmit(state, "field designator applied to non-record type");
			immutable fieldIndex = creek.types.findField(*state.types, currentType, fieldName);
			if (fieldIndex == fp.pointer.notFound)
				return creek.emit_state.failEmit(state, "unknown field in designated initializer");
			if (firstStep) topCursor = fieldIndex + 1;
			if (creek.types.typeOf(*state.types, currentType).fields[fieldIndex].bitWidth > 0)
				return emitLocalRecordFieldInit(state, currentPtr, currentType, fieldIndex, item.initializer, depth + 1);
			creek.types.TypeId fieldType = creek.types.invalidType;
			currentPtr = localFieldPointer(state, currentPtr, currentType, fieldIndex, fieldType);
			currentType = fieldType;
		}
		firstStep = false;
	}
	return emitLocalInitializer(state, currentPtr, currentType, item.initializer, depth + 1);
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
	if (kind == creek.types.TypeKind.array && tryEmitComptimeCharArrayString(state, context, slotPtr, varType, initNode))
		return !state.failed;

	immutable braced = findBracedInitializer(state, initNode);
	if (braced != ecrs.registry.invalidEntity)
		return emitComptimeBraced(state, context, slotPtr, varType, braced, depth + 1);

	immutable valName = emitComptimeScalarOrReloc(state, context, varType, initNode, depth + 1);
	if (valName == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "non-constant expression in static initializer");
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable storeCallee = doir.core.strings.intern(*state.strings, "std.pointers.store");
	immutable doir.core.strings.StringId[2] storeArgs = [slotPtr, valName];
	return doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, valDoir, storeCallee, storeArgs[]) != ecrs.registry.invalidEntity;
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
	if (fp.dynarray.size(items) == 0) return true;

	immutable kind = creek.types.typeOf(*state.types, varType).kind;
	if (kind != creek.types.TypeKind.array && kind != creek.types.TypeKind.record)
		return emitComptimeIntoSlot(state, context, slotPtr, varType, items[0].initializer, depth + 1);

	size_t cursor = 0;
	foreach (ref item; fp.dynarray.slice(items)) {
		if (item.designation != ecrs.registry.invalidEntity) {
			if (!emitComptimeDesignatedItem(state, context, slotPtr, varType, item, cursor, depth + 1)) return false;
			continue;
		}
		if (kind == creek.types.TypeKind.array) {
			immutable elemType = creek.types.typeOf(*state.types, varType).inner;
			immutable basePtr = decayComptimeArraySlot(state, context, slotPtr, elemType);
			immutable elemPtr = indexComptimePointer(state, context, basePtr, elemType, cursor);
			if (!emitComptimeIntoSlot(state, context, elemPtr, elemType, item.initializer, depth + 1)) return false;
			++cursor;
		} else {
			immutable fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, varType).fields);
			while (cursor < fieldCount && creek.types.typeOf(*state.types, varType).fields[cursor].isBackingStorage)
				++cursor;
			if (cursor >= fieldCount) continue;
			if (!emitComptimeRecordFieldInit(state, context, slotPtr, varType, cursor, item.initializer, depth + 1)) return false;
			++cursor;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, comptime designated initializer chain
private bool emitComptimeDesignatedItem(ref creek.emit_state.EmitState state, ref GlobalInitContext context, doir.core.strings.StringId rootPtr, creek.types.TypeId rootType, ref const InitItem item, ref size_t topCursor, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	doir.core.strings.StringId currentPtr = rootPtr;
	creek.types.TypeId currentType = rootType;
	bool firstStep = true;
	foreach (child; parse.cst.childrenOf(*state.store, item.designation)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.designator) continue;
		immutable idxExpr = creek.emit_types.findDirectChild(state, child, rules.constantExpression);
		if (idxExpr != ecrs.registry.invalidEntity) {
			auto folded = creek.emit_types.evaluateConstantExpr(state, idxExpr, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer || folded.signedValue < 0)
				return creek.emit_state.failEmit(state, "static array designator index must be a non-negative integer constant");
			immutable index = cast(size_t) folded.signedValue;
			if (firstStep) topCursor = index + 1;
			immutable elemType = creek.types.typeOf(*state.types, currentType).inner;
			immutable basePtr = decayComptimeArraySlot(state, context, currentPtr, elemType);
			currentPtr = indexComptimePointer(state, context, basePtr, elemType, index);
			currentType = elemType;
		} else {
			immutable fieldIdent = creek.emit_types.findDirectChild(state, child, rules.identifier);
			const fieldName = creek.emit_types.extractIdentifierText(state, fieldIdent);
			immutable fieldIndex = creek.types.findField(*state.types, currentType, fieldName);
			if (fieldIndex == fp.pointer.notFound)
				return creek.emit_state.failEmit(state, "unknown field in static designated initializer");
			if (firstStep) topCursor = fieldIndex + 1;
			if (creek.types.typeOf(*state.types, currentType).fields[fieldIndex].bitWidth > 0)
				return emitComptimeRecordFieldInit(state, context, currentPtr, currentType, fieldIndex, item.initializer, depth + 1);
			creek.types.TypeId fieldType = creek.types.invalidType;
			currentPtr = comptimeFieldPointer(state, context, currentPtr, currentType, fieldIndex, fieldType);
			currentType = fieldType;
		}
		firstStep = false;
	}
	return emitComptimeIntoSlot(state, context, currentPtr, currentType, item.initializer, depth + 1);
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
		immutable backingDoir = creek.types.ensureDoirType(*state.types, backingType, state.typesBlock, *state.strings);
		immutable storageBits = creek.types.scalarBits(creek.types.typeOf(*state.types, backingType).kind);
		immutable ulong widthMask = fieldInfo.bitWidth >= 64 ? ~0UL : ((1UL << fieldInfo.bitWidth) - 1UL);
		immutable ulong shiftedMask = widthMask << fieldInfo.bitOffset;
		immutable ulong clearMask = storageBits == 32 ? ((~shiftedMask) & 0xFFFF_FFFFUL) : (~shiftedMask);
		immutable ulong bitsToOr = (cast(ulong) folded.signedValue & widthMask) << fieldInfo.bitOffset;
		immutable oldName = creek.emit_state.freshName(state, "_cbo_");
		immutable clearName = creek.emit_state.freshName(state, "_cbc_");
		immutable clearVal = creek.emit_state.freshName(state, "_cbcm_");
		immutable orVal = creek.emit_state.freshName(state, "_cbom_");
		immutable mergedName = creek.emit_state.freshName(state, "_cbm_");
		immutable doir.core.strings.StringId[1] loadArgs = [backingPtr];
		immutable doir.core.strings.StringId[2] andArgs = [oldName, clearVal];
		immutable doir.core.strings.StringId[2] orArgs = [clearName, orVal];
		immutable doir.core.strings.StringId[2] storeArgs = [backingPtr, mergedName];
		return doir.core.builders.pushCall(context.bodyBlock, oldName, backingDoir, doir.core.strings.intern(*state.strings, "std.pointers.load"), loadArgs[]) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushConstant(context.bodyBlock, clearVal, backingDoir, doir.core.components.ast.integerConstant(clearMask)) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushCall(context.bodyBlock, clearName, backingDoir, doir.core.strings.intern(*state.strings, "std.bitwise_and"), andArgs[]) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushConstant(context.bodyBlock, orVal, backingDoir, doir.core.components.ast.integerConstant(bitsToOr)) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushCall(context.bodyBlock, mergedName, backingDoir, doir.core.strings.intern(*state.strings, "std.bitwise_or"), orArgs[]) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushCall(context.bodyBlock, doir.core.strings.unnamed, backingDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), storeArgs[]) != ecrs.registry.invalidEntity;
	}
	creek.types.TypeId fieldType = creek.types.invalidType;
	immutable fieldPtr = comptimeFieldPointer(state, context, recordPtr, recordId, fieldIndex, fieldType);
	return emitComptimeIntoSlot(state, context, fieldPtr, fieldType, initNode, depth);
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
		if (targetKind == creek.types.TypeKind.pointer && folded.signedValue == 0)
			return emitComptimeNull(state, context, targetDoir);
		immutable name = creek.emit_state.freshName(state, "_ci_");
		if (creek.types.isFloatKind(targetKind)) {
			immutable floatVal = folded.isUnsigned ? cast(double) cast(ulong) folded.signedValue : cast(double) folded.signedValue;
			if (doir.core.builders.pushConstant(context.bodyBlock, name, targetDoir, doir.core.components.ast.floatConstant(floatVal)) == ecrs.registry.invalidEntity)
				return doir.core.strings.refused;
			return name;
		}
		immutable isNeg = !folded.isUnsigned && folded.signedValue < 0 && creek.types.isSignedKind(targetKind);
		immutable magnitude = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
		immutable constVal = isNeg ? doir.core.components.ast.negativeIntegerConstant(magnitude) : doir.core.components.ast.integerConstant(magnitude);
		if (doir.core.builders.pushConstant(context.bodyBlock, name, targetDoir, constVal) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return name;
	}
	if (folded.kind == creek.emit_types.ConstantKind.floating) {
		immutable name = creek.emit_state.freshName(state, "_cf_");
		immutable useRaw = targetKind == creek.types.TypeKind.ldouble && folded.rawFloatText.length > 0;
		immutable rawId = useRaw ? doir.core.strings.intern(*state.strings, folded.rawFloatText) : doir.core.strings.unnamed;
		if (doir.core.builders.pushConstant(context.bodyBlock, name, targetDoir, doir.core.components.ast.floatConstant(folded.floatValue, rawId)) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return name;
	}
	if (folded.kind == creek.emit_types.ConstantKind.nullPointer)
		return emitComptimeNull(state, context, targetDoir);
	if (folded.kind == creek.emit_types.ConstantKind.stringBytes && targetKind == creek.types.TypeKind.pointer)
		return emitComptimeStringReloc(state, context, fp.string.slice(folded.textValue), targetDoir);

	// 2. Try symbolic static relocation (`&global`, `&arr[k]`, `fn`, `&fn`, `arr`).
	if (targetKind == creek.types.TypeKind.pointer)
		return emitComptimeAddressReloc(state, context, exprNode, targetDoir, depth + 1);
	return doir.core.strings.refused;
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
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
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
	foreach (child; parse.cst.childrenOf(*state.store, designationNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.designator) continue;
		immutable identNode = creek.emit_types.findDirectChild(state, child, rules.identifier);
		if (identNode != ecrs.registry.invalidEntity)
			return creek.emit_types.extractIdentifierText(state, identNode);
	}
	return null;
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
