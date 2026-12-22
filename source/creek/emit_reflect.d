/// Creek ergonomic `constexpr for` ranges & compile-time reflection (`creek::fields`, `creek::enumerators`, `creek::parameters`, `creek::field`) (`CK-Reflect`).
module creek.emit_reflect;

static import creek.emit_comptime;
static import creek.emit_expr;
static import creek.emit_ns;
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
static import fp.string.numbers;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public types & constants ------------------------------------------------

/// Target context where a `constexpr for` range or reflection loop is being unrolled.
enum ReflectLoopContext : ubyte {
	statement = 0, /// Function-body statement block.
	topLevel = 1, /// File-scope `comptime_top_block`.
}


// --- `constexpr for` range & reflection unrolling ----------------------------

// bounded: `4096` iterations, unrolling `constexpr for (Decl : range_or_reflect)` in functions and file scope
/// Unrolls a `for_range_header` inside `constexpr for (...)` at statement or top-level scope (`CK-Reflect`).
///
/// Params:
///   state = Emitter state.
///   rangeHeader = `for_range_header` CST entity.
///   bodyNode = Loop body CST entity (`block_expression`, `statement`, or `comptime_top_block`).
///   context = Statement vs top-level splicing context.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on semantic error or iteration limit overflow.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!unrollComptimeRangeFor(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ReflectLoopContext.statement));
/// ---
bool unrollComptimeRangeFor(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, ecrs.registry.EntityId bodyNode, ReflectLoopContext context, size_t depth = 0) @trusted {
	if (rangeHeader == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return false;
	ComptimeRangeSpec spec;
	if (!parseComptimeRangeHeader(state, rangeHeader, spec, depth + 1)) return false;

	if (spec.kind == ComptimeRangeKind.intRange)
		return runComptimeIntRange(state, spec, bodyNode, context, null, depth + 1);
	if (spec.kind == ComptimeRangeKind.fields)
		return runComptimeFieldsLoop(state, spec, bodyNode, context, null, depth + 1);
	if (spec.kind == ComptimeRangeKind.enumerators)
		return runComptimeEnumsLoop(state, spec, bodyNode, context, null, depth + 1);
	return runComptimeParamsLoop(state, spec, bodyNode, context, null, depth + 1);
}

/// Member-splicing sink parameters forwarded while unrolling `constexpr for` inside a `struct`/`union` body.
struct MemberLoopSink {
	creek.types.TypeId recordId = creek.types.invalidType; /// Enclosing record `TypeId`.
	creek.types.RecordKind recordKind = creek.types.RecordKind.struct_; /// Struct vs union.
	creek.emit_types.BitfieldPackState* packState = null; /// Active bitfield packing cursor; borrowed.
	fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember)* deferredMembers = null; /// Deferred member queue; borrowed.
	long* enumUnionNextTag = null; /// Non-null when splicing `enum_union_member` items inside an `enum union` body; borrowed.
}

// bounded: `4096` iterations, unrolling `constexpr for (Decl : range_or_reflect)` inside a `struct`/`union`
/// Unrolls a `for_range_header` inside a `struct`/`union` `comptime_member_loop` (`CK-Reflect`).
///
/// Params:
///   state = Emitter state.
///   rangeHeader = `for_range_header` CST entity.
///   bodyNode = `comptime_member_block` CST entity.
///   sink = Record member emission target.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// MemberLoopSink sink;
/// assert(!unrollComptimeMemberRangeFor(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, sink));
/// ---
bool unrollComptimeMemberRangeFor(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, ecrs.registry.EntityId bodyNode, ref MemberLoopSink sink, size_t depth = 0) @trusted {
	if (rangeHeader == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return false;
	ComptimeRangeSpec spec;
	if (!parseComptimeRangeHeader(state, rangeHeader, spec, depth + 1)) return false;

	if (spec.kind == ComptimeRangeKind.intRange)
		return runComptimeIntRange(state, spec, bodyNode, ReflectLoopContext.statement, &sink, depth + 1);
	if (spec.kind == ComptimeRangeKind.fields)
		return runComptimeFieldsLoop(state, spec, bodyNode, ReflectLoopContext.statement, &sink, depth + 1);
	if (spec.kind == ComptimeRangeKind.enumerators)
		return runComptimeEnumsLoop(state, spec, bodyNode, ReflectLoopContext.statement, &sink, depth + 1);
	return runComptimeParamsLoop(state, spec, bodyNode, ReflectLoopContext.statement, &sink, depth + 1);
}


// --- reflection metadata member queries (`f.name`, `f.type`, `f.offset`, ...) -

/// Returns true when `sym` is a compile-time reflection handle (`reflectionField`, `reflectionEnum`, or `reflectionParam`).
///
/// Params:
///   sym = Symbol entry to inspect.
///
/// Returns: True if `sym.kind` is one of the three reflection handle kinds.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.SymbolEntry entry;
/// assert(!isReflectionHandle(entry));
/// ---
bool isReflectionHandle(ref const creek.emit_state.SymbolEntry sym) @safe {
	return sym.kind == creek.emit_state.SymbolKind.reflectionField
		|| sym.kind == creek.emit_state.SymbolKind.reflectionEnum
		|| sym.kind == creek.emit_state.SymbolKind.reflectionParam;
}

/// Lowers a reflection property read (`f.name`, `f.offset`, `f.index`, `f.is_using`, `f.entity`, `e.name`, `e.value`, `e.has_payload`, `p.index`, `p.is_constexpr`, `p.name`) into an `EmittedValue` (`CK-Reflect`).
///
/// Params:
///   state = Emitter state.
///   handleSym = Reflection loop variable symbol.
///   propName = Accessed property identifier.
///
/// Returns: Valid `EmittedValue` on success, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry entry;
/// assert(!emitReflectionPropertyValue(state, entry, "name").valid);
/// ---
creek.emit_state.EmittedValue emitReflectionPropertyValue(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry handleSym, const(char)[] propName) @trusted {
	if (!isReflectionHandle(handleSym)) return creek.emit_state.EmittedValue.init;
	if (propName == "entity")
		return emitReflectionEntityValue(state, handleSym);
	if (propName == "type" || propName == "payload_type") {
		cast(void) creek.emit_state.failEmit(state, "reflection `.type` / `.payload_type` is a compile-time type; use in type position, `sizeof(...)`, or `constexpr switch`");
		return creek.emit_state.EmittedValue.init;
	}
	auto folded = evalReflectionPropertyConst(state, handleSym, propName);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.stringBytes) {
		immutable strName = creek.emit_state.emitRuntimeString(state, fp.string.slice(folded.textValue));
		auto strVal = creek.emit_state.EmittedValue(strName, creek.types.makeComptimeString(*state.types), false, false, strName != doir.core.strings.refused);
		strVal.comptimeStringLen = fp.string.size(folded.textValue);
		strVal.isStringLiteral = true;
		return strVal;
	}
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		immutable valType = inferReflectionPropertyType(state, handleSym, propName);
		if (valType == creek.types.invalidType) {
			cast(void) creek.emit_state.failEmit(state, "unknown reflection property");
			return creek.emit_state.EmittedValue.init;
		}
		immutable isSigned = creek.types.isSignedKind(creek.types.typeOf(*state.types, valType).kind);
		immutable isNeg = isSigned && !folded.isUnsigned && folded.signedValue < 0;
		immutable mag = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
		immutable intId = creek.emit_state.emitRuntimeInteger(state, valType, mag, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
		return creek.emit_state.EmittedValue(intId, valType, false, false, intId != doir.core.strings.refused);
	}
	cast(void) creek.emit_state.failEmit(state, "unknown reflection property");
	return creek.emit_state.EmittedValue.init;
}

/// Evaluates a reflection property as a compile-time `ConstantValue` (`name`, `offset`, `index`, `is_using`, `value`, `has_payload`, `is_constexpr`) (`CK-Reflect`).
///
/// Params:
///   state = Emitter state.
///   handleSym = Reflection loop variable symbol.
///   propName = Accessed property identifier.
///
/// Returns: Evaluated `ConstantValue`, or `ConstantKind.invalid` if unknown or type-valued.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry entry;
/// assert(evalReflectionPropertyConst(state, entry, "index").kind == creek.emit_types.ConstantKind.invalid);
/// ---
creek.emit_types.ConstantValue evalReflectionPropertyConst(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry handleSym, const(char)[] propName) {
	if (state.types is null) return creek.emit_types.ConstantValue.init;
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionField)
		return evalFieldPropConst(state, handleSym, propName);
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionEnum)
		return evalEnumPropConst(state, handleSym, propName);
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionParam)
		return evalParamPropConst(state, handleSym, propName);
	return creek.emit_types.ConstantValue.init;
}

private creek.emit_types.ConstantValue evalFieldPropConst(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry handleSym, const(char)[] propName) {
	const recInfo = &creek.types.typeOf(*state.types, handleSym.reflectionOwnerType);
	if (handleSym.reflectionIndex >= fp.dynarray.size(recInfo.fields)) return creek.emit_types.ConstantValue.init;
	const field = &recInfo.fields[handleSym.reflectionIndex];
	if (propName == "name") return makeConstString(fp.string.slice(field.name));
	if (propName == "offset") return makeConstUnsigned(state, creek.types.fieldOffsetBytes(*state.types, handleSym.reflectionOwnerType, handleSym.reflectionIndex));
	if (propName == "index") return makeConstUnsigned(state, handleSym.reflectionLogicalIndex);
	if (propName == "is_using") return makeConstSigned(state, field.isUsing ? 1 : 0);
	return creek.emit_types.ConstantValue.init;
}

private creek.emit_types.ConstantValue evalEnumPropConst(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry handleSym, const(char)[] propName) {
	const enumInfo = &creek.types.typeOf(*state.types, handleSym.reflectionOwnerType);
	if (enumInfo.isTaggedUnion) {
		if (handleSym.reflectionIndex >= fp.dynarray.size(enumInfo.variants)) return creek.emit_types.ConstantValue.init;
		const variant = &enumInfo.variants[handleSym.reflectionIndex];
		if (propName == "name") return makeConstString(fp.string.slice(variant.name));
		if (propName == "value") return makeConstSigned(state, variant.tagValue);
		if (propName == "has_payload") return makeConstSigned(state, variant.hasPayload ? 1 : 0);
		if (propName == "index") return makeConstUnsigned(state, handleSym.reflectionLogicalIndex);
		return creek.emit_types.ConstantValue.init;
	}
	if (handleSym.reflectionIndex >= fp.dynarray.size(enumInfo.enumMembers)) return creek.emit_types.ConstantValue.init;
	const member = &enumInfo.enumMembers[handleSym.reflectionIndex];
	if (propName == "name") return makeConstString(fp.string.slice(member.name));
	if (propName == "value") return makeConstSigned(state, member.value);
	if (propName == "has_payload") return makeConstSigned(state, 0);
	if (propName == "index") return makeConstUnsigned(state, handleSym.reflectionLogicalIndex);
	return creek.emit_types.ConstantValue.init;
}

private creek.emit_types.ConstantValue evalParamPropConst(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry handleSym, const(char)[] propName) {
	const fnInfo = &creek.types.typeOf(*state.types, handleSym.reflectionOwnerType);
	if (handleSym.reflectionIndex >= fp.dynarray.size(fnInfo.parameters)) return creek.emit_types.ConstantValue.init;
	if (propName == "index") return makeConstUnsigned(state, handleSym.reflectionIndex);
	if (propName == "is_constexpr") {
		immutable stage = handleSym.reflectionIndex < fp.dynarray.size(fnInfo.paramStages)
			? fnInfo.paramStages[handleSym.reflectionIndex] : creek.types.ParamStage.runtime_;
		return makeConstSigned(state, stage != creek.types.ParamStage.runtime_ ? 1 : 0);
	}
	if (propName == "name") {
		const paramName = handleSym.reflectionIndex < fp.dynarray.size(fnInfo.paramNames)
			? fp.string.slice(fnInfo.paramNames[handleSym.reflectionIndex]) : "";
		return makeConstString(paramName);
	}
	return creek.emit_types.ConstantValue.init;
}

/// Resolves a type-valued reflection property (`f.type`, `e.payload_type`, `p.type`) into its concrete `TypeId` (`CK-Reflect`).
///
/// Params:
///   state = Emitter state.
///   handleSym = Reflection loop variable symbol.
///   propName = Accessed property identifier.
///
/// Returns: Concrete `TypeId`, or `creek.types.invalidType` if not a type property.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry entry;
/// assert(resolveReflectionPropertyType(state, entry, "type") == creek.types.invalidType);
/// ---
creek.types.TypeId resolveReflectionPropertyType(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry handleSym, const(char)[] propName) {
	if (state.types is null) return creek.types.invalidType;
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionField && propName == "type") {
		const recInfo = &creek.types.typeOf(*state.types, handleSym.reflectionOwnerType);
		if (handleSym.reflectionIndex < fp.dynarray.size(recInfo.fields))
			return recInfo.fields[handleSym.reflectionIndex].fieldType;
	}
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionEnum && propName == "payload_type") {
		const enumInfo = &creek.types.typeOf(*state.types, handleSym.reflectionOwnerType);
		if (enumInfo.isTaggedUnion && handleSym.reflectionIndex < fp.dynarray.size(enumInfo.variants)) {
			const variant = &enumInfo.variants[handleSym.reflectionIndex];
			return variant.hasPayload ? variant.payloadType : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
		}
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	}
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionParam && propName == "type") {
		const fnInfo = &creek.types.typeOf(*state.types, handleSym.reflectionOwnerType);
		if (handleSym.reflectionIndex < fp.dynarray.size(fnInfo.parameters))
			return fnInfo.parameters[handleSym.reflectionIndex];
	}
	return creek.types.invalidType;
}

/// Infers the value `TypeId` of a reflection property read (`f.name`, `f.offset`, `f.index`, `f.is_using`, `f.entity`, `e.value`, etc.).
///
/// Params:
///   state = Emitter state.
///   handleSym = Reflection loop variable symbol.
///   propName = Accessed property identifier.
///
/// Returns: Canonical `TypeId`, or `creek.types.invalidType` if unknown.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry entry;
/// assert(inferReflectionPropertyType(state, entry, "unknown") == creek.types.invalidType);
/// ---
creek.types.TypeId inferReflectionPropertyType(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry handleSym, const(char)[] propName) {
	if (state.types is null) return creek.types.invalidType;
	if (propName == "name") return creek.types.makeComptimeString(*state.types);
	if (propName == "offset" || propName == "index") return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	if (propName == "is_using" || propName == "has_payload" || propName == "is_constexpr") return creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	if (propName == "value") {
		const enumInfo = &creek.types.typeOf(*state.types, handleSym.reflectionOwnerType);
		if (enumInfo.isTaggedUnion && enumInfo.tagEnumType != creek.types.invalidType) return enumInfo.tagEnumType;
		return handleSym.reflectionOwnerType != creek.types.invalidType ? handleSym.reflectionOwnerType : creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	}
	if (propName == "entity" && isReflectionHandle(handleSym))
		return creek.types.makeDoirType(*state.types, "std.meta.entity");
	if (propName == "type" || propName == "payload_type")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.type_);
	return creek.types.invalidType;
}

/// Resolves a postfix expression `f.type` / `e.payload_type` / `p.type` into its concrete `TypeId`, or `invalidType` if not a reflection type property.
///
/// Params:
///   state = Emitter state.
///   node = Candidate `postfix_expression` CST entity.
///
/// Returns: Concrete `TypeId` or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(tryResolveReflectionTypeExpr(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId tryResolveReflectionTypeExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity || state.grammar is null) return creek.types.invalidType;
	const(char)[] raw = creek.emit_types.cstTrimmedText(state, node);
	while (raw.length >= 2 && raw[0] == '(' && raw[$ - 1] == ')') {
		raw = raw[1 .. $ - 1];
		while (raw.length > 0 && (raw[0] == ' ' || raw[0] == '\t' || raw[0] == '\n' || raw[0] == '\r')) raw = raw[1 .. $];
		while (raw.length > 0 && (raw[$ - 1] == ' ' || raw[$ - 1] == '\t' || raw[$ - 1] == '\n' || raw[$ - 1] == '\r')) raw = raw[0 .. $ - 1];
	}
	size_t dotPos = fp.pointer.notFound;
	foreach (position, chByte; raw) {
		if (chByte == '.') {
			if (dotPos != fp.pointer.notFound) return creek.types.invalidType;
			dotPos = position;
		}
	}
	if (dotPos == fp.pointer.notFound || dotPos == 0 || dotPos + 1 >= raw.length)
		return creek.types.invalidType;
	const baseName = raw[0 .. dotPos];
	const propName = raw[dotPos + 1 .. $];
	const sym = creek.emit_state.lookupSymbol(state, baseName);
	if (sym is null || !isReflectionHandle(*sym)) return creek.types.invalidType;
	return resolveReflectionPropertyType(state, *sym, propName);
}


// --- `creek::field(obj_or_ptr, f)` direct & UFCS access ----------------------

/// Lowers `creek::field(obj_or_ptr, f)` or qualified UFCS `obj.creek::field(f)` / `ptr->creek::field(f)` into an addressable qualifier-preserving lvalue (`CK-Reflect`).
///
/// Params:
///   state = Emitter state.
///   receiver = Pre-evaluated object or pointer `EmittedValue`.
///   fieldHandleNode = CST node naming the `reflectionField` loop handle `f`.
///   accessKind = `dot` for value/direct access or `arrow` for pointer dereference (`ptr->creek::field(f)`).
///
/// Returns: Addressable lvalue `EmittedValue` of `f.type` preserving `const`/`mutable`/`volatile`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.emit_ns;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitCreekFieldAccess(state, empty, ecrs.registry.invalidEntity, creek.emit_ns.MemberAccessKind.dot).valid);
/// ---
creek.emit_state.EmittedValue emitCreekFieldAccess(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, ecrs.registry.EntityId fieldHandleNode, creek.emit_ns.MemberAccessKind accessKind) @trusted {
	if (!receiver.valid || fieldHandleNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	const handleName = creek.emit_types.extractIdentifierText(state, fieldHandleNode);
	const handleSym = creek.emit_state.lookupSymbol(state, handleName);
	if (handleSym is null || handleSym.kind != creek.emit_state.SymbolKind.reflectionField) {
		cast(void) creek.emit_state.failEmit(state, "`creek::field` second argument must be a field handle from `creek::fields(T)`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable targetRec = handleSym.reflectionOwnerType;
	immutable fieldIndex = handleSym.reflectionIndex;

	creek.emit_state.EmittedValue baseAddr = receiver;
	creek.types.TypeId actualRec = receiver.typeId;
	bool inheritedVolatile = receiver.isVolatile;
	bool containerConst = receiver.isConst;

	immutable recvKind = creek.types.typeOf(*state.types, receiver.typeId).kind;
	if (accessKind == creek.emit_ns.MemberAccessKind.arrow || recvKind == creek.types.TypeKind.pointer) {
		immutable rval = creek.emit_expr.toRvalue(state, receiver);
		if (!rval.valid || creek.types.typeOf(*state.types, rval.typeId).kind != creek.types.TypeKind.pointer) {
			cast(void) creek.emit_state.failEmit(state, "`->creek::field` requires a pointer to struct or union");
			return creek.emit_state.EmittedValue.init;
		}
		const ptrInfo = creek.types.typeOf(*state.types, rval.typeId);
		actualRec = ptrInfo.inner;
		inheritedVolatile = (cast(ubyte) ptrInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
		containerConst = (cast(ubyte) ptrInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		baseAddr = creek.emit_state.EmittedValue(rval.doirName, actualRec, true, false, true);
	} else if (!receiver.isLvalue) {
		immutable recDoir = creek.emit_state.emitTypeName(state, actualRec);
		immutable recPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, actualRec));
		immutable tempSlot = creek.emit_state.emitUnaryCall(state, recPtrDoir, "std.stack.allocate", recDoir);
		if (tempSlot == doir.core.strings.refused
			|| creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", tempSlot, receiver.doirName) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
		baseAddr = creek.emit_state.EmittedValue(tempSlot, actualRec, true, false, true);
		containerConst = true;
	}

	if (actualRec != targetRec) {
		cast(void) creek.emit_state.failEmit(state, "`creek::field` object type does not match reflected record type");
		return creek.emit_state.EmittedValue.init;
	}
	return creek.emit_expr.emitRecordFieldAddrByIndex(state, baseAddr, targetRec, fieldIndex, creek.emit_expr.FieldAccessQuals(inheritedVolatile, containerConst));
}

/// Infers the `TypeId` of `creek::field(obj, f)` / `obj.creek::field(f)` / `ptr->creek::field(f)` without emitting IR (`CK-Reflect`).
///
/// Params:
///   state = Emitter state.
///   fieldHandleNode = CST node naming the `reflectionField` handle `f`.
///
/// Returns: Field's `TypeId`, or `creek.types.invalidType` if unresolved.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(inferCreekFieldType(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId inferCreekFieldType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId fieldHandleNode) @trusted {
	if (fieldHandleNode == ecrs.registry.invalidEntity) return creek.types.invalidType;
	const handleName = creek.emit_types.extractIdentifierText(state, fieldHandleNode);
	const handleSym = creek.emit_state.lookupSymbol(state, handleName);
	if (handleSym is null || handleSym.kind != creek.emit_state.SymbolKind.reflectionField)
		return creek.types.invalidType;
	return resolveReflectionPropertyType(state, *handleSym, "type");
}


// --- internal helpers: `constexpr for` parsing & unrolling -------------------

private enum ComptimeRangeKind : ubyte {
	intRange = 0,
	fields = 1,
	enumerators = 2,
	params = 3,
}

private struct ComptimeRangeSpec {
	ComptimeRangeKind kind = ComptimeRangeKind.intRange;
	const(char)[] varName;
	creek.types.TypeId varType = creek.types.invalidType;
	creek.types.TypeId targetType = creek.types.invalidType;
	doir.core.strings.StringId ownerDoirName = doir.core.strings.unnamed;
	long lowVal = 0;
	long highVal = 0;
	bool isInclusive = false;
}

private bool parseComptimeRangeHeader(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, ref ComptimeRangeSpec specOut, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId specNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId declNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId iterableNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, rangeHeader)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.declarationSpecifiers) specNode = child;
		else if (rule == rules.declarator) declNode = child;
		else if (rule == rules.rangeIterable) iterableNode = child;
	}
	if (specNode == ecrs.registry.invalidEntity || declNode == ecrs.registry.invalidEntity || iterableNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed `constexpr for` range header");

	immutable declSpec = creek.emit_types.resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!declSpec.ok) return false;
	specOut.varName = extractRangeIdent(state, declNode, 0);
	if (specOut.varName.length == 0)
		return creek.emit_state.failEmit(state, "missing loop variable name in `constexpr for`");
	specOut.varType = declSpec.hasTypeSpec ? declSpec.baseType : creek.types.builtinType(*state.types, creek.types.TypeKind.int_);

	ecrs.registry.EntityId lowNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId highNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId opNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId exprNode = ecrs.registry.invalidEntity;
	foreach (sub; parse.cst.childrenOf(*state.store, iterableNode)) {
		immutable subRule = parse.cst.syntaxNodeOf(*state.store, sub).ruleId;
		if (subRule == rules.rangeForOp) opNode = sub;
		else if (subRule == rules.assignmentExpression) {
			if (lowNode == ecrs.registry.invalidEntity) lowNode = sub;
			else highNode = sub;
		} else if (subRule == rules.expression) {
			exprNode = sub;
		}
	}

	if (opNode != ecrs.registry.invalidEntity) {
		auto lowConst = creek.emit_types.evaluateComptimeOrFold(state, lowNode, specOut.varType, depth + 1);
		auto highConst = creek.emit_types.evaluateComptimeOrFold(state, highNode, specOut.varType, depth + 1);
		scope(exit) {
			creek.emit_types.freeConstantValue(lowConst);
			creek.emit_types.freeConstantValue(highConst);
		}
		if (lowConst.kind != creek.emit_types.ConstantKind.integer || highConst.kind != creek.emit_types.ConstantKind.integer)
			return creek.emit_state.failEmit(state, "`constexpr for` integer range bounds must evaluate at compile time");
		specOut.kind = ComptimeRangeKind.intRange;
		specOut.lowVal = lowConst.signedValue;
		specOut.highVal = highConst.signedValue;
		specOut.isInclusive = creek.emit_types.cstTrimmedText(state, opNode) == "..=";
		return true;
	}
	return parseReflectionIterable(state, exprNode, specOut, depth + 1);
}

private bool parseReflectionIterable(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, ref ComptimeRangeSpec specOut, size_t depth) @trusted {
	ecrs.registry.EntityId calleeNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId callSuffix = ecrs.registry.invalidEntity;
	if (!unwrapCallParts(state, exprNode, calleeNode, callSuffix, 0))
		return creek.emit_state.failEmit(state, "`constexpr for` expects `lo..<hi`, `lo..=hi`, `creek::fields(T)`, `creek::enumerators(E)`, or `creek::parameters(fn)`");
	const calleeName = creek.emit_types.cstTrimmedText(state, calleeNode);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodesReflect(state, callSuffix, argNodes, 0);
	if (fp.dynarray.size(argNodes) != 1)
		return creek.emit_state.failEmit(state, "reflection iterable expects exactly one argument");
	immutable argNode = argNodes[0];

	const calleeLeaf = creek.emit_ns.matchCreekBuiltinLeaf(state, calleeName);
	if (calleeLeaf == "fields") {
		immutable resolved = creek.emit_comptime.resolveTypeExpression(state, argNode, depth + 1);
		if (resolved == creek.types.invalidType || creek.types.typeOf(*state.types, resolved).kind != creek.types.TypeKind.record)
			return creek.emit_state.failEmit(state, "`creek::fields(T)` requires a complete `struct` or `union` type");
		specOut.kind = ComptimeRangeKind.fields;
		specOut.targetType = resolved;
		return true;
	}
	if (calleeLeaf == "enumerators") {
		immutable resolved = creek.emit_comptime.resolveTypeExpression(state, argNode, depth + 1);
		if (resolved == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "`creek::enumerators(E)` requires an `enum` or `enum union` type");
		const info = &creek.types.typeOf(*state.types, resolved);
		if (!info.isTaggedUnion && fp.dynarray.size(info.enumMembers) == 0 && !info.isEnumTag)
			return creek.emit_state.failEmit(state, "`creek::enumerators(E)` requires an `enum` or `enum union` type");
		specOut.kind = ComptimeRangeKind.enumerators;
		specOut.targetType = resolved;
		return true;
	}
	if (calleeLeaf == "parameters") {
		creek.types.TypeId fnType = creek.types.invalidType;
		const fnName = creek.emit_types.extractIdentifierText(state, argNode);
		if (const sym = creek.emit_state.lookupSymbol(state, fnName)) {
			if (sym.typeId != creek.types.invalidType && creek.types.typeOf(*state.types, sym.typeId).kind == creek.types.TypeKind.function_) {
				fnType = sym.typeId;
				const doirStr = fp.string.slice(sym.doirName);
				if (doirStr.length > 0)
					specOut.ownerDoirName = doir.core.strings.intern(*state.strings, doirStr);
			}
		}
		if (fnType == creek.types.invalidType) {
			immutable resolved = creek.emit_comptime.resolveTypeExpression(state, argNode, depth + 1);
			if (resolved != creek.types.invalidType && creek.types.typeOf(*state.types, resolved).kind == creek.types.TypeKind.function_)
				fnType = resolved;
		}
		if (fnType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "`creek::parameters(fn)` requires a function or function type");
		specOut.kind = ComptimeRangeKind.params;
		specOut.targetType = fnType;
		return true;
	}
	return creek.emit_state.failEmit(state, "unsupported iterable in `constexpr for`");
}

private bool runComptimeIntRange(ref creek.emit_state.EmitState state, ref const ComptimeRangeSpec spec, ecrs.registry.EntityId bodyNode, ReflectLoopContext context, MemberLoopSink* memberSink, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	enum size_t maxUnroll = 4096;
	long current = spec.lowVal;
	size_t count = 0;
	while (spec.isInclusive ? (current <= spec.highVal) : (current < spec.highVal)) {
		if (count++ >= maxUnroll)
			return creek.emit_state.failEmit(state, "`constexpr for` exceeded 4096 compile-time unroll limit");
		if (!bindComptimeIntVar(state, spec.varName, spec.varType, current)) return false;
		if (!emitOneUnrolledBody(state, bodyNode, context, memberSink, depth + 1)) return false;
		++current;
	}
	return true;
}

private bool runComptimeFieldsLoop(ref creek.emit_state.EmitState state, ref const ComptimeRangeSpec spec, ecrs.registry.EntityId bodyNode, ReflectLoopContext context, MemberLoopSink* memberSink, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	immutable totalFields = fp.dynarray.size(creek.types.typeOf(*state.types, spec.targetType).fields);
	size_t logicalIdx = 0;
	foreach (physicalIdx; 0 .. totalFields) {
		if (creek.types.typeOf(*state.types, spec.targetType).fields[physicalIdx].isBackingStorage)
			continue;
		if (!bindReflectionHandle(state, spec.varName, creek.emit_state.SymbolKind.reflectionField, spec.targetType, physicalIdx, logicalIdx++))
			return false;
		if (!emitOneUnrolledBody(state, bodyNode, context, memberSink, depth + 1)) return false;
	}
	return true;
}

private bool runComptimeEnumsLoop(ref creek.emit_state.EmitState state, ref const ComptimeRangeSpec spec, ecrs.registry.EntityId bodyNode, ReflectLoopContext context, MemberLoopSink* memberSink, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	immutable isTagged = creek.types.typeOf(*state.types, spec.targetType).isTaggedUnion;
	immutable count = isTagged
		? fp.dynarray.size(creek.types.typeOf(*state.types, spec.targetType).variants)
		: fp.dynarray.size(creek.types.typeOf(*state.types, spec.targetType).enumMembers);
	foreach (index; 0 .. count) {
		if (!bindReflectionHandle(state, spec.varName, creek.emit_state.SymbolKind.reflectionEnum, spec.targetType, index, index))
			return false;
		if (!emitOneUnrolledBody(state, bodyNode, context, memberSink, depth + 1)) return false;
	}
	return true;
}

private bool runComptimeParamsLoop(ref creek.emit_state.EmitState state, ref const ComptimeRangeSpec spec, ecrs.registry.EntityId bodyNode, ReflectLoopContext context, MemberLoopSink* memberSink, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	immutable count = fp.dynarray.size(creek.types.typeOf(*state.types, spec.targetType).parameters);
	foreach (index; 0 .. count) {
		if (!bindReflectionHandle(state, spec.varName, creek.emit_state.SymbolKind.reflectionParam, spec.targetType, index, index, spec.ownerDoirName))
			return false;
		if (!emitOneUnrolledBody(state, bodyNode, context, memberSink, depth + 1)) return false;
	}
	return true;
}

private bool emitOneUnrolledBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bodyNode, ReflectLoopContext context, MemberLoopSink* memberSink, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (memberSink !is null) {
		if (memberSink.enumUnionNextTag !is null) {
			foreach (member; parse.cst.childrenOf(*state.store, bodyNode)) {
				if (parse.cst.syntaxNodeOf(*state.store, member).ruleId == rules.enumUnionMember) {
					if (!creek.emit_slice.collectOneEnumUnionMember(state, memberSink.recordId, member, *memberSink.enumUnionNextTag, *memberSink.deferredMembers, depth))
						return false;
				}
			}
			return true;
		}
		foreach (member; parse.cst.childrenOf(*state.store, bodyNode)) {
			if (parse.cst.syntaxNodeOf(*state.store, member).ruleId == rules.memberDeclaration) {
				if (!creek.emit_types.emitRecordMemberNode(state, memberSink.recordId, memberSink.recordKind, member, *memberSink.packState, depth, memberSink.deferredMembers))
					return false;
			}
		}
		return true;
	}
	if (context == ReflectLoopContext.topLevel) {
		foreach (ext; parse.cst.childrenOf(*state.store, bodyNode)) {
			if (parse.cst.syntaxNodeOf(*state.store, ext).ruleId == rules.externalDeclaration) {
				if (!creek.emit_stmt.emitExternalDeclarationNode(state, ext)) return false;
			}
		}
		return true;
	}
	return creek.emit_stmt.emitStatementNode(state, bodyNode, depth);
}

private bool bindComptimeIntVar(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId iterType, long value) {
	creek.emit_state.SymbolEntry entry;
	const copy = fp.string.clone(nameSlice);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory binding constexpr loop variable");
	entry.name = cast(fp.string.String) copy.get;
	entry.typeId = iterType;
	entry.kind = creek.emit_state.SymbolKind.comptimeConstant;
	entry.isConst = true;
	entry.hasConstexprValue = true;
	entry.doirMaterialized = true;
	entry.constantValue = value;
	entry.isUnsignedConstant = !creek.types.isSignedKind(creek.types.typeOf(*state.types, iterType).kind);
	return creek.emit_state.registerLexicalSymbol(state, entry) !is null;
}

private creek.emit_state.EmittedValue emitReflectionEntityValue(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry handleSym) {
	immutable metaEntType = creek.types.makeDoirType(*state.types, "std.meta.entity");
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionField) {
		immutable entId = creek.emit_state.ensureFieldEntity(state, handleSym.reflectionOwnerType, handleSym.reflectionIndex);
		return entId != doir.core.strings.refused ? creek.emit_state.EmittedValue(entId, metaEntType, false, false, true) : creek.emit_state.EmittedValue.init;
	}
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionEnum) {
		immutable entId = creek.emit_state.ensureEnumMemberEntity(state, handleSym.reflectionOwnerType, handleSym.reflectionIndex);
		return entId != doir.core.strings.refused ? creek.emit_state.EmittedValue(entId, metaEntType, false, false, true) : creek.emit_state.EmittedValue.init;
	}
	if (handleSym.kind == creek.emit_state.SymbolKind.reflectionParam) {
		if (handleSym.reflectionOwnerDoirName == doir.core.strings.unnamed) {
			cast(void) creek.emit_state.failEmit(state, "`p.entity` requires `creek::parameters(fn)` over a named function symbol");
			return creek.emit_state.EmittedValue.init;
		}
		immutable entType = doir.core.strings.intern(*state.strings, "std.meta.entity");
		immutable fnEnt = creek.emit_state.freshName(state, "_c_fne_");
		immutable idxConst = creek.emit_state.freshName(state, "_c_pidx_");
		immutable paramEnt = creek.emit_state.freshName(state, "_c_pme_");
		immutable doir.core.strings.StringId[1] fnArgs = [handleSym.reflectionOwnerDoirName];
		immutable doir.core.strings.StringId[2] getArgs = [fnEnt, idxConst];
		if (doir.core.builders.pushCall(state.typesBlock, fnEnt, entType, doir.core.strings.intern(*state.strings, "std.meta.entity_of"), fnArgs[]) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushConstant(state.typesBlock, idxConst, doir.core.strings.intern(*state.strings, "std.pointer_sized"), doir.core.components.ast.integerConstant(cast(ulong) handleSym.reflectionIndex)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(state.typesBlock, paramEnt, entType, doir.core.strings.intern(*state.strings, "std.meta.parameter"), getArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(paramEnt, metaEntType, false, false, true);
	}
	return creek.emit_state.EmittedValue.init;
}

private bool bindReflectionHandle(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.emit_state.SymbolKind kind, creek.types.TypeId ownerType, size_t physicalIdx, size_t logicalIdx, doir.core.strings.StringId ownerDoirName = doir.core.strings.unnamed) {
	creek.emit_state.SymbolEntry entry;
	const copy = fp.string.clone(nameSlice);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory binding reflection handle");
	entry.name = cast(fp.string.String) copy.get;
	entry.typeId = creek.types.invalidType;
	entry.kind = kind;
	entry.isConst = true;
	entry.doirMaterialized = true;
	entry.reflectionOwnerType = ownerType;
	entry.reflectionIndex = physicalIdx;
	entry.reflectionLogicalIndex = logicalIdx;
	entry.reflectionOwnerDoirName = ownerDoirName;
	return creek.emit_state.registerLexicalSymbol(state, entry) !is null;
}

private creek.emit_types.ConstantValue makeConstString(const(char)[] text) {
	creek.emit_types.ConstantValue result;
	const copy = fp.string.clone(text);
	if (!copy.isNull) {
		result.kind = creek.emit_types.ConstantKind.stringBytes;
		result.textValue = cast(fp.string.String) copy.get;
	}
	return result;
}

private creek.emit_types.ConstantValue makeConstUnsigned(ref const creek.emit_state.EmitState state, size_t value) {
	creek.emit_types.ConstantValue result;
	result.kind = creek.emit_types.ConstantKind.integer;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	result.signedValue = cast(long) value;
	result.isUnsigned = true;
	return result;
}

private creek.emit_types.ConstantValue makeConstSigned(ref const creek.emit_state.EmitState state, long value) {
	creek.emit_types.ConstantValue result;
	result.kind = creek.emit_types.ConstantKind.integer;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
	result.signedValue = value;
	return result;
}

// bounded: `32`, extracting identifier name from a declarator node
private const(char)[] extractRangeIdent(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return null;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.qualifiedIdentifier || rule == rules.identifier)
		return creek.emit_types.extractIdentifierText(state, node);
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		const found = extractRangeIdent(state, child, depth + 1);
		if (found.length > 0) return found;
	}
	return null;
}

// bounded: `32`, locating `(callee, callSuffix)` inside a `postfix_expression`
private bool unwrapCallParts(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref ecrs.registry.EntityId calleeOut, ref ecrs.registry.EntityId suffixOut, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return false;
	const rules = &state.grammar.rules;
	const kids = parse.cst.childrenOf(*state.store, node);
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.postfixExpression && kids.length == 2) {
		const suffixText = creek.emit_types.cstTrimmedText(state, kids[1]);
		if (suffixText.length > 0 && suffixText[0] == '(') {
			calleeOut = kids[0];
			suffixOut = kids[1];
			return true;
		}
	}
	if (kids.length == 1) return unwrapCallParts(state, kids[0], calleeOut, suffixOut, depth + 1);
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting call arguments
private void collectArgNodesReflect(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == state.grammar.rules.argumentExpression)
			cast(void) fp.dynarray.pushBack(output, child);
		else
			collectArgNodesReflect(state, child, output, depth + 1);
	}
}


// --- `creek::type_name(T)` compile-time type reflection ----------------------

/// Evaluates `creek::type_name(T)` into a compile-time `ConstantKind.stringBytes` value.
package creek.emit_types.ConstantValue evalCreekTypeNameConst(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, size_t depth = 0) @trusted {
	creek.emit_types.ConstantValue invalid;
	if (suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return invalid;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodesReflect(state, suffixNode, argNodes, 0);
	if (fp.dynarray.size(argNodes) != 1) return invalid;
	immutable targetType = creek.emit_comptime.resolveTypeExpression(state, argNodes[0], depth + 1);
	if (targetType == creek.types.invalidType) return invalid;
	fp.string.String formatted;
	scope(exit) fp.string.free(formatted);
	formatCanonicalTypeName(state, targetType, formatted, 0);
	return makeConstString(fp.string.slice(formatted));
}

/// Lowers `creek::type_name(T)` into a compile-time string `EmittedValue`.
package creek.emit_state.EmittedValue emitCreekTypeNameBuiltin(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (argNodes.length != 1) {
		cast(void) creek.emit_state.failEmit(state, "`creek::type_name` requires one type argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable targetType = creek.emit_comptime.resolveTypeExpression(state, argNodes[0], depth + 1);
	if (targetType == creek.types.invalidType) {
		if (!state.failed) cast(void) creek.emit_state.failEmit(state, "cannot resolve type argument to `creek::type_name`");
		return creek.emit_state.EmittedValue.init;
	}
	fp.string.String formatted;
	scope(exit) fp.string.free(formatted);
	formatCanonicalTypeName(state, targetType, formatted, 0);
	const slice = fp.string.slice(formatted);
	immutable strName = creek.emit_state.emitRuntimeString(state, slice);
	auto strVal = creek.emit_state.EmittedValue(strName, creek.types.makeComptimeString(*state.types), false, false, strName != doir.core.strings.refused);
	strVal.comptimeStringLen = slice.length;
	strVal.isStringLiteral = true;
	return strVal;
}

private const(char)[] primitiveTypeName(creek.types.TypeKind kind) @safe {
	static immutable string[25] names = [
		"void", "bool", "char", "signed char", "unsigned char",
		"short", "unsigned short", "int", "unsigned int", "long",
		"unsigned long", "long long", "unsigned long long", "__int128", "unsigned __int128",
		"float", "double", "long double", "float _Complex", "double _Complex",
		"long double _Complex", "__builtin_va_list", "type", "", "",
	];
	immutable rawIndex = cast(size_t) kind;
	if (rawIndex < 23) return names[rawIndex];
	if (kind == creek.types.TypeKind.comptimeString) return "const char[]";
	return null;
}

// bounded: `32`, formatting canonical human-readable Creek type names for `creek::type_name(T)`
private void formatCanonicalTypeName(ref const creek.emit_state.EmitState state, creek.types.TypeId typeId, ref fp.string.String output, size_t depth) @trusted {
	if (typeId == creek.types.invalidType || depth >= 32) {
		cast(void) fp.string.concatenate(output, "<invalid>");
		return;
	}
	const info = &creek.types.typeOf(*state.types, typeId);
	if (info.isEnumTag && fp.string.size(info.tagName) > 0) {
		appendNamespaceQualifiedName(state, info.ownerNamespace, fp.string.slice(info.tagName), output);
		return;
	}
	const primName = primitiveTypeName(info.kind);
	if (primName.length > 0) {
		cast(void) fp.string.concatenate(output, primName);
		return;
	}
	if (info.kind == creek.types.TypeKind.pointer) {
		if ((cast(ubyte) info.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0)
			cast(void) fp.string.concatenate(output, "const ");
		if ((cast(ubyte) info.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0)
			cast(void) fp.string.concatenate(output, "volatile ");
		formatCanonicalTypeName(state, info.inner, output, depth + 1);
		if (fp.string.size(output) > 0 && fp.string.slice(output)[$ - 1] != '*')
			cast(void) fp.string.concatenate(output, " ");
		cast(void) fp.string.concatenate(output, "*");
		return;
	}
	if (info.kind == creek.types.TypeKind.array) {
		if (info.arrayConstElements) cast(void) fp.string.concatenate(output, "const ");
		formatCanonicalTypeName(state, info.inner, output, depth + 1);
		cast(void) fp.string.concatenate(output, "[");
		cast(void) fp.string.numbers.appendUnsigned(output, info.arraySize);
		cast(void) fp.string.concatenate(output, "]");
		return;
	}
	if (info.kind == creek.types.TypeKind.slice) {
		if (info.arrayConstElements) cast(void) fp.string.concatenate(output, "const ");
		formatCanonicalTypeName(state, info.inner, output, depth + 1);
		cast(void) fp.string.concatenate(output, "[]");
		return;
	}
	if (info.kind == creek.types.TypeKind.record) {
		formatRecordTypeName(state, typeId, *info, output, depth + 1);
		return;
	}
	if (info.kind == creek.types.TypeKind.function_) {
		formatCanonicalTypeName(state, info.inner, output, depth + 1);
		cast(void) fp.string.concatenate(output, "(");
		foreach (index, paramType; fp.dynarray.slice(info.parameters)) {
			if (index > 0) cast(void) fp.string.concatenate(output, ", ");
			formatCanonicalTypeName(state, paramType, output, depth + 1);
		}
		if (info.variadic == creek.types.VariadicKind.variadic)
			cast(void) fp.string.concatenate(output, fp.dynarray.size(info.parameters) > 0 ? ", ..." : "...");
		cast(void) fp.string.concatenate(output, ")");
		return;
	}
	if (info.kind == creek.types.TypeKind.doirType) {
		cast(void) fp.string.concatenate(output, fp.string.slice(info.doirName));
		return;
	}
	cast(void) fp.string.concatenate(output, fp.string.size(info.tagName) > 0 ? fp.string.slice(info.tagName) : "auto");
}

private void formatRecordTypeName(ref const creek.emit_state.EmitState state, creek.types.TypeId typeId, ref const creek.types.CType info, ref fp.string.String output, size_t depth) @trusted {
	if (info.typeCtorTemplate != ecrs.registry.invalidEntity) {
		const(char)[] ctorName;
		foreach (ref inst; fp.dynarray.slice(state.typeCtorInstances)) {
			if (inst.resultType == typeId || inst.templateNode == info.typeCtorTemplate) {
				ctorName = fp.string.slice(inst.ctorName);
				if (inst.resultType == typeId) break;
			}
		}
		if (ctorName.length > 0) {
			appendNamespaceQualifiedName(state, info.ownerNamespace, ctorName, output);
			cast(void) fp.string.concatenate(output, "(");
			immutable argCount = fp.dynarray.size(info.typeCtorArgIsType);
			foreach (index; 0 .. argCount) {
				if (index > 0) cast(void) fp.string.concatenate(output, ", ");
				if (info.typeCtorArgIsType[index])
					formatCanonicalTypeName(state, info.typeCtorArgTypes[index], output, depth + 1);
				else
					cast(void) fp.string.numbers.appendSigned(output, info.typeCtorArgVals[index]);
			}
			cast(void) fp.string.concatenate(output, ")");
			return;
		}
	}
	if (fp.string.size(info.tagName) > 0) {
		appendNamespaceQualifiedName(state, info.ownerNamespace, fp.string.slice(info.tagName), output);
		return;
	}
	if (info.isTaggedUnion) cast(void) fp.string.concatenate(output, "enum union");
	else if (info.recordKind == creek.types.RecordKind.union_) cast(void) fp.string.concatenate(output, "union");
	else cast(void) fp.string.concatenate(output, "struct");
}

private void appendNamespaceQualifiedName(ref const creek.emit_state.EmitState state, size_t ownerNs, const(char)[] leafName, ref fp.string.String output) @trusted {
	if (ownerNs > 0 && ownerNs < fp.dynarray.size(state.namespaces) && !fp.string.contains(leafName, "::")) {
		const nsPath = fp.string.slice(state.namespaces[ownerNs].fullPath);
		if (nsPath.length > 0) {
			cast(void) fp.string.concatenate(output, nsPath);
			cast(void) fp.string.concatenate(output, "::");
		}
	}
	cast(void) fp.string.concatenate(output, leafName);
}
