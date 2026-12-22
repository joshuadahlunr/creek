/// ISO C23 `_BitInt(N)` (`1..4096` bits) lowering onto DOIR's `std.arbitrarily_sized_integers` and `std.*` dispatchers.
module creek.emit_bitint;

static import creek.emit_state;
static import creek.emit_types;
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.registry;
static import parse.grammar;

@nogc nothrow:


// --- public / package lowering entry points ----------------------------------

/// Emits a `_BitInt(N)` literal constant (narrow distinct scalar or wide multi-limb struct).
package creek.emit_state.EmittedValue emitBitIntLiteral(ref creek.emit_state.EmitState state, ref const creek.emit_types.ConstantValue literal) {
	const info = creek.types.typeOf(*state.types, literal.typeId);
	if (!creek.types.isWideBitInt(*state.types, literal.typeId)) {
		immutable name = emitNarrowBitIntConst(state, literal.typeId, info, literal.signedValue);
		auto result = creek.emit_state.EmittedValue(name, literal.typeId, false, false, name != doir.core.strings.refused);
		result.isNullPtrConst = (literal.signedValue == 0);
		return result;
	}
	ulong[64] limbs64 = 0;
	immutable signedness = info.bitIntUnsigned ? creek.types.BitIntSignedness.unsigned_ : creek.types.BitIntSignedness.signed_;
	if (!computeConstantBitIntLimbs(literal, info.bitIntWidth, signedness, limbs64[])) {
		cast(void) creek.emit_state.failEmit(state, "integer literal overflows `_BitInt` width");
		return creek.emit_state.EmittedValue.init;
	}
	immutable loaded = materializeWideLimbsValue(state, literal.typeId, info.bitIntWidth, limbs64[]);
	return creek.emit_state.EmittedValue(loaded, literal.typeId, false, false, loaded != doir.core.strings.refused);
}

/// Computes canonical normalized 64-bit limbs for `folded` into `limbs` (caller provides at least `ceil(width / 64)` entries).
package bool computeConstantBitIntLimbs(ref const creek.emit_types.ConstantValue folded, uint width, creek.types.BitIntSignedness signedness, ulong[] limbs) @safe {
	immutable limbCount = creek.types.bitIntLimbCount(width);
	if (limbCount == 0 || limbCount > limbs.length) return false;
	foreach (index; 0 .. limbCount) limbs[index] = 0;
	if (folded.isWideIntLiteral && folded.rawIntDigits.length > 0) {
		if (!creek.emit_types.parseWideIntDigits(folded.rawIntDigits, folded.intRadix, limbs[0 .. limbCount]))
			return false;
		if (folded.isWideNegated) {
			ulong carry = 1;
			foreach (index; 0 .. limbCount) {
				immutable ulong inverted = ~limbs[index];
				limbs[index] = inverted + carry;
				carry = (limbs[index] < inverted) ? 1UL : 0UL;
			}
		}
	} else {
		limbs[0] = cast(ulong) folded.signedValue;
		immutable signExtend = !folded.isUnsigned && folded.signedValue < 0;
		foreach (index; 1 .. limbCount) limbs[index] = signExtend ? ulong.max : 0UL;
	}
	normalizeLimbSlice(limbs[0 .. limbCount], width, signedness == creek.types.BitIntSignedness.unsigned_);
	return true;
}

/// Writes a comptime wide `_BitInt` constant directly into `slotPtr` inside `bodyBlock`.
package bool emitComptimeWideBitIntStore(ref creek.emit_state.EmitState state, ref doir.core.builders.BlockBuilder bodyBlock, doir.core.strings.StringId slotPtr, creek.types.TypeId targetType, ref const creek.emit_types.ConstantValue folded) {
	const info = creek.types.typeOf(*state.types, targetType);
	ulong[64] limbs64 = 0;
	immutable signedness = info.bitIntUnsigned ? creek.types.BitIntSignedness.unsigned_ : creek.types.BitIntSignedness.signed_;
	if (!computeConstantBitIntLimbs(folded, info.bitIntWidth, signedness, limbs64[]))
		return creek.emit_state.failEmit(state, "initializer does not fit `_BitInt` width");
	immutable limbBits = creek.types.bitIntLimbBits(*state.types);
	immutable limbCount = (info.bitIntWidth + limbBits - 1u) / limbBits;
	immutable limbCreekType = limbScalarType(*state.types, true);
	immutable limbPtrType = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, limbCreekType));
	immutable limbDoir = doir.core.strings.intern(*state.strings, limbBits == 32 ? "std.u32" : "std.u64");
	immutable psDoir = doir.core.strings.intern(*state.strings, "std.pointer_sized");
	immutable basePtr = creek.emit_state.freshName(state, "_cbi_p_");
	immutable doir.core.strings.StringId[1] castArgs = [slotPtr];
	if (doir.core.builders.pushCall(bodyBlock, basePtr, limbPtrType, doir.core.strings.intern(*state.strings, "std.reinterpret_bits"), castArgs[]) == ecrs.registry.invalidEntity)
		return false;
	foreach (limbIndex; 0 .. limbCount) {
		immutable ulong word = extractTargetLimb(limbs64[], limbIndex, limbBits);
		immutable idxName = creek.emit_state.freshName(state, "_cbi_i_");
		immutable ptrName = creek.emit_state.freshName(state, "_cbi_e_");
		immutable valName = creek.emit_state.freshName(state, "_cbi_v_");
		immutable doir.core.strings.StringId[2] elemArgs = [basePtr, idxName];
		immutable doir.core.strings.StringId[2] storeArgs = [ptrName, valName];
		if (doir.core.builders.pushConstant(bodyBlock, idxName, psDoir, doir.core.components.ast.integerConstant(limbIndex)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(bodyBlock, ptrName, limbPtrType, doir.core.strings.intern(*state.strings, "std.pointers.element_pointer"), elemArgs[]) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushConstant(bodyBlock, valName, limbDoir, doir.core.components.ast.integerConstant(word)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, limbDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), storeArgs[]) == ecrs.registry.invalidEntity)
			return false;
	}
	return true;
}

/// Converts a value when either `fromType` or `toType` is `TypeKind.bitInt_`.
package doir.core.strings.StringId emitBitIntConvert(ref creek.emit_state.EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, creek.emit_state.ConvertContext context, creek.emit_state.NullPtrConst nullPtrConst) {
	const fromInfo = creek.types.typeOf(*state.types, fromType);
	const toInfo = creek.types.typeOf(*state.types, toType);
	if (toInfo.kind == creek.types.TypeKind.bool_) {
		immutable flag = emitBitIntToU1(state, sourceName, fromType);
		if (flag == doir.core.strings.refused) return doir.core.strings.refused;
		immutable boolDoir = creek.emit_state.emitTypeName(state, toType);
		return creek.emit_state.emitUnaryCall(state, boolDoir, "std.numbers.widen", flag);
	}
	if (creek.types.isIntegerKind(fromInfo.kind) && creek.types.isIntegerKind(toInfo.kind)) {
		immutable destDoir = creek.emit_state.emitTypeName(state, toType);
		return creek.emit_state.emitUnaryCall(state, destDoir, "std.arbitrarily_sized_integers.convert", sourceName);
	}
	if (toInfo.kind == creek.types.TypeKind.bitInt_)
		return emitNonIntToBitIntConvert(state, sourceName, fromType, toType, fromInfo, toInfo, context);
	return emitBitIntToNonIntConvert(state, sourceName, fromType, toType, fromInfo, toInfo, context, nullPtrConst);
}

/// Converts any `_BitInt(N)` value to a DOIR `std.u1` truthiness flag.
package doir.core.strings.StringId emitBitIntToU1(ref creek.emit_state.EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId) {
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	return creek.emit_state.emitUnaryCall(state, u1Doir, "std.arbitrarily_sized_integers.is_nonzero", sourceName);
}

/// Emits unary `+`, `-`, `~`, or `!` on any `_BitInt(N)` rvalue via `std.negate` / `std.bitwise_not`.
package creek.emit_state.EmittedValue emitBitIntUnary(ref creek.emit_state.EmitState state, const(char)[] opText, const creek.emit_state.EmittedValue operand) {
	if (opText == "+") return operand;
	if (opText == "!") {
		immutable truth = emitBitIntToU1(state, operand.doirName, operand.typeId);
		immutable inverted = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", truth);
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		const widenOp = state.emitPureComptime ? "std.numbers.widen" : "creek.ops.bool_to_int";
		immutable asInt = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_int"), widenOp, inverted);
		return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
	}
	immutable doirType = creek.emit_state.emitTypeName(state, operand.typeId);
	const callee = opText == "-" ? "std.negate" : "std.bitwise_not";
	immutable result = creek.emit_state.emitUnaryCall(state, doirType, callee, operand.doirName);
	return creek.emit_state.EmittedValue(result, operand.typeId, false, false, result != doir.core.strings.refused);
}

/// Emits a binary arithmetic, bitwise, or shift operation when `commonType` is `TypeKind.bitInt_`.
package creek.emit_state.EmittedValue emitBitIntBinary(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, creek.types.TypeId commonType, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	const rules = &state.grammar.rules;
	immutable leftConv = creek.emit_state.emitConvert(state, leftVal.doirName, leftVal.typeId, commonType);
	if (leftConv == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable doirType = creek.emit_state.emitTypeName(state, commonType);
	if (rule == rules.opShl || rule == rules.opShr) {
		immutable shiftAmount = emitShiftAmountPointerSized(state, rightVal);
		if (shiftAmount == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		const shiftCallee = rule == rules.opShl
			? "std.arbitrarily_sized_integers.shift_left_by"
			: "std.arbitrarily_sized_integers.shift_right_by";
		immutable shifted = creek.emit_state.emitBinaryCall(state, doirType, shiftCallee, leftConv, shiftAmount);
		return creek.emit_state.EmittedValue(shifted, commonType, false, false, shifted != doir.core.strings.refused);
	}
	immutable rightConv = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, commonType);
	if (rightConv == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	const callee = binaryCalleeName(rules, rule);
	if (callee.length == 0) return creek.emit_state.EmittedValue.init;
	immutable computed = creek.emit_state.emitBinaryCall(state, doirType, callee, leftConv, rightConv);
	return creek.emit_state.EmittedValue(computed, commonType, false, false, computed != doir.core.strings.refused);
}

/// Emits a relational, equality, or `<=>` comparison on any `_BitInt(1..4096)` operand pair.
package creek.emit_state.EmittedValue emitBitIntCompare(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, creek.types.TypeId, doir.core.strings.StringId leftConv, doir.core.strings.StringId rightConv) {
	const rules = &state.grammar.rules;
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	if (rule == rules.opSpaceship) {
		immutable pdDoir = doir.core.strings.intern(*state.strings, "std.pointer_difference");
		immutable ordered = creek.emit_state.emitBinaryCall(state, pdDoir, "std.arbitrarily_sized_integers.compare", leftConv, rightConv);
		if (ordered == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		const resizeOp = state.types.targetModel == creek.types.TargetDataModel.ilp32 ? "std.reinterpret_bits" : "std.numbers.truncate";
		immutable asInt = creek.emit_state.emitUnaryCall(state, intDoir, resizeOp, ordered);
		return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
	}
	const(char)[] predicate;
	if (rule == rules.opEq) predicate = "std.is_equal";
	else if (rule == rules.opNe) predicate = "std.is_not_equal";
	else if (rule == rules.opLt) predicate = "std.is_less";
	else if (rule == rules.opLe) predicate = "std.is_less_equal";
	else if (rule == rules.opGt) predicate = "std.is_greater";
	else predicate = "std.is_greater_equal";
	immutable flag = creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), predicate, leftConv, rightConv);
	const widenOp = state.emitPureComptime ? "std.numbers.widen" : "creek.ops.bool_to_int";
	immutable asInt = creek.emit_state.emitUnaryCall(state, intDoir, widenOp, flag);
	return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
}


// --- internal helpers --------------------------------------------------------

private const(char)[] binaryCalleeName(const(creek.syntax.grammar.RuleIds)* rules, parse.grammar.RuleId rule) @safe {
	if (rule == rules.opAdd) return "std.add";
	if (rule == rules.opSub) return "std.subtract";
	if (rule == rules.opMul) return "std.multiply";
	if (rule == rules.opDiv) return "std.divide";
	if (rule == rules.opRem) return "std.remainder";
	if (rule == rules.opBitAnd) return "std.bitwise_and";
	if (rule == rules.opBitOr) return "std.bitwise_or";
	if (rule == rules.opBitXor) return "std.bitwise_xor";
	return null;
}

private creek.types.TypeId limbScalarType(ref const creek.types.TypeTable table, bool isUnsigned) {
	if (creek.types.bitIntLimbBits(table) == 32)
		return creek.types.builtinType(table, isUnsigned ? creek.types.TypeKind.uint_ : creek.types.TypeKind.int_);
	return creek.types.builtinType(table, isUnsigned ? creek.types.TypeKind.ullong : creek.types.TypeKind.llong);
}

private ulong extractTargetLimb(const(ulong)[] limbs64, size_t targetIndex, uint limbBits) @safe {
	if (limbBits == 64) return limbs64[targetIndex];
	immutable word = limbs64[targetIndex / 2];
	return (targetIndex & 1) == 0 ? (word & 0xFFFF_FFFFUL) : (word >> 32);
}

private void normalizeLimbSlice(ulong[] limbs, uint width, bool isUnsigned) @safe {
	immutable rem = width & 63u;
	if (rem == 0) return;
	immutable ulong mask = (1UL << rem) - 1UL;
	ulong top = limbs[$ - 1] & mask;
	if (!isUnsigned && ((top >> (rem - 1u)) & 1UL) != 0)
		top |= ~mask;
	limbs[$ - 1] = top;
}

private doir.core.strings.StringId emitNarrowBitIntConst(ref creek.emit_state.EmitState state, creek.types.TypeId typeId, ref const creek.types.CType info, long rawSigned) {
	immutable bits = info.bitIntWidth;
	immutable ulong mask = bits >= 64 ? ~0UL : ((1UL << bits) - 1UL);
	immutable ulong wrapped = cast(ulong) rawSigned & mask;
	if (!info.bitIntUnsigned && bits > 0) {
		immutable ulong signBit = 1UL << (bits - 1);
		if ((wrapped & signBit) != 0) {
			immutable ulong magnitude = (0UL - wrapped) & mask;
			return creek.emit_state.emitRuntimeInteger(state, typeId, magnitude, creek.emit_state.SignKind.negative);
		}
	}
	return creek.emit_state.emitRuntimeInteger(state, typeId, wrapped, creek.emit_state.SignKind.positive);
}

private doir.core.strings.StringId emitNamedScalarConst(ref creek.emit_state.EmitState state, const(char)[] typeName, ulong value) {
	immutable doirType = doir.core.strings.intern(*state.strings, typeName);
	immutable compName = creek.emit_state.freshName(state, "_cbi_");
	if (doir.core.builders.pushConstant(state.activeBlock, compName, doirType, doir.core.components.ast.integerConstant(value)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	if (state.emitPureComptime) return compName;
	return creek.emit_state.emitUnaryCall(state, doirType, "std.comptime_to_runtime", compName);
}

private doir.core.strings.StringId materializeWideLimbsValue(ref creek.emit_state.EmitState state, creek.types.TypeId wideType, uint width, const(ulong)[] limbs64) {
	immutable structDoir = creek.emit_state.emitTypeName(state, wideType);
	immutable slotPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, wideType));
	immutable limbBits = creek.types.bitIntLimbBits(*state.types);
	immutable limbCount = (width + limbBits - 1u) / limbBits;
	immutable limbCreekType = limbScalarType(*state.types, true);
	immutable limbPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, limbCreekType));
	const limbTypeName = limbBits == 32 ? "std.u32" : "std.u64";
	immutable limbDoir = doir.core.strings.intern(*state.strings, limbTypeName);
	immutable slot = creek.emit_state.emitUnaryCall(state, slotPtrDoir, "std.stack.allocate", structDoir);
	if (slot == doir.core.strings.refused) return doir.core.strings.refused;
	immutable basePtr = creek.emit_state.emitUnaryCall(state, limbPtrDoir, "std.reinterpret_bits", slot);
	if (basePtr == doir.core.strings.refused) return doir.core.strings.refused;
	foreach (limbIndex; 0 .. limbCount) {
		immutable idxVal = emitNamedScalarConst(state, "std.pointer_sized", limbIndex);
		immutable elemPtr = creek.emit_state.emitBinaryCall(state, limbPtrDoir, "std.pointers.element_pointer", basePtr, idxVal);
		immutable wordVal = emitNamedScalarConst(state, limbTypeName, extractTargetLimb(limbs64, limbIndex, limbBits));
		if (creek.emit_state.emitBinaryCall(state, limbDoir, "std.pointers.store", elemPtr, wordVal) == doir.core.strings.refused)
			return doir.core.strings.refused;
	}
	return creek.emit_state.emitUnaryCall(state, structDoir, "std.pointers.load", slot);
}

private doir.core.strings.StringId emitShiftAmountPointerSized(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rightVal) {
	immutable sizeType = creek.types.builtinType(*state.types,
		state.types.targetModel == creek.types.TargetDataModel.ilp32 ? creek.types.TypeKind.uint_ : creek.types.TypeKind.ulong_);
	immutable converted = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, sizeType);
	if (converted == doir.core.strings.refused) return doir.core.strings.refused;
	return creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.pointer_sized"), "std.reinterpret_bits", converted);
}

private doir.core.strings.StringId emitNonIntToBitIntConvert(ref creek.emit_state.EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, ref const creek.types.CType fromInfo, ref const creek.types.CType toInfo, creek.emit_state.ConvertContext context) {
	if (creek.types.isFloatKind(fromInfo.kind)) {
		immutable midType = limbScalarType(*state.types, toInfo.bitIntUnsigned);
		immutable midVal = creek.emit_state.emitConvert(state, sourceName, fromType, midType, context);
		if (midVal == doir.core.strings.refused) return doir.core.strings.refused;
		immutable destDoir = creek.emit_state.emitTypeName(state, toType);
		return creek.emit_state.emitUnaryCall(state, destDoir, "std.arbitrarily_sized_integers.from_integer", midVal);
	}
	if (fromInfo.kind == creek.types.TypeKind.pointer || fromInfo.kind == creek.types.TypeKind.array) {
		if (context == creek.emit_state.ConvertContext.implicit_) {
			cast(void) creek.emit_state.failEmit(state, "cannot implicitly convert pointer to `_BitInt`");
			return doir.core.strings.refused;
		}
		immutable addrType = creek.types.builtinType(*state.types,
			state.types.targetModel == creek.types.TargetDataModel.ilp32 ? creek.types.TypeKind.uint_ : creek.types.TypeKind.ulong_);
		immutable addrVal = creek.emit_state.emitConvert(state, sourceName, fromType, addrType, context);
		if (addrVal == doir.core.strings.refused) return doir.core.strings.refused;
		immutable destDoir = creek.emit_state.emitTypeName(state, toType);
		return creek.emit_state.emitUnaryCall(state, destDoir, "std.arbitrarily_sized_integers.from_integer", addrVal);
	}
	cast(void) creek.emit_state.failEmit(state, "cannot convert non-numeric type to `_BitInt`");
	return doir.core.strings.refused;
}

private doir.core.strings.StringId emitBitIntToNonIntConvert(ref creek.emit_state.EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, ref const creek.types.CType fromInfo, ref const creek.types.CType toInfo, creek.emit_state.ConvertContext context, creek.emit_state.NullPtrConst nullPtrConst) {
	if (toInfo.kind == creek.types.TypeKind.pointer && context == creek.emit_state.ConvertContext.implicit_
		&& (creek.types.isWideBitInt(*state.types, fromType) || nullPtrConst != creek.emit_state.NullPtrConst.yes)) {
		cast(void) creek.emit_state.failEmit(state, "cannot implicitly convert `_BitInt` to pointer");
		return doir.core.strings.refused;
	}
	immutable midType = limbScalarType(*state.types, fromInfo.bitIntUnsigned);
	immutable midDoir = creek.emit_state.emitTypeName(state, midType);
	immutable midVal = creek.emit_state.emitUnaryCall(state, midDoir, "std.arbitrarily_sized_integers.to_integer", sourceName);
	if (midVal == doir.core.strings.refused) return doir.core.strings.refused;
	return creek.emit_state.emitConvert(state, midVal, midType, toType, context, nullPtrConst);
}
