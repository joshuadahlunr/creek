/// Expression lowering and `SYN-Typedef` cast-vs-binary disambiguation over `libparse` CSTs (`creek.spec.md` §3–4).
module creek.emit_expr;

static import creek.driver;
static import creek.emit_bitint;
static import creek.emit_compiles;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_error;
static import creek.emit_init;
static import creek.emit_interop;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_operator;
static import creek.emit_overload;
static import creek.emit_reflect;
static import creek.emit_slice;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_switch;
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
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public expression entry points ------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, CST expression recursion
/// Lowers a C23/Creek expression CST node into DOIR IR in `state.activeBlock`, preserving lvalue addressability when applicable.
///
/// Params:
///   state = Emitter state.
///   node = Expression CST entity.
///   depth = Recursion depth counter.
///
/// Returns: `EmittedValue` with `valid == true` on success.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "1 + 2 * 3", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// immutable emitted = emitExpression(state, parsed.root);
/// assert(emitted.valid);
/// ---
creek.emit_state.EmittedValue emitExpression(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	creek.emit_state.EmittedValue invalid;
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "expression nesting limit exceeded");
		return invalid;
	}
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const rules = &state.grammar.rules;
	const children = parse.cst.childrenOf(*state.store, node);

	if (rule == rules.expression && children.length > 1) return emitCommaExpression(state, children, depth + 1);
	if (rule == rules.assignmentExpression && children.length == 3) return emitAssignment(state, children[0], children[1], children[2], depth + 1);
	if (rule == rules.conditionalExpression && children.length == 3) return emitTernary(state, children[0], children[1], children[2], depth + 1);
	if (rule == rules.orExpression && children.length > 1) return creek.emit_error.emitOrChain(state, children, depth + 1);
	if (isPrattBinaryOp(*rules, rule) && children.length == 2) return emitWithClearedTarget(state, rule, node, children, depth + 1);
	if (rule == rules.castExpression && children.length == 2) return emitWithClearedTarget(state, rule, node, children, depth + 1);
	if (rule == rules.unaryExpression) {
		if (children.length > 1) return emitWithClearedTarget(state, rule, node, children, depth + 1);
		return emitUnary(state, node, children, depth + 1);
	}
	if (rule == rules.postfixExpression) {
		if (children.length > 1) return emitWithClearedTarget(state, rule, node, children, depth + 1);
		return emitPostfix(state, children, depth + 1);
	}
	if (rule == rules.primaryExpression) return emitPrimary(state, node, children, depth + 1);
	if (isLeafExprRule(*rules, rule)) return emitLeafExpr(state, rule, node);
	if (rule == rules.compoundLiteral || rule == rules.genericSelection || rule == rules.compilesExpression
		|| rule == rules.lambdaExpression || rule == rules.targetVariantExpr || rule == rules.qualifiedVariantBracedExpr
		|| rule == rules.gnuStatementExpression || isControlExprRule(*rules, rule))
		return emitNestedExprForm(state, rule, node, depth + 1);
	if (children.length == 1) return emitExpression(state, children[0], depth + 1);
	cast(void) creek.emit_state.failEmit(state, "unsupported expression form");
	return invalid;
}

private creek.emit_state.EmittedValue emitNestedExprForm(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, size_t depth) @trusted {
	immutable savedAllowOr = state.allowDivergingOr;
	state.allowDivergingOr = false;
	scope(exit) state.allowDivergingOr = savedAllowOr;
	const rules = &state.grammar.rules;
	if (rule == rules.compoundLiteral) return creek.emit_init.emitCompoundLiteral(state, node, depth);
	if (rule == rules.genericSelection) {
		immutable selected = creek.emit_types.selectGenericAssociation(state, node, depth);
		return selected != ecrs.registry.invalidEntity ? emitExpression(state, selected, depth) : creek.emit_state.EmittedValue.init;
	}
	if (rule == rules.compilesExpression) return creek.emit_compiles.emitCompilesExpr(state, node, depth);
	if (rule == rules.lambdaExpression) return creek.emit_lambda.emitLambdaExpression(state, node, depth);
	if (rule == rules.targetVariantExpr) return creek.emit_slice.emitTargetVariantExpr(state, node, depth);
	if (rule == rules.qualifiedVariantBracedExpr) return creek.emit_slice.emitQualifiedVariantBracedExpr(state, node, depth);
	if (rule == rules.gnuStatementExpression) return creek.emit_stmt.emitGnuStatementExpr(state, node, depth);
	return emitControlExpr(state, rule, node, depth);
}

private creek.emit_state.EmittedValue emitWithClearedTarget(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	immutable savedTarget = state.expectedTargetType;
	immutable savedAllowOr = state.allowDivergingOr;
	state.expectedTargetType = creek.types.invalidType;
	state.allowDivergingOr = false;
	scope(exit) {
		state.expectedTargetType = savedTarget;
		state.allowDivergingOr = savedAllowOr;
	}
	const rules = &state.grammar.rules;
	if (rule == rules.postfixExpression) return emitPostfix(state, children, depth);
	if (rule == rules.unaryExpression) return emitUnary(state, node, children, depth);
	if (rule == rules.castExpression) return emitCastOrBinary(state, children[0], children[1], depth);
	return emitBinary(state, rule, children[0], children[1], depth);
}

private bool isLeafExprRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.integerConstant || rule == rules.characterConstant || rule == rules.floatingConstant
		|| rule == rules.predefinedConstant || rule == rules.stringLiteral || rule == rules.stringLiterals
		|| rule == rules.operatorDeclaratorName || rule == rules.qualifiedIdentifier;
}

private creek.emit_state.EmittedValue emitLeafExpr(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node) @trusted {
	const rules = &state.grammar.rules;
	if (rule == rules.integerConstant) return emitIntegerNode(state, node);
	if (rule == rules.characterConstant) return emitCharNode(state, node);
	if (rule == rules.floatingConstant) return emitFloatNode(state, node);
	if (rule == rules.predefinedConstant) return emitPredefinedNode(state, node);
	if (rule == rules.stringLiteral || rule == rules.stringLiterals) return emitStringNode(state, node);
	if (rule == rules.operatorDeclaratorName) return emitOperatorRef(state, node);
	return emitNamedSymbolValue(state, creek.emit_types.extractIdentifierText(state, node));
}

// bounded: `creek.emit_state.maxEmitDepth`, CST expression recursion
/// Lowers `node` and ensures the result is an rvalue (loading lvalues and decaying arrays to element pointers).
///
/// Params:
///   state = Emitter state.
///   node = Expression CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Loaded rvalue `EmittedValue`.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "9", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// immutable emitted = emitRvalue(state, parsed.root);
/// assert(emitted.valid);
/// assert(!emitted.isLvalue);
/// ---
creek.emit_state.EmittedValue emitRvalue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) {
	immutable raw = emitExpression(state, node, depth);
	if (!raw.valid || raw.isVoid) return raw;
	return toRvalue(state, raw);
}

/// Converts an `EmittedValue` into a loaded rvalue (decaying array lvalues into element pointers).
///
/// Params:
///   state = Emitter state.
///   value = Input lvalue or rvalue.
///
/// Returns: Rvalue `EmittedValue`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!toRvalue(state, empty).valid);
/// ---
creek.emit_state.EmittedValue toRvalue(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue value) {
	if (!value.valid) return value;
	immutable kind = creek.types.typeOf(*state.types, value.typeId).kind;
	if (!value.isLvalue) {
		if (kind == creek.types.TypeKind.function_)
			return creek.emit_state.emitFunctionAddress(state, value.doirName, value.typeId);
		if (value.isComptimeValue && kind == creek.types.TypeKind.record && state.inFunction && !state.inComptimeExpr && !state.emitPureComptime) {
			immutable recDoirType = creek.emit_state.emitTypeName(state, value.typeId);
			immutable runtimeRec = creek.emit_state.emitUnaryCall(state, recDoirType, "std.comptime_to_runtime", value.doirName);
			return creek.emit_state.EmittedValue(runtimeRec, value.typeId, false, false, runtimeRec != doir.core.strings.refused);
		}
		return value;
	}
	if (kind == creek.types.TypeKind.vaList) {
		immutable vaPtrType = creek.types.makePointer(*state.types, value.typeId);
		return creek.emit_state.EmittedValue(value.doirName, vaPtrType, false, false, true);
	}
	if (kind == creek.types.TypeKind.array) {
		immutable quals = arrayDecayQualifiers(state, value);
		immutable elemPtrType = creek.types.makePointer(*state.types, creek.types.typeOf(*state.types, value.typeId).inner, quals);
		immutable destDoirType = creek.emit_state.emitTypeName(state, elemPtrType);
		if (destDoirType == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		immutable decayed = creek.emit_state.emitUnaryCall(state, destDoirType, "std.reinterpret_bits", value.doirName);
		auto decVal = creek.emit_state.EmittedValue(decayed, elemPtrType, false, false, decayed != doir.core.strings.refused);
		decVal.paramPointerSlot = value.paramPointeeSlot;
		return decVal;
	}
	if (value.isBitfield) return emitBitfieldLoad(state, value);
	if (value.isVectorLane) return emitVectorLaneLoad(state, value);
	immutable valDoirType = creek.emit_state.emitTypeName(state, value.typeId);
	if (valDoirType == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (value.isAtomic) {
		immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
		immutable loaded = creek.emit_state.emitBinaryCall(state, valDoirType, "std.atomics.load", value.doirName, orderId);
		auto loadedVal = creek.emit_state.EmittedValue(loaded, value.typeId, false, false, loaded != doir.core.strings.refused);
		loadedVal.paramPointerSlot = value.paramPointerSlot;
		return loadedVal;
	}
	const loadCallee = value.isVolatile ? "std.pointers.load_volatile" : "std.pointers.load";
	immutable loaded = creek.emit_state.emitUnaryCall(state, valDoirType, loadCallee, value.doirName);
	auto loadedVal = creek.emit_state.EmittedValue(loaded, value.typeId, false, false, loaded != doir.core.strings.refused);
	loadedVal.paramPointerSlot = value.paramPointerSlot;
	return loadedVal;
}

private creek.types.TypeId signedIntegerTypeForBits(ref creek.types.TypeTable types, uint bits) {
	if (bits <= 8) return creek.types.builtinType(types, creek.types.TypeKind.schar);
	if (bits <= 16) return creek.types.builtinType(types, creek.types.TypeKind.short_);
	if (bits <= 32) return creek.types.builtinType(types, creek.types.TypeKind.int_);
	return creek.types.builtinType(types, creek.types.TypeKind.long_);
}

private creek.types.TypeId bitfieldOrIntegerPromote(ref creek.types.TypeTable types, const creek.emit_state.EmittedValue value) {
	immutable kind = creek.types.typeOf(types, value.typeId).kind;
	if (!creek.types.isIntegerKind(kind)) return value.typeId;
	if (value.bitWidth > 0 && value.bitWidth < 32 && kind != creek.types.TypeKind.bool_)
		return creek.types.builtinType(types, creek.types.TypeKind.int_);
	return creek.types.integerPromote(types, value.typeId);
}

private creek.types.TypeId unsignedWordTypeForBytes(ref creek.types.TypeTable types, uint byteSpan) {
	if (byteSpan <= 1) return creek.types.builtinType(types, creek.types.TypeKind.uchar);
	if (byteSpan == 2) return creek.types.builtinType(types, creek.types.TypeKind.ushort_);
	if (byteSpan == 4) return creek.types.builtinType(types, creek.types.TypeKind.uint_);
	return creek.types.builtinType(types, creek.types.TypeKind.ulong_);
}

private doir.core.strings.StringId emitBitfieldStartBytePtr(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, uint byteOffset) {
	immutable byteType = creek.types.builtinType(*state.types, creek.types.TypeKind.uchar);
	immutable bytePtrType = creek.types.makePointer(*state.types, byteType);
	immutable bytePtrDoir = creek.types.ensureDoirType(*state.types, bytePtrType, state.typesBlock, *state.strings);
	auto ptr = creek.emit_state.emitUnaryCall(state, bytePtrDoir, "std.reinterpret_bits", target.doirName);
	if (byteOffset > 0) {
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable offVal = creek.emit_state.emitRuntimeInteger(state, u64Id, cast(ulong) byteOffset, creek.emit_state.SignKind.positive);
		ptr = creek.emit_state.emitBinaryCall(state, bytePtrDoir, "std.pointers.element_pointer", ptr, offVal);
	}
	return ptr;
}

private doir.core.strings.StringId extractStoredBitfieldValue(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, doir.core.strings.StringId convertedTarget, doir.core.strings.StringId maskedLow, creek.types.TypeId wordType, uint storageBits) {
	immutable targetKind = creek.types.typeOf(*state.types, target.typeId).kind;
	if (targetKind == creek.types.TypeKind.bool_) return convertedTarget;
	if (creek.types.isSignedKind(targetKind) && target.bitWidth < storageBits) {
		immutable signedStorage = signedIntegerTypeForBits(*state.types, storageBits);
		immutable signedDoir = creek.types.ensureDoirType(*state.types, signedStorage, state.typesBlock, *state.strings);
		immutable shift = storageBits - target.bitWidth;
		immutable shiftConst = creek.emit_state.emitRuntimeInteger(state, signedStorage, cast(ulong) shift, creek.emit_state.SignKind.positive);
		auto word = creek.emit_state.emitUnaryCall(state, signedDoir, "std.reinterpret_bits", maskedLow);
		word = creek.emit_state.emitBinaryCall(state, signedDoir, "std.shift_left", word, shiftConst);
		word = creek.emit_state.emitBinaryCall(state, signedDoir, "std.shift_right", word, shiftConst);
		return creek.emit_state.emitConvert(state, word, signedStorage, target.typeId);
	}
	return creek.emit_state.emitConvert(state, maskedLow, wordType, target.typeId);
}

private creek.emit_state.EmittedValue emitBitfieldStoreWord(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, doir.core.strings.StringId wordPtr, creek.types.TypeId wordType, uint bitInWord, doir.core.strings.StringId convertedTarget) {
	immutable storageBits = creek.types.scalarBits(creek.types.typeOf(*state.types, wordType).kind);
	immutable storageDoir = creek.types.ensureDoirType(*state.types, wordType, state.typesBlock, *state.strings);
	immutable inStorage = creek.emit_state.emitConvert(state, convertedTarget, target.typeId, wordType);
	immutable ulong widthMask = target.bitWidth >= 64 ? ~0UL : ((1UL << target.bitWidth) - 1UL);
	immutable ulong shiftedMask = widthMask << bitInWord;
	immutable ulong storageMask = storageBits >= 64 ? ~0UL : ((1UL << storageBits) - 1UL);
	immutable ulong clearMask = (~shiftedMask) & storageMask;
	immutable maskConst = creek.emit_state.emitRuntimeInteger(state, wordType, widthMask, creek.emit_state.SignKind.positive);
	immutable maskedLow = creek.emit_state.emitBinaryCall(state, storageDoir, "std.bitwise_and", inStorage, maskConst);
	doir.core.strings.StringId packed = maskedLow;
	if (bitInWord > 0) {
		immutable shiftConst = creek.emit_state.emitRuntimeInteger(state, wordType, cast(ulong) bitInWord, creek.emit_state.SignKind.positive);
		packed = creek.emit_state.emitBinaryCall(state, storageDoir, "std.shift_left", packed, shiftConst);
	}
	const loadCallee = target.isVolatile ? "std.pointers.load_volatile" : "std.pointers.load";
	const storeCallee = target.isVolatile ? "std.pointers.store_volatile" : "std.pointers.store";
	immutable oldWord = creek.emit_state.emitUnaryCall(state, storageDoir, loadCallee, wordPtr);
	immutable clearConst = creek.emit_state.emitRuntimeInteger(state, wordType, clearMask, creek.emit_state.SignKind.positive);
	immutable cleared = creek.emit_state.emitBinaryCall(state, storageDoir, "std.bitwise_and", oldWord, clearConst);
	immutable merged = creek.emit_state.emitBinaryCall(state, storageDoir, "std.bitwise_or", cleared, packed);
	if (creek.emit_state.emitBinaryCall(state, storageDoir, storeCallee, wordPtr, merged) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	immutable retVal = extractStoredBitfieldValue(state, target, convertedTarget, maskedLow, wordType, storageBits);
	auto result = creek.emit_state.EmittedValue(retVal, target.typeId, false, false, retVal != doir.core.strings.refused);
	result.bitWidth = target.bitWidth;
	return result;
}

private creek.emit_state.EmittedValue emitBitfieldStoreBytes(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, doir.core.strings.StringId startBytePtr, uint bitInByte, uint spanBytes, doir.core.strings.StringId convertedTarget) {
	immutable u64Type = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable u64Doir = creek.types.ensureDoirType(*state.types, u64Type, state.typesBlock, *state.strings);
	immutable u8Type = creek.types.builtinType(*state.types, creek.types.TypeKind.uchar);
	immutable u8Doir = creek.types.ensureDoirType(*state.types, u8Type, state.typesBlock, *state.strings);
	immutable bytePtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, u8Type), state.typesBlock, *state.strings);
	immutable ulong widthMask = target.bitWidth >= 64 ? ~0UL : ((1UL << target.bitWidth) - 1UL);
	immutable inU64 = creek.emit_state.emitConvert(state, convertedTarget, target.typeId, u64Type);
	immutable maskConst = creek.emit_state.emitRuntimeInteger(state, u64Type, widthMask, creek.emit_state.SignKind.positive);
	immutable maskedLow = creek.emit_state.emitBinaryCall(state, u64Doir, "std.bitwise_and", inU64, maskConst);
	const loadCallee = target.isVolatile ? "std.pointers.load_volatile" : "std.pointers.load";
	const storeCallee = target.isVolatile ? "std.pointers.store_volatile" : "std.pointers.store";
	uint consumed = 0;
	foreach (k; 0 .. spanBytes) {
		immutable uint startBit = k == 0 ? bitInByte : 0;
		immutable uint remBits = target.bitWidth - consumed;
		immutable uint bitsHere = (8 - startBit) < remBits ? (8 - startBit) : remBits;
		immutable ubyte byteMask = cast(ubyte) (((1u << bitsHere) - 1u) << startBit);
		doir.core.strings.StringId chunkU64 = maskedLow;
		if (consumed > 0) {
			immutable shR = creek.emit_state.emitRuntimeInteger(state, u64Type, cast(ulong) consumed, creek.emit_state.SignKind.positive);
			chunkU64 = creek.emit_state.emitBinaryCall(state, u64Doir, "std.shift_right", chunkU64, shR);
		}
		auto chunkByte = creek.emit_state.emitConvert(state, chunkU64, u64Type, u8Type);
		if (startBit > 0) {
			immutable shL = creek.emit_state.emitRuntimeInteger(state, u8Type, cast(ulong) startBit, creek.emit_state.SignKind.positive);
			chunkByte = creek.emit_state.emitBinaryCall(state, u8Doir, "std.shift_left", chunkByte, shL);
		}
		auto curBytePtr = startBytePtr;
		if (k > 0) {
			immutable kConst = creek.emit_state.emitRuntimeInteger(state, u64Type, cast(ulong) k, creek.emit_state.SignKind.positive);
			curBytePtr = creek.emit_state.emitBinaryCall(state, bytePtrDoir, "std.pointers.element_pointer", startBytePtr, kConst);
		}
		doir.core.strings.StringId newByte = chunkByte;
		if (bitsHere < 8) {
			immutable maskB = creek.emit_state.emitRuntimeInteger(state, u8Type, cast(ulong) byteMask, creek.emit_state.SignKind.positive);
			immutable maskedChunk = creek.emit_state.emitBinaryCall(state, u8Doir, "std.bitwise_and", chunkByte, maskB);
			immutable oldByte = creek.emit_state.emitUnaryCall(state, u8Doir, loadCallee, curBytePtr);
			immutable clrB = creek.emit_state.emitRuntimeInteger(state, u8Type, cast(ulong) (cast(ubyte) (~byteMask)), creek.emit_state.SignKind.positive);
			immutable kept = creek.emit_state.emitBinaryCall(state, u8Doir, "std.bitwise_and", oldByte, clrB);
			newByte = creek.emit_state.emitBinaryCall(state, u8Doir, "std.bitwise_or", kept, maskedChunk);
		}
		if (creek.emit_state.emitBinaryCall(state, u8Doir, storeCallee, curBytePtr, newByte) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
		consumed += bitsHere;
	}
	immutable retVal = extractStoredBitfieldValue(state, target, convertedTarget, maskedLow, u64Type, 64);
	auto result = creek.emit_state.EmittedValue(retVal, target.typeId, false, false, retVal != doir.core.strings.refused);
	result.bitWidth = target.bitWidth;
	return result;
}

/// Whether discarding an unused expression value came from an explicit `(void) expr` cast.
package enum DiscardMode : ubyte {
	implicit_,
	explicitVoidCast,
}

/// Forces an rvalue load when discarding a `volatile` or `_Atomic` lvalue (expression statements, comma LHS, `(void)x`), and warns on discarded `[[nodiscard]]` results.
package bool discardUnusedValue(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue value, DiscardMode mode = DiscardMode.implicit_) {
	if (!value.valid) return false;
	if (mode == DiscardMode.implicit_ && value.isNodiscard && state.warnings.wNodiscard)
		creek.emit_state.emitWarning(state, "ignoring return value declared with `[[nodiscard]]` [-Wunused-result]");
	if (value.isLvalue && (value.isVolatile || value.isAtomic))
		return toRvalue(state, value).valid;
	return true;
}

/// Stores `sourceValue` into a packed struct/union bitfield lvalue `target` via read-modify-write on its backing storage unit.
///
/// Params:
///   state = Emitter state.
///   target = Bitfield lvalue (`target.isBitfield == true`).
///   sourceValue = Value to convert and pack into the bitfield.
///
/// Returns: Converted value stored into the bitfield, or invalid on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitBitfieldStore(state, empty, empty).valid);
/// ---
creek.emit_state.EmittedValue emitBitfieldStore(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, const creek.emit_state.EmittedValue sourceValue) {
	if (!target.valid || !target.isBitfield || !sourceValue.valid) return creek.emit_state.EmittedValue.init;
	immutable convertedTarget = creek.emit_state.emitConvertValue(state, sourceValue, target.typeId);
	if (convertedTarget == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable storageKind = creek.types.typeOf(*state.types, target.bitfieldStorageType).kind;
	if (storageKind != creek.types.TypeKind.array)
		return emitBitfieldStoreWord(state, target, target.doirName, target.bitfieldStorageType, target.bitOffset, convertedTarget);
	immutable uint byteOff = target.bitOffset / 8;
	immutable uint bitInByte = target.bitOffset % 8;
	immutable uint spanBytes = (bitInByte + target.bitWidth + 7) / 8;
	immutable startBytePtr = emitBitfieldStartBytePtr(state, target, byteOff);
	if (startBytePtr == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (!state.emitPureComptime && (spanBytes == 1 || spanBytes == 2 || spanBytes == 4 || spanBytes == 8)) {
		immutable wordType = unsignedWordTypeForBytes(*state.types, spanBytes);
		doir.core.strings.StringId wordPtr = startBytePtr;
		if (spanBytes > 1) {
			immutable wordPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, wordType), state.typesBlock, *state.strings);
			wordPtr = creek.emit_state.emitUnaryCall(state, wordPtrDoir, "std.reinterpret_bits", startBytePtr);
		}
		return emitBitfieldStoreWord(state, target, wordPtr, wordType, bitInByte, convertedTarget);
	}
	return emitBitfieldStoreBytes(state, target, startBytePtr, bitInByte, spanBytes, convertedTarget);
}


// --- helpers -----------------------------------------------------------------

private bool isControlExprRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.blockExpression || rule == rules.switchExpression || rule == rules.labeledExpression;
}

// bounded: `creek.emit_state.maxEmitDepth`, dispatching Creek control-flow expressions to `creek.emit_stmt`
private creek.emit_state.EmittedValue emitControlExpr(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, size_t depth) {
	const rules = &state.grammar.rules;
	if (rule == rules.blockExpression)
		return creek.emit_stmt.emitBlockExprValue(state, node, null, state.expectedTargetType, depth);
	if (rule == rules.switchExpression)
		return creek.emit_switch.emitSwitchExpr(state, node, state.expectedTargetType, creek.emit_switch.SwitchContext.expression, depth);
	return creek.emit_stmt.emitLabeledExprValue(state, node, state.expectedTargetType, depth);
}

private bool isPrattBinaryOp(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.opMul || rule == rules.opDiv || rule == rules.opRem
		|| rule == rules.opAdd || rule == rules.opSub || rule == rules.opShl
		|| rule == rules.opShr || rule == rules.opSpaceship || rule == rules.opLe || rule == rules.opGe
		|| rule == rules.opLt || rule == rules.opGt || rule == rules.opEq
		|| rule == rules.opNe || rule == rules.opBitAnd || rule == rules.opBitXor
		|| rule == rules.opBitOr || rule == rules.opLogAnd || rule == rules.opLogOr;
}

private creek.emit_state.EmittedValue emitIntegerNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	const lit = creek.emit_types.parseIntegerLiteral(state, raw);
	if (lit.kind != creek.emit_types.ConstantKind.integer) return creek.emit_state.EmittedValue.init;
	if (creek.types.typeOf(*state.types, lit.typeId).kind == creek.types.TypeKind.bitInt_)
		return creek.emit_bitint.emitBitIntLiteral(state, lit);
	immutable name = creek.emit_state.emitRuntimeInteger(state, lit.typeId, cast(ulong) lit.signedValue, creek.emit_state.SignKind.positive);
	auto result = creek.emit_state.EmittedValue(name, lit.typeId, false, false, name != doir.core.strings.refused);
	result.isNullPtrConst = (lit.signedValue == 0);
	return result;
}

private creek.emit_state.EmittedValue emitCharNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	const lit = creek.emit_types.parseCharLiteral(state, creek.emit_types.cstTrimmedText(state, node));
	if (lit.kind != creek.emit_types.ConstantKind.integer) return creek.emit_state.EmittedValue.init;
	immutable name = creek.emit_state.emitRuntimeInteger(state, lit.typeId, cast(ulong) lit.signedValue, creek.emit_state.SignKind.positive);
	auto result = creek.emit_state.EmittedValue(name, lit.typeId, false, false, name != doir.core.strings.refused);
	result.isNullPtrConst = (lit.signedValue == 0);
	return result;
}

private creek.emit_state.EmittedValue emitFloatNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	const lit = creek.emit_types.parseFloatLiteral(state, creek.emit_types.cstTrimmedText(state, node));
	if (lit.kind != creek.emit_types.ConstantKind.floating) return creek.emit_state.EmittedValue.init;
	immutable elemKind = creek.types.typeOf(*state.types, lit.typeId).kind;
	const rawText = elemKind == creek.types.TypeKind.ldouble ? lit.rawFloatText : null;
	immutable name = creek.emit_state.emitRuntimeFloat(state, lit.typeId, lit.floatValue, rawText);
	if (name == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (!lit.isImaginary)
		return creek.emit_state.EmittedValue(name, lit.typeId, false, false, true);
	immutable complexKind = elemKind == creek.types.TypeKind.float_
		? creek.types.TypeKind.complexFloat
		: (elemKind == creek.types.TypeKind.ldouble ? creek.types.TypeKind.complexLdouble : creek.types.TypeKind.complexDouble);
	immutable complexType = creek.types.builtinType(*state.types, complexKind);
	immutable complexDoir = creek.types.ensureDoirType(*state.types, complexType, state.typesBlock, *state.strings);
	immutable zeroRe = creek.emit_state.emitRuntimeFloat(state, lit.typeId, 0.0);
	immutable made = creek.emit_state.emitBinaryCall(state, complexDoir, creek.emit_state.complexOpName(complexKind, "make"), zeroRe, name);
	return creek.emit_state.EmittedValue(made, complexType, false, false, made != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitPredefinedNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	const word = creek.emit_types.cstTrimmedText(state, node);
	if (word == "true" || word == "false") {
		immutable boolId = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
		immutable name = creek.emit_state.emitRuntimeInteger(state, boolId, word == "true" ? 1UL : 0UL, creek.emit_state.SignKind.positive);
		return creek.emit_state.EmittedValue(name, boolId, false, false, name != doir.core.strings.refused);
	}
	immutable nullType = creek.types.builtinType(*state.types, creek.types.TypeKind.nullptrT);
	return emitNullPointer(state, nullType);
}

private creek.emit_state.EmittedValue emitNullPointer(ref creek.emit_state.EmitState state, creek.types.TypeId ptrType) {
	immutable doirPtr = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (doirPtr == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable compNull = creek.emit_state.freshName(state, "_cnp_");
	immutable nullCallee = doir.core.strings.intern(*state.strings, "std.pointers.null");
	immutable doir.core.strings.StringId[0] emptyArgs;
	if (doir.core.builders.pushCall(state.activeBlock, compNull, doirPtr, nullCallee, emptyArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (state.emitPureComptime) {
		auto compVal = creek.emit_state.EmittedValue(compNull, ptrType, false, false, true);
		compVal.isNullPtrConst = true;
		return compVal;
	}
	immutable runNull = creek.emit_state.emitUnaryCall(state, doirPtr, "std.comptime_to_runtime", compNull);
	auto runVal = creek.emit_state.EmittedValue(runNull, ptrType, false, false, runNull != doir.core.strings.refused);
	runVal.isNullPtrConst = true;
	return runVal;
}

private creek.emit_state.EmittedValue emitStringNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	fp.string.String decoded;
	scope(exit) fp.string.free(decoded);
	if (!creek.emit_types.decodeAdjacentStrings(state, node, decoded)) return creek.emit_state.EmittedValue.init;
	immutable name = creek.emit_state.emitRuntimeString(state, fp.string.slice(decoded));
	immutable charPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), creek.types.PointerQualifiers.none);
	auto strVal = creek.emit_state.EmittedValue(name, charPtr, false, false, name != doir.core.strings.refused);
	strVal.comptimeStringLen = fp.string.size(decoded);
	strVal.isStringLiteral = true;
	return strVal;
}

private creek.emit_state.EmittedValue emitGlobalSymbolValue(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry sym, const(char)[] resolvedDoirName) {
	if (state.inComptimeExpr || state.emitPureComptime) {
		if (sym.hasConstexprValue)
			return emitComptimeSymbolValue(state, sym, null);
		if (!sym.isConstexprObject || sym.kind != creek.emit_state.SymbolKind.globalSlot) {
			cast(void) creek.emit_state.failEmit(state, "cannot reference mutable runtime global inside `constexpr`");
			return creek.emit_state.EmittedValue.init;
		}
		if (!state.inFunction) {
			immutable refId = doir.core.strings.intern(*state.strings, resolvedDoirName);
			auto ctGlobalVal = creek.emit_state.EmittedValue(refId, sym.typeId, true, false, true, sym.isVolatile, sym.isAtomic);
			ctGlobalVal.isConst = true;
			ctGlobalVal.isComptimeValue = true;
			return ctGlobalVal;
		}
	}
	if (!creek.emit_state.materializeExternSymbol(state, sym)) return creek.emit_state.EmittedValue.init;
	immutable ptrType = creek.types.makePointer(*state.types, sym.typeId);
	immutable ptrDoirType = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable refId = doir.core.strings.intern(*state.strings, resolvedDoirName);
	immutable runtimeAddr = creek.emit_state.emitUnaryCall(state, ptrDoirType, "std.comptime_to_runtime", refId);
	auto globalVal = creek.emit_state.EmittedValue(runtimeAddr, sym.typeId, true, false, runtimeAddr != doir.core.strings.refused, sym.isVolatile, sym.isAtomic);
	globalVal.isConst = sym.isConst || sym.isConstexprObject;
	return globalVal;
}

private creek.emit_state.EmittedValue emitComptimeSymbolValue(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym, const(char)[] resolvedDoirName) {
	if (sym.hasStringConstant) {
		immutable strName = creek.emit_state.emitRuntimeString(state, fp.string.slice(sym.comptimeStringVal));
		auto strVal = creek.emit_state.EmittedValue(strName, creek.types.makeComptimeString(*state.types), false, false, strName != doir.core.strings.refused);
		strVal.comptimeStringLen = fp.string.size(sym.comptimeStringVal);
		return strVal;
	}
	if (resolvedDoirName.length > 0) {
		immutable refId = doir.core.strings.intern(*state.strings, resolvedDoirName);
		if (state.emitPureComptime || creek.types.typeOf(*state.types, sym.typeId).kind == creek.types.TypeKind.doirType)
			return creek.emit_state.EmittedValue(refId, sym.typeId, false, false, true);
		immutable doirType = creek.emit_state.emitTypeName(state, sym.typeId);
		immutable runtimeVal = creek.emit_state.emitUnaryCall(state, doirType, "std.comptime_to_runtime", refId);
		return creek.emit_state.EmittedValue(runtimeVal, sym.typeId, false, false, runtimeVal != doir.core.strings.refused);
	}
	if (creek.types.typeOf(*state.types, sym.typeId).kind == creek.types.TypeKind.pointer)
		return emitNullPointer(state, sym.typeId); // the only `constexpr` pointer parameter value is `nullptr`
	if (sym.hasFloatConstant) {
		immutable fName = creek.emit_state.emitRuntimeFloat(state, sym.typeId, sym.floatConstantValue);
		return creek.emit_state.EmittedValue(fName, sym.typeId, false, false, fName != doir.core.strings.refused);
	}
	immutable isNeg = !sym.isUnsignedConstant && sym.constantValue < 0;
	immutable magnitude = isNeg ? (0UL - cast(ulong) sym.constantValue) : cast(ulong) sym.constantValue;
	immutable valName = creek.emit_state.emitRuntimeInteger(state, sym.typeId, magnitude, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
	auto result = creek.emit_state.EmittedValue(valName, sym.typeId, false, false, valName != doir.core.strings.refused);
	result.isNullPtrConst = (sym.constantValue == 0 && creek.types.isIntegerKind(creek.types.typeOf(*state.types, sym.typeId).kind));
	return result;
}

private creek.emit_state.EmittedValue emitOperatorRef(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	fp.string.String opName;
	scope(exit) fp.string.free(opName);
	if (!creek.emit_operator.extractOperatorDeclaratorName(state, node, opName)) {
		cast(void) creek.emit_state.failEmit(state, "malformed operator reference");
		return creek.emit_state.EmittedValue.init;
	}
	return emitNamedSymbolValue(state, fp.string.slice(opName));
}

private creek.emit_state.EmittedValue emitLocalOrSsaSymbolValue(ref creek.emit_state.EmitState state, const(char)[] name, ref const creek.emit_state.SymbolEntry sym) {
	if (sym.isMoved) {
		cast(void) creek.emit_state.failEmit(state, "use of moved `[[creek::move_only]]` value");
		return creek.emit_state.EmittedValue.init;
	}
	if (sym.kind == creek.emit_state.SymbolKind.localSlot && sym.isLambdaCapture)
		return emitLambdaCaptureRef(state, sym);
	if (state.inComptimeExpr && creek.emit_state.lookupSymbolScopeDepth(state, name) < state.comptimeScopeFloor) {
		cast(void) creek.emit_state.failEmit(state, "cannot reference runtime variable inside `constexpr`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable slotId = doir.core.strings.intern(*state.strings, fp.string.slice(sym.doirName));
	if (sym.kind == creek.emit_state.SymbolKind.ssaValue) {
		if (creek.types.typeOf(*state.types, sym.typeId).kind == creek.types.TypeKind.void_)
			return creek.emit_state.EmittedValue(doir.core.strings.unnamed, sym.typeId, false, true, true);
		auto ssaVal = creek.emit_state.EmittedValue(slotId, sym.typeId, false, false, true);
		ssaVal.isConst = true;
		return ssaVal;
	}
	auto localVal = creek.emit_state.EmittedValue(slotId, sym.typeId, true, false, true, sym.isVolatile, sym.isAtomic);
	localVal.isConst = sym.isConst;
	if (sym.isMemberParam && state.paramScopeDepth < fp.dynarray.size(state.scopes)) {
		foreach (slotIdx, ref paramSym; fp.dynarray.slice(state.scopes[state.paramScopeDepth].symbols)) {
			if (fp.string.slice(paramSym.name) == name && paramSym.isMemberParam) {
				localVal.paramPointerSlot = slotIdx;
				break;
			}
		}
	}
	if (sym.isVla) {
		localVal.vlaCountName = sym.vlaCountName;
		localVal.vlaSizeName = sym.vlaSizeName;
		localVal.vlaDimCounts = sym.vlaDimCounts;
		localVal.vlaDimCount = sym.vlaDimCount;
		localVal.vlaElemType = sym.vlaElemType;
	}
	return localVal;
}

/// Resolves and lowers a named symbol identifier (including local/global slots, lambda captures, comptime constants, and functions) into an `EmittedValue`.
///
/// Params:
///   state = Emitter state.
///   name = Unqualified or `::`-qualified Creek identifier.
///
/// Returns: Resolved `EmittedValue`, or invalid on undeclared identifier or error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!emitNamedSymbolValue(state, "missing").valid);
/// ---
creek.emit_state.EmittedValue emitNamedSymbolValue(ref creek.emit_state.EmitState state, const(char)[] name) {
	if (state.store is null) return creek.emit_state.EmittedValue.init;
	if (creek.emit_ns.isCreekBuiltinName(state, name, "nothing"))
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	if (state.inFunction && (name == "__func__" || name == "__FUNCTION__" || name == "__PRETTY_FUNCTION__")) {
		const fnName = fp.string.slice(state.enclosingFn.cName);
		immutable emittedStr = creek.emit_state.emitRuntimeString(state, fnName);
		immutable charPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), creek.types.PointerQualifiers.const_);
		auto funcStrVal = creek.emit_state.EmittedValue(emittedStr, charPtr, false, false, emittedStr != doir.core.strings.refused);
		funcStrVal.comptimeStringLen = fnName.length;
		funcStrVal.isStringLiteral = true;
		return funcStrVal;
	}
	auto sym = creek.emit_state.lookupSymbol(state, name);
	if (sym is null) {
		if (state.failed) return creek.emit_state.EmittedValue.init;
		creek.emit_state.EmittedValue doirVal;
		immutable passthrough = creek.emit_interop.tryEmitDoirPassthroughValue(state, name, doirVal);
		if (passthrough == creek.emit_interop.DoirInteropOutcome.matched) return doirVal;
		if (passthrough == creek.emit_interop.DoirInteropOutcome.failed) return creek.emit_state.EmittedValue.init;
		fp.string.String message;
		scope(exit) fp.string.free(message);
		cast(void) fp.string.append(message, "undeclared identifier `", name, "`");
		cast(void) creek.emit_state.failEmit(state, fp.string.slice(message));
		return creek.emit_state.EmittedValue.init;
	}
	if (sym.isDeprecated && state.warnings.wDeprecated) {
		fp.string.String depMsg;
		scope(exit) fp.string.free(depMsg);
		cast(void) fp.string.append(depMsg, "use of deprecated declaration `", name, "` [-Wdeprecated-declarations]");
		creek.emit_state.emitWarning(state, fp.string.slice(depMsg));
	}
	const resolvedDoirName = (sym.moduleBlock != ecrs.registry.invalidEntity && sym.moduleBlock == state.rootBlock.block)
		? fp.string.slice(sym.name)
		: fp.string.slice(sym.doirName);
	if (sym.kind == creek.emit_state.SymbolKind.doirSymbol) {
		immutable refId = doir.core.strings.intern(*state.strings, resolvedDoirName);
		if (state.emitPureComptime || state.inComptimeExpr || !state.inFunction)
			return creek.emit_state.EmittedValue(refId, sym.typeId, false, false, true);
		immutable crossed = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "_"), "std.comptime_to_runtime", refId);
		return creek.emit_state.EmittedValue(crossed, sym.typeId, false, false, crossed != doir.core.strings.refused);
	}
	if (sym.kind == creek.emit_state.SymbolKind.comptimeParam || sym.kind == creek.emit_state.SymbolKind.enumConstant || sym.kind == creek.emit_state.SymbolKind.comptimeConstant)
		return emitComptimeSymbolValue(state, *sym, resolvedDoirName);
	if (sym.kind == creek.emit_state.SymbolKind.ssaValue || sym.kind == creek.emit_state.SymbolKind.localSlot)
		return emitLocalOrSsaSymbolValue(state, name, *sym);
	if (sym.kind == creek.emit_state.SymbolKind.globalSlot || sym.kind == creek.emit_state.SymbolKind.externGlobal)
		return emitGlobalSymbolValue(state, *sym, resolvedDoirName);
	if (sym.kind == creek.emit_state.SymbolKind.taggedVariantCtor)
		return creek.emit_slice.emitTaggedVariantValue(state, sym.typeId, cast(size_t) sym.constantValue);
	if (creek.emit_reflect.isReflectionHandle(*sym)) {
		cast(void) creek.emit_state.failEmit(state, "reflection handle requires a property (`.name`, `.type`, `.offset`, `.index`) or `creek::field(obj, f)`");
		return creek.emit_state.EmittedValue.init;
	}
	if (sym.kind == creek.emit_state.SymbolKind.overloadSet) {
		cast(void) creek.emit_state.failEmit(state, "overload set is a compile-time name and cannot be used as a runtime value");
		return creek.emit_state.EmittedValue.init;
	}
	warnErrnoReadInDefer(state, *sym);
	if (!creek.emit_state.materializeExternSymbol(state, *sym)) return creek.emit_state.EmittedValue.init;
	immutable fnId = doir.core.strings.intern(*state.strings, resolvedDoirName);
	auto fnVal = creek.emit_state.EmittedValue(fnId, sym.typeId, false, false, true);
	fnVal.cxxSpecialKind = sym.cxxSpecialKind;
	fnVal.isNoreturn = sym.isNoreturn;
	fnVal.isNodiscard = sym.isNodiscard;
	fnVal.defaultSetIndex = sym.defaultSetIndex;
	return fnVal;
}

// `errno` expands to a call of the C library's accessor (`(*__errno_location())` on glibc and musl) (`CK-ErrnoDefer`).
private void warnErrnoReadInDefer(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym) {
	if (!state.inDeferBody || !state.warnings.wErrnoInDefer || sym.kind != creek.emit_state.SymbolKind.functionDecl) return;
	const linked = fp.string.size(sym.linkName) > 0 ? fp.string.slice(sym.linkName) : fp.string.slice(sym.name);
	if (linked != "__errno_location" || creek.emit_stmt.preservesErrnoAcrossDefers(state)) return;
	creek.emit_state.emitWarning(state, "`errno` read inside a `defer` body holds whatever the cleanup that ran before it left there; capture it where the call fails with `creek::from_errno` [-Werrno-in-defer]");
}

private creek.emit_state.EmittedValue emitLambdaCaptureRef(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym) {
	immutable fieldEntity = creek.emit_state.ensureFieldEntity(state, sym.captureRecordType, sym.captureFieldIndex);
	immutable fieldType = creek.types.typeOf(*state.types, sym.captureRecordType).fields[sym.captureFieldIndex].fieldType;
	immutable fieldPtrType = creek.types.makePointer(*state.types, fieldType);
	immutable fieldPtrDoir = creek.types.ensureDoirType(*state.types, fieldPtrType, state.typesBlock, *state.strings);
	immutable fieldAddr = creek.emit_state.emitBinaryCall(state, fieldPtrDoir, "std.types.field_pointer", sym.captureSelfName, fieldEntity);
	if (fieldAddr == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (sym.isRefCapture) {
		immutable fieldDoir = creek.types.ensureDoirType(*state.types, fieldType, state.typesBlock, *state.strings);
		immutable loadedPtr = creek.emit_state.emitUnaryCall(state, fieldDoir, "std.pointers.load", fieldAddr);
		auto refVal = creek.emit_state.EmittedValue(loadedPtr, sym.typeId, true, false, loadedPtr != doir.core.strings.refused);
		refVal.isConst = sym.isConst;
		return refVal;
	}
	auto capVal = creek.emit_state.EmittedValue(fieldAddr, sym.typeId, true, false, true);
	capVal.isConst = sym.isConst;
	return capVal;
}

// bounded: `creek.emit_state.maxEmitDepth`, primary expression dispatch
private creek.emit_state.EmittedValue emitPrimary(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	if (children.length == 0) return creek.emit_state.EmittedValue.init;
	immutable firstRule = parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId;
	if (firstRule == state.grammar.rules.stringLiteral || firstRule == state.grammar.rules.stringLiterals)
		return emitStringNode(state, node);
	const rawText = creek.emit_types.cstTrimmedText(state, node);
	if (rawText.length > 0 && rawText[0] == '(') {
		immutable savedAllowOr = state.allowDivergingOr;
		state.allowDivergingOr = false;
		scope(exit) state.allowDivergingOr = savedAllowOr;
		return emitExpression(state, children[0], depth);
	}
	return emitExpression(state, children[0], depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, comma expression sequence
private creek.emit_state.EmittedValue emitCommaExpression(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) {
	if (children.length == 0) return creek.emit_state.EmittedValue.init;
	immutable savedAllowOr = state.allowDivergingOr;
	state.allowDivergingOr = false;
	scope(exit) state.allowDivergingOr = savedAllowOr;
	auto current = emitExpression(state, children[0], depth);
	if (!current.valid) return creek.emit_state.EmittedValue.init;
	foreach (child; children[1 .. $]) {
		if (!discardUnusedValue(state, current)) return creek.emit_state.EmittedValue.init;
		immutable next = emitExpression(state, child, depth);
		if (!next.valid) return creek.emit_state.EmittedValue.init;
		current = next;
	}
	return current.isVoid ? current : toRvalue(state, current);
}

private size_t tryEmitPostfixCallHead(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth, ref creek.emit_state.EmittedValue currentOut) @trusted {
	fp.string.String opNameOwned;
	scope(exit) fp.string.free(opNameOwned);
	const(char)[] builtinName = creek.emit_types.cstTrimmedText(state, children[0]);
	immutable headInner = creek.emit_types.findDirectChild(state, children[0], state.grammar.rules.operatorDeclaratorName);
	if (headInner != ecrs.registry.invalidEntity && creek.emit_operator.extractOperatorDeclaratorName(state, headInner, opNameOwned))
		builtinName = fp.string.slice(opNameOwned);
	const creekLeaf = creek.emit_ns.matchCreekBuiltinLeaf(state, builtinName);
	if (creekLeaf.length > 0 || isBuiltinCallName(builtinName)) {
		if (creekLeaf == "overload_set"
			&& children.length >= 3 && creek.emit_types.cstTrimmedText(state, children[2]).length > 0
			&& creek.emit_types.cstTrimmedText(state, children[2])[0] == '(') {
			currentOut = creek.emit_overload.emitInlineOverloadSetCall(state, children[1], children[2], depth + 1);
			return 3;
		}
		currentOut = emitBuiltinCall(state, builtinName, children[1], depth + 1);
		return 2;
	}
	if (auto tmplSym = creek.emit_state.lookupSymbol(state, builtinName)) {
		if (tmplSym.kind == creek.emit_state.SymbolKind.taggedVariantCtor) {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) variantArgs;
			scope(exit) fp.dynarray.free(variantArgs);
			collectCallArguments(state, children[1], variantArgs);
			currentOut = creek.emit_slice.emitTaggedVariantCall(state, tmplSym.typeId, cast(size_t) tmplSym.constantValue, fp.dynarray.slice(variantArgs), depth + 1);
			return 2;
		}
		if (tmplSym.kind == creek.emit_state.SymbolKind.overloadSet) {
			currentOut = emitQualifiedOrDirectOverloadCall(state, builtinName, tmplSym.overloadSetIndex, children[1], depth);
			return 2;
		}
		if (tmplSym.kind == creek.emit_state.SymbolKind.templateFunction) {
			currentOut = emitQualifiedOrDirectTemplateCall(state, builtinName, *tmplSym, children[1], depth);
			return 2;
		}
		if (fp.string.contains(builtinName, "::") && tmplSym.kind == creek.emit_state.SymbolKind.functionDecl) {
			immutable projected = tryEmitQualifiedUsingCall(state, builtinName, *tmplSym, children[1], depth, currentOut);
			if (projected == creek.emit_ns.UfcsOutcome.matched) return 2;
			if (projected == creek.emit_ns.UfcsOutcome.failed) {
				currentOut = creek.emit_state.EmittedValue.init;
				return 2;
			}
		}
	}
	immutable doirOutcome = creek.emit_interop.tryEmitDoirPassthroughCall(state, children[0], children[1], depth + 1, currentOut);
	if (doirOutcome == creek.emit_interop.DoirInteropOutcome.matched) return 2;
	if (doirOutcome == creek.emit_interop.DoirInteropOutcome.failed) {
		currentOut = creek.emit_state.EmittedValue.init;
		return 2;
	}
	return 1;
}

// bounded: `creek.emit_state.maxEmitDepth`, postfix chain (calls, indexing, member access, ++/--)
/// Lowers a slice of `postfix_expression` CST children (calls, indexing, member access, postfix `++`/`--`).
///
/// Params:
///   state = Emitter state.
///   children = Leading primary and postfix-suffix CST entities.
///   depth = Recursion depth counter.
///
/// Returns: Emitted `EmittedValue`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!emitPostfix(state, null, 0).valid);
/// ---
creek.emit_state.EmittedValue emitPostfix(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	if (children.length == 0) return creek.emit_state.EmittedValue.init;
	size_t suffixStart = 1;
	creek.emit_state.EmittedValue current;
	if (children.length >= 2 && creek.emit_types.cstTrimmedText(state, children[1]).length > 0 && creek.emit_types.cstTrimmedText(state, children[1])[0] == '(') {
		suffixStart = tryEmitPostfixCallHead(state, children, depth, current);
		if (suffixStart > 1 && !current.valid) return current;
	}
	if (suffixStart == 1 && children.length >= 2) {
		const headName = creek.emit_types.cstTrimmedText(state, children[0]);
		const firstSufText = creek.emit_types.cstTrimmedText(state, children[1]);
		if (firstSufText.length > 0 && firstSufText[0] == '.') {
			if (const reflSym = creek.emit_state.lookupSymbol(state, headName)) {
				if (creek.emit_reflect.isReflectionHandle(*reflSym)) {
					immutable propNode = creek.emit_types.findMemberIdent(state, children[1]);
					current = creek.emit_reflect.emitReflectionPropertyValue(state, *reflSym, creek.emit_types.extractIdentifierText(state, propNode));
					if (!current.valid) return current;
					suffixStart = 2;
				}
			}
		}
	}
	if (suffixStart == 1) {
		current = emitExpression(state, children[0], depth);
		if (!current.valid) return current;
	}
	size_t index = suffixStart;
	while (index < children.length) {
		immutable suffix = children[index];
		const text = creek.emit_types.cstTrimmedText(state, suffix);
		if (text.length == 0) { ++index; continue; }
		if (text[0] == '(') {
			current = emitCall(state, current, suffix, depth + 1);
			++index;
		} else if (text[0] == '[') {
			immutable sliceNode = parse.cst.syntaxNodeOf(*state.store, suffix).ruleId == state.grammar.rules.sliceSuffix
				? suffix
				: creek.emit_types.findDirectChild(state, suffix, state.grammar.rules.sliceSuffix);
			current = sliceNode != ecrs.registry.invalidEntity
				? creek.emit_slice.emitSliceRangeOp(state, current, sliceNode, depth + 1)
				: emitSubscript(state, current, suffix, depth + 1);
			++index;
		} else if (text[0] == '.' || fp.string.startsWith(text, "->")) {
			size_t consumed = 1;
			immutable accessKind = text[0] == '-' ? creek.emit_ns.MemberAccessKind.arrow : creek.emit_ns.MemberAccessKind.dot;
			current = emitPostfixMemberStep(state, current, children, index, accessKind, depth, consumed);
			index += consumed;
		} else if (text == "++" || text == "--") {
			creek.emit_state.EmittedValue opRes;
			immutable outcome = creek.emit_operator.tryEmitUnaryOperator(state, text, current, creek.emit_operator.IncDecPosition.postfix, depth + 1, opRes);
			if (outcome == creek.emit_operator.OperatorOutcome.matched)
				current = opRes;
			else if (outcome == creek.emit_operator.OperatorOutcome.failed)
				return creek.emit_state.EmittedValue.init;
			else
				current = emitIncDec(state, current, text == "++", false);
			++index;
		} else if (fp.string.startsWith(text, "?.") || fp.string.startsWith(text, "?->")) {
			size_t consumed = 1;
			immutable accessKind = fp.string.startsWith(text, "?->") ? creek.emit_ns.MemberAccessKind.arrow : creek.emit_ns.MemberAccessKind.dot;
			current = creek.emit_error.emitOptionalMemberStep(state, current, children, index, accessKind, depth, consumed);
			index += consumed;
		} else {
			++index;
		}
		if (!current.valid) return current;
	}
	return current;
}

/// Lowers a `.member` or `->member` postfix step (including built-in slice helpers, UFCS, `operator.`, and field projection).
package creek.emit_state.EmittedValue emitPostfixMemberStep(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, const(ecrs.registry.EntityId)[] children, size_t index, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	consumedOut = 1;
	immutable isArrow = accessKind == creek.emit_ns.MemberAccessKind.arrow;
	immutable suffix = children[index];
	creek.emit_state.EmittedValue base = receiver;
	if (isArrow) {
		creek.emit_state.EmittedValue chainedPtr;
		immutable chOut = creek.emit_operator.tryChainArrowOperator(state, base, depth + 1, chainedPtr);
		if (chOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
		if (chOut == creek.emit_operator.OperatorOutcome.matched) base = chainedPtr;
	}
	immutable hasCall = index + 1 < children.length && creek.emit_types.cstTrimmedText(state, children[index + 1]).length > 0
		&& creek.emit_types.cstTrimmedText(state, children[index + 1])[0] == '(';
	if (hasCall && !isArrow) {
		immutable sliceIdent = creek.emit_types.findDirectChild(state, suffix, state.grammar.rules.identifier);
		const builtinMethodName = creek.emit_types.extractIdentifierText(state, sliceIdent);
		if (creek.types.typeOf(*state.types, base.typeId).kind == creek.types.TypeKind.slice && builtinMethodName == "at") {
			consumedOut = 2;
			return creek.emit_slice.emitSliceAtCall(state, base, children[index + 1], depth + 1);
		}
		if (builtinMethodName == "subslice" && creek.emit_slice.isBuiltinLengthReceiver(state, base)) {
			consumedOut = 2;
			return creek.emit_slice.emitSliceSubsliceCall(state, base, children[index + 1], depth + 1);
		}
		if (builtinMethodName == "length" && creek.emit_slice.isBuiltinLengthReceiver(state, base)) {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) lenArgs;
			scope(exit) fp.dynarray.free(lenArgs);
			collectCallArguments(state, children[index + 1], lenArgs);
			if (fp.dynarray.size(lenArgs) == 0) {
				consumedOut = 2;
				return creek.emit_slice.emitLengthOfEmittedValue(state, base);
			}
		}
		if (builtinMethodName == "pointer" && creek.emit_slice.isBuiltinLengthReceiver(state, base)) {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) ptrArgs;
			scope(exit) fp.dynarray.free(ptrArgs);
			collectCallArguments(state, children[index + 1], ptrArgs);
			if (fp.dynarray.size(ptrArgs) == 0) {
				consumedOut = 2;
				return creek.emit_slice.emitPointerOfEmittedValue(state, base);
			}
		}
	}
	if (hasCall) {
		immutable recvExprNode = index == 1 ? children[0] : ecrs.registry.invalidEntity;
		creek.emit_state.EmittedValue ufcsResult;
		immutable outcome = creek.emit_ns.tryEmitUfcsCall(state, base, suffix, children[index + 1], accessKind, depth + 1, ufcsResult, recvExprNode);
		if (outcome == creek.emit_ns.UfcsOutcome.matched) {
			consumedOut = 2;
			return ufcsResult;
		}
		if (outcome == creek.emit_ns.UfcsOutcome.failed)
			return creek.emit_state.EmittedValue.init;
		if (isArrow && base.typeId != creek.types.invalidType
			&& creek.types.typeOf(*state.types, creek.emit_types.decayType(*state.types, base.typeId)).kind != creek.types.TypeKind.pointer) {
			cast(void) creek.emit_state.failEmit(state, "no mutating method or `operator->` found for `->` call on value");
			return creek.emit_state.EmittedValue.init;
		}
	}
	return emitMemberAccess(state, base, suffix, isArrow);
}

/// Target role for `emitProjectUsingPath` (`CK-UsingField`).
enum ProjectionTarget : ubyte {
	leafField = 0, /// Final step is the accessed leaf field (do not dereference pointer leaf).
	usingReceiver = 1, /// All steps are `using` hops yielding the embedded receiver lvalue (dereference pointer hops).
}

/// Projects `receiver` through a `using` field hop chain (`steps`), dereferencing pointer `using` fields and propagating `const`/`volatile` qualifiers (`CK-UsingField`).
///
/// Params:
///   state = Emitter state.
///   receiver = Starting record value, record lvalue, or pointer-to-record.
///   startRecordId = Outer record `TypeId`.
///   steps = Sequence of 0-based field indices along the `using` chain.
///   accessKind = `MemberAccessKind.dot` or `MemberAccessKind.arrow` for the starting receiver.
///   target = Whether the last step is a leaf field or a `using` receiver sub-object.
///
/// Returns: Projected lvalue `EmittedValue`, or invalid `EmittedValue` on error.
///
/// Examples:
/// ---
/// static import creek.emit_ns;
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitProjectUsingPath(state, empty, creek.types.invalidType, null, creek.emit_ns.MemberAccessKind.dot, ProjectionTarget.leafField).valid);
/// ---
creek.emit_state.EmittedValue emitProjectUsingPath(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, creek.types.TypeId startRecordId, const(size_t)[] steps, creek.emit_ns.MemberAccessKind accessKind, ProjectionTarget target) @trusted {
	if (!receiver.valid || startRecordId == creek.types.invalidType || steps.length == 0)
		return creek.emit_state.EmittedValue.init;
	creek.emit_state.EmittedValue current = receiver;
	creek.types.TypeId currentRecord = startRecordId;
	bool inheritedVolatile = receiver.isVolatile;
	bool containerConst = receiver.isConst;
	if (accessKind == creek.emit_ns.MemberAccessKind.arrow) {
		current = toRvalue(state, receiver);
		if (!current.valid || creek.types.typeOf(*state.types, current.typeId).kind != creek.types.TypeKind.pointer) {
			cast(void) creek.emit_state.failEmit(state, "arrow operator requires a pointer to struct or union");
			return creek.emit_state.EmittedValue.init;
		}
		current.paramPointeeSlot = current.paramPointerSlot;
		currentRecord = creek.types.typeOf(*state.types, current.typeId).inner;
		immutable ptrQuals = cast(ubyte) creek.types.typeOf(*state.types, current.typeId).pointerQuals;
		inheritedVolatile = (ptrQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
		containerConst = (ptrQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	} else if (!current.isLvalue) {
		if (creek.types.typeOf(*state.types, currentRecord).kind != creek.types.TypeKind.record
			&& creek.types.typeOf(*state.types, currentRecord).kind != creek.types.TypeKind.slice) {
			cast(void) creek.emit_state.failEmit(state, "member access requires a struct or union");
			return creek.emit_state.EmittedValue.init;
		}
		immutable recDoir = creek.types.ensureDoirType(*state.types, currentRecord, state.typesBlock, *state.strings);
		immutable ptrType = creek.types.makePointer(*state.types, currentRecord);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
		immutable tmpSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", recDoir);
		if (tmpSlot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", tmpSlot, current.doirName) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
		current = creek.emit_state.EmittedValue(tmpSlot, currentRecord, true, false, true);
		containerConst = true;
	}
	foreach (stepPosition; 0 .. steps.length) {
		immutable stepVal = emitRecordFieldAddrByIndex(state, current, currentRecord, steps[stepPosition], FieldAccessQuals(inheritedVolatile, containerConst));
		if (!stepVal.valid) return creek.emit_state.EmittedValue.init;
		immutable isFinalLeaf = target == ProjectionTarget.leafField && stepPosition + 1 == steps.length;
		if (isFinalLeaf) return stepVal;
		const stepTypeInfo = &creek.types.typeOf(*state.types, stepVal.typeId);
		if (stepTypeInfo.kind == creek.types.TypeKind.pointer) {
			immutable loadedPtr = toRvalue(state, stepVal);
			if (!loadedPtr.valid) return creek.emit_state.EmittedValue.init;
			immutable hopQuals = cast(ubyte) stepTypeInfo.pointerQuals;
			inheritedVolatile = (hopQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
			containerConst = (hopQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
			currentRecord = stepTypeInfo.inner;
			current = creek.emit_state.EmittedValue(loadedPtr.doirName, currentRecord, true, false, true, inheritedVolatile);
			current.isConst = containerConst;
		} else {
			current = stepVal;
			currentRecord = stepVal.typeId;
			containerConst = stepVal.isConst;
			inheritedVolatile = stepVal.isVolatile;
		}
	}
	return current;
}

// bounded: `creek.emit_state.maxEmitDepth`, function call arguments
/// Lowers a call `postfix_suffix` against an already-evaluated callable `EmittedValue`.
///
/// Params:
///   state = Emitter state.
///   callee = Callable function, pointer, or struct with `operator()`.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Emitted call result `EmittedValue`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue callee;
/// assert(!emitCall(state, callee, ecrs.registry.invalidEntity, 0).valid);
/// ---
creek.emit_state.EmittedValue emitCall(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue callee, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	if (!callee.valid || callee.typeId == creek.types.invalidType)
		return creek.emit_state.EmittedValue.init;
	if (creek.types.typeOf(*state.types, callee.typeId).specialRecord == creek.types.SpecialRecordKind.functionRef)
		return creek.emit_lambda.emitFunctionRefCall(state, callee, suffixNode, depth + 1);
	if (creek.types.typeOf(*state.types, callee.typeId).kind == creek.types.TypeKind.record) {
		creek.emit_state.EmittedValue opRes;
		immutable outcome = creek.emit_operator.tryEmitCallOperator(state, callee, suffixNode, depth + 1, opRes);
		if (outcome == creek.emit_operator.OperatorOutcome.matched) return opRes;
		if (outcome == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	}
	creek.types.TypeId fnTypeId = callee.typeId;
	creek.emit_state.EmittedValue calleeVal = callee;
	if (creek.types.typeOf(*state.types, fnTypeId).kind == creek.types.TypeKind.pointer) {
		calleeVal = toRvalue(state, callee);
		fnTypeId = creek.types.typeOf(*state.types, fnTypeId).inner;
	}
	if (creek.types.typeOf(*state.types, fnTypeId).kind != creek.types.TypeKind.function_) {
		cast(void) creek.emit_state.failEmit(state, "called value is not a function");
		return creek.emit_state.EmittedValue.init;
	}
	immutable returnType = creek.types.typeOf(*state.types, fnTypeId).inner;
	immutable fixedCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).parameters);
	immutable isVariadic = creek.types.typeOf(*state.types, fnTypeId).variadic == creek.types.VariadicKind.variadic;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectCallArguments(state, suffixNode, argNodes);

	if (creek.types.isParameterizedFunction(*state.types, fnTypeId))
		return creek.emit_comptime.emitParameterizedCall(state, calleeVal.doirName, fnTypeId, fp.dynarray.slice(argNodes), depth + 1, callee.defaultSetIndex);
	immutable minArgs = creek.emit_state.minRequiredParams(state, fnTypeId, callee.defaultSetIndex);
	if (fp.dynarray.size(argNodes) < minArgs || (!isVariadic && fp.dynarray.size(argNodes) > fixedCount)) {
		cast(void) creek.emit_state.failEmit(state, "wrong number of arguments in function call");
		return creek.emit_state.EmittedValue.init;
	}
	if (creek.types.typeOf(*state.types, fnTypeId).fnStage == creek.types.FunctionStage.alwaysComptime && !state.inComptimeExpr)
		return emitAlwaysComptimeCall(state, calleeVal.doirName, fnTypeId, fp.dynarray.slice(argNodes), depth + 1, callee.defaultSetIndex);

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds;
	scope(exit) fp.dynarray.free(argIds);
	immutable dtorMark = fp.dynarray.size(state.pendingCallDtors);
	scope(exit) creek.emit_cxx.discardPendingNonTrivialDtors(state, dtorMark);
	if (!emitConvertedCallArgs(state, fnTypeId, fixedCount, fp.dynarray.slice(argNodes), argIds, depth))
		return creek.emit_state.EmittedValue.init;
	if (fp.dynarray.size(argNodes) < fixedCount
		&& !emitOmittedDefaultArgs(state, fnTypeId, callee.defaultSetIndex, fp.dynarray.size(argNodes), fixedCount, argIds, depth))
		return creek.emit_state.EmittedValue.init;

	immutable isVoid = creek.types.typeOf(*state.types, returnType).kind == creek.types.TypeKind.void_;
	immutable resultName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_call_");
	immutable returnDoirType = creek.emit_cxx.callDoirReturnType(state, fnTypeId, callee.cxxSpecialKind);
	if (doir.core.builders.pushCall(state.activeBlock, resultName, returnDoirType, calleeVal.doirName, fp.dynarray.slice(argIds)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!creek.emit_cxx.flushPendingNonTrivialDtors(state, dtorMark))
		return creek.emit_state.EmittedValue.init;
	doir.core.strings.StringId effectiveResult = resultName;
	if (!isVoid && !creek.types.hasRuntimeParameters(*state.types, fnTypeId) && !state.inComptimeExpr && !state.emitPureComptime
		&& creek.types.typeOf(*state.types, fnTypeId).fnStage == creek.types.FunctionStage.dual) {
		effectiveResult = creek.emit_state.emitUnaryCall(state, returnDoirType, "std.comptime_to_runtime", resultName);
		if (effectiveResult == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	}
	if (callee.isNoreturn)
		state.blockTerminated = true;
	if (fp.dynarray.size(argNodes) > 0)
		creek.emit_cxx.recordRaiiDestructorCallByKind(state, callee.cxxSpecialKind, argNodes[0]);
	auto callRes = creek.emit_cxx.applyCxxRefReturn(state, creek.emit_state.EmittedValue(effectiveResult, returnType, false, isVoid, true));
	callRes.isNodiscard = !isVoid && (callee.isNodiscard || creek.types.typeOf(*state.types, returnType).isNodiscard);
	if (!callRes.isLvalue) creek.emit_cxx.warnUnnamedRaiiTemporary(state, callRes.typeId);
	return callRes;
}

private bool emitConvertedCallArgs(ref creek.emit_state.EmitState state, creek.types.TypeId fnTypeId, size_t fixedCount, const(ecrs.registry.EntityId)[] argNodes, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds, size_t depth) @trusted {
	foreach (index, argNode; argNodes) {
		immutable bracedArg = creek.emit_init.findTargetBracedNode(state, argNode);
		if (bracedArg != ecrs.registry.invalidEntity && index >= fixedCount)
			return creek.emit_state.failEmit(state, "target-typed braced initializer cannot be passed to a variadic parameter");
		immutable savedArgExpected = state.expectedTargetType;
		state.expectedTargetType = index < fixedCount ? creek.types.typeOf(*state.types, fnTypeId).parameters[index] : creek.types.invalidType;
		immutable rawArg = bracedArg != ecrs.registry.invalidEntity
			? creek.emit_init.emitTargetBracedValue(state, creek.types.typeOf(*state.types, fnTypeId).parameters[index], bracedArg, depth + 1)
			: emitExpression(state, argNode, depth);
		state.expectedTargetType = savedArgExpected;
		if (!rawArg.valid) return false;
		immutable converted = index < fixedCount
			? creek.emit_lambda.convertArgPreservingFnRef(state, rawArg, creek.types.typeOf(*state.types, fnTypeId).parameters[index], argNode, creek.emit_lambda.ArgConvertContext.callArg)
			: creek.emit_lambda.convertVariadicCallArg(state, rawArg, creek.types.typeOf(*state.types, fnTypeId).variadic);
		if (converted == doir.core.strings.refused || !fp.dynarray.pushBack(argIds, converted))
			return false;
	}
	return true;
}

/// Emits omitted trailing default arguments (`providedCount .. fixedCount`) for a function call (`F-Default`).
package bool emitOmittedDefaultArgs(ref creek.emit_state.EmitState state, creek.types.TypeId fnTypeId, uint defaultSetIndex, size_t providedCount, size_t fixedCount, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds, size_t depth) @trusted {
	const defSet = creek.emit_state.getParamDefaultSet(state, defaultSetIndex);
	foreach (paramIdx; providedCount .. fixedCount) {
		if (paramIdx >= defSet.length || !defSet[paramIdx].hasDefault)
			return creek.emit_state.failEmit(state, "wrong number of arguments in function call");
		immutable defNode = defSet[paramIdx].initNode;
		immutable savedRoot = state.cstRoot;
		if (defSet[paramIdx].cstRoot != ecrs.registry.invalidEntity)
			state.cstRoot = defSet[paramIdx].cstRoot;
		immutable targetType = creek.types.typeOf(*state.types, fnTypeId).parameters[paramIdx];
		immutable savedExpected = state.expectedTargetType;
		state.expectedTargetType = targetType;
		scope(exit) {
			state.expectedTargetType = savedExpected;
			state.cstRoot = savedRoot;
		}
		immutable bracedArg = creek.emit_init.findTargetBracedNode(state, defNode);
		immutable rawArg = bracedArg != ecrs.registry.invalidEntity
			? creek.emit_init.emitTargetBracedValue(state, targetType, bracedArg, depth + 1)
			: emitExpression(state, defNode, depth + 1);
		if (!rawArg.valid) return false;
		immutable converted = creek.emit_lambda.convertArgPreservingFnRef(state, rawArg, targetType, defNode, creek.emit_lambda.ArgConvertContext.callArg);
		if (converted == doir.core.strings.refused || !fp.dynarray.pushBack(argIds, converted))
			return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating folded comptime arguments into `targetBlock`
private bool emitFoldedComptimeArgs(ref creek.emit_state.EmitState state, creek.types.TypeId fnTypeId, const(ecrs.registry.EntityId)[] argNodes, doir.core.builders.BlockBuilder targetBlock, bool emitPure, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds, size_t depth, uint defaultSetIndex = 0) @trusted {
	immutable fixedCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).parameters);
	const defSet = creek.emit_state.getParamDefaultSet(state, defaultSetIndex);
	immutable totalCount = argNodes.length < fixedCount ? fixedCount : argNodes.length;
	foreach (index; 0 .. totalCount) {
		immutable useDefault = index >= argNodes.length;
		immutable argNode = useDefault ? defSet[index].initNode : argNodes[index];
		immutable savedRoot = state.cstRoot;
		if (useDefault && defSet[index].cstRoot != ecrs.registry.invalidEntity)
			state.cstRoot = defSet[index].cstRoot;
		scope(exit) state.cstRoot = savedRoot;
		immutable targetType = index < fixedCount
			? creek.types.typeOf(*state.types, fnTypeId).parameters[index]
			: creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		auto folded = creek.emit_types.evaluateComptimeOrFold(state, argNode, targetType, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind == creek.emit_types.ConstantKind.invalid)
			return creek.emit_state.failEmit(state, "argument to `constexpr` function must be known at compile time");
		immutable savedBlockId = state.activeBlock.block;
		immutable savedPure = state.emitPureComptime;
		state.activeBlock.block = targetBlock.block;
		state.emitPureComptime = emitPure;
		scope(exit) {
			state.activeBlock.block = savedBlockId;
			state.emitPureComptime = savedPure;
		}
		doir.core.strings.StringId argId = doir.core.strings.refused;
		if (folded.kind == creek.emit_types.ConstantKind.floating) {
			argId = creek.emit_state.emitRuntimeFloat(state, targetType, folded.floatValue, folded.rawFloatText);
		} else {
			immutable isNeg = creek.types.isSignedKind(creek.types.typeOf(*state.types, targetType).kind) && !folded.isUnsigned && folded.signedValue < 0;
			immutable magnitude = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
			argId = creek.emit_state.emitRuntimeInteger(state, targetType, magnitude, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
		}
		if (argId == doir.core.strings.refused || !fp.dynarray.pushBack(argIds, argId))
			return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, materializing an aggregate `always_comptime` call via a frozen static slot
private creek.emit_state.EmittedValue emitAlwaysComptimeAggregateCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeName, creek.types.TypeId fnTypeId, creek.types.TypeId returnType, const(ecrs.registry.EntityId)[] argNodes, size_t depth, uint defaultSetIndex = 0) @trusted {
	immutable retDoir = creek.emit_state.emitTypeName(state, returnType);
	immutable ptrType = creek.types.makePointer(*state.types, returnType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable slotName = creek.emit_state.freshName(state, "_ct_agg_");
	immutable fnTypeName = creek.emit_state.freshName(state, "_ct_agg_init_t_");
	immutable fnName = creek.emit_state.freshName(state, "_ct_agg_init_");
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable slotParam = doir.core.strings.intern(*state.strings, "_slot");
	immutable doir.core.strings.StringId[1] allocArgs = [retDoir];
	immutable doir.core.strings.StringId[1] flagArgs = [fnTypeName];
	if (doir.core.builders.pushCall(state.rootBlock, slotName, ptrDoir, doir.core.strings.intern(*state.strings, "std.static.allocate"), allocArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	immutable fnTypeEnt = doir.core.builders.pushFunctionType(state.rootBlock, fnTypeName, typeId);
	if (fnTypeEnt == ecrs.registry.invalidEntity
		|| doir.core.builders.pushParameter(*state.store, fnTypeEnt, slotParam, ptrDoir) == ecrs.registry.invalidEntity
		|| !doir.core.builders.setReturnType(*state.store, fnTypeEnt, intDoir)
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "std.types.always_comptime"), flagArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	auto bodyBlock = doir.core.builders.pushBlock(state.rootBlock, fnName, fnTypeName);
	if (bodyBlock.block == ecrs.registry.invalidEntity) return creek.emit_state.EmittedValue.init;
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds;
	scope(exit) fp.dynarray.free(argIds);
	if (!emitFoldedComptimeArgs(state, fnTypeId, argNodes, bodyBlock, false, argIds, depth + 1, defaultSetIndex))
		return creek.emit_state.EmittedValue.init;
	immutable valName = creek.emit_state.freshName(state, "_ct_val_");
	immutable okName = doir.core.strings.intern(*state.strings, "_ok");
	immutable doir.core.strings.StringId[2] storeArgs = [slotParam, valName];
	immutable doir.core.strings.StringId[1] freezeArgs = [slotParam];
	immutable doir.core.strings.StringId[1] retArgs = [okName];
	immutable doir.core.strings.StringId[1] initCallArgs = [slotName];
	if (doir.core.builders.pushCall(bodyBlock, valName, retDoir, calleeName, fp.dynarray.slice(argIds)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, retDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), storeArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, ptrDoir, doir.core.strings.intern(*state.strings, "std.static.freeze_read_only"), freezeArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(bodyBlock, okName, intDoir, doir.core.components.ast.integerConstant(1)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, intDoir, fnName, initCallArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	immutable rtPtr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.comptime_to_runtime", slotName);
	if (rtPtr == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable rtVal = creek.emit_state.emitUnaryCall(state, retDoir, "std.pointers.load", rtPtr);
	return creek.emit_state.EmittedValue(rtVal, returnType, false, false, rtVal != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, calling a `comptime` function from runtime code
private creek.emit_state.EmittedValue emitAlwaysComptimeCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeName, creek.types.TypeId fnTypeId, const(ecrs.registry.EntityId)[] argNodes, size_t depth, uint defaultSetIndex = 0) @trusted {
	immutable returnType = creek.types.typeOf(*state.types, fnTypeId).inner;
	immutable returnKind = creek.types.typeOf(*state.types, returnType).kind;
	immutable isVoid = returnKind == creek.types.TypeKind.void_;
	immutable isAggregate = returnKind == creek.types.TypeKind.record
		|| returnKind == creek.types.TypeKind.slice
		|| returnKind == creek.types.TypeKind.array;
	if (isAggregate && !state.emitPureComptime)
		return emitAlwaysComptimeAggregateCall(state, calleeName, fnTypeId, returnType, argNodes, depth, defaultSetIndex);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds;
	scope(exit) fp.dynarray.free(argIds);
	if (!emitFoldedComptimeArgs(state, fnTypeId, argNodes, state.activeBlock, true, argIds, depth, defaultSetIndex))
		return creek.emit_state.EmittedValue.init;
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, returnType);
	immutable compRes = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ct_call_");
	if (doir.core.builders.pushCall(state.activeBlock, compRes, retDoir, calleeName, fp.dynarray.slice(argIds)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (isVoid || state.emitPureComptime)
		return creek.emit_state.EmittedValue(compRes, returnType, false, isVoid, true);
	immutable rtRes = creek.emit_state.emitUnaryCall(state, retDoir, "std.comptime_to_runtime", compRes);
	return creek.emit_state.EmittedValue(rtRes, returnType, false, false, rtRes != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting call arguments
private void collectCallArguments(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == state.grammar.rules.argumentExpression)
			cast(void) fp.dynarray.pushBack(output, child);
		else
			collectCallArguments(state, child, output, depth + 1);
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, pointer/array subscripting
private creek.emit_state.EmittedValue emitSubscript(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	if (base.valid && base.typeId != creek.types.invalidType
		&& creek.types.typeOf(*state.types, base.typeId).kind == creek.types.TypeKind.slice) {
		immutable indexNode = creek.emit_types.findDirectChild(state, suffixNode, state.grammar.rules.expression);
		return creek.emit_slice.emitSliceSubscript(state, base, indexNode, depth + 1);
	}
	if (base.valid && base.typeId != creek.types.invalidType
		&& creek.types.typeOf(*state.types, base.typeId).kind == creek.types.TypeKind.vector_) {
		immutable indexNode = creek.emit_types.findDirectChild(state, suffixNode, state.grammar.rules.expression);
		return emitVectorSubscript(state, base, indexNode, depth + 1);
	}
	if (base.valid && base.typeId != creek.types.invalidType
		&& creek.types.typeOf(*state.types, base.typeId).kind == creek.types.TypeKind.record) {
		creek.emit_state.EmittedValue opRes;
		immutable outcome = creek.emit_operator.tryEmitSubscriptOperator(state, base, suffixNode, depth + 1, opRes);
		if (outcome == creek.emit_operator.OperatorOutcome.matched) return opRes;
		if (outcome == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	}
	creek.emit_state.EmittedValue basePtr = toRvalue(state, base);
	immutable indexNode = creek.emit_types.findDirectChild(state, suffixNode, state.grammar.rules.expression);
	if (basePtr.valid && creek.types.typeOf(*state.types, basePtr.typeId).kind == creek.types.TypeKind.comptimeString) {
		auto idxConst = creek.emit_types.evaluateConstantExpr(state, indexNode, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(idxConst);
		if (idxConst.kind == creek.emit_types.ConstantKind.integer
			&& (idxConst.signedValue < 0 || cast(ulong) idxConst.signedValue >= base.comptimeStringLen)) {
			cast(void) creek.emit_state.failEmit(state, "`constexpr` string index out of bounds");
			return creek.emit_state.EmittedValue.init;
		}
		immutable constCharPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), creek.types.PointerQualifiers.const_);
		basePtr.typeId = constCharPtr;
	}
	if (!basePtr.valid || creek.types.typeOf(*state.types, basePtr.typeId).kind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "subscripted value is not a pointer or array");
		return creek.emit_state.EmittedValue.init;
	}
	immutable indexVal = emitRvalue(state, indexNode, depth);
	if (!indexVal.valid) return creek.emit_state.EmittedValue.init;
	immutable ptrSizeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable scaledIndex = creek.emit_state.emitConvert(state, indexVal.doirName, indexVal.typeId, ptrSizeId);
	if (base.vlaDimCount > 1)
		return emitMultiDimVlaSubscript(state, base, basePtr, scaledIndex);
	immutable ptrDoirType = creek.types.containsTypeParam(*state.types, basePtr.typeId)
		? doir.core.strings.intern(*state.strings, "_")
		: creek.emit_state.emitTypeName(state, basePtr.typeId);
	immutable elemAddr = creek.emit_state.emitBinaryCall(state, ptrDoirType, "std.pointers.element_pointer", basePtr.doirName, scaledIndex);
	immutable elemType = creek.types.typeOf(*state.types, basePtr.typeId).inner;
	immutable quals = creek.types.typeOf(*state.types, basePtr.typeId).pointerQuals;
	immutable isVol = (cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	immutable isAtom = (cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	auto subVal = creek.emit_state.EmittedValue(elemAddr, elemType, true, false, elemAddr != doir.core.strings.refused, isVol, isAtom);
	subVal.isConst = (cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	subVal.paramPointeeSlot = basePtr.paramPointerSlot != fp.pointer.notFound ? basePtr.paramPointerSlot : base.paramPointeeSlot;
	return subVal;
}

private creek.emit_state.EmittedValue emitMultiDimVlaSubscript(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, const creek.emit_state.EmittedValue basePtr, doir.core.strings.StringId indexU64) {
	immutable u64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	doir.core.strings.StringId rowStride = base.vlaDimCounts[1];
	foreach (dimIdx; 2 .. base.vlaDimCount)
		rowStride = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", rowStride, base.vlaDimCounts[dimIdx]);
	immutable elemOffset = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", indexU64, rowStride);
	immutable ptrDoir = creek.emit_state.emitTypeName(state, basePtr.typeId);
	immutable rowPtr = creek.emit_state.emitBinaryCall(state, ptrDoir, "std.pointers.element_pointer", basePtr.doirName, elemOffset);
	immutable elemDoir = creek.types.ensureDoirType(*state.types, base.vlaElemType, state.typesBlock, *state.strings);
	immutable elemSizeComp = creek.emit_state.emitUnaryCall(state, u64Doir, "creek.ops.sizeof_bytes", elemDoir);
	immutable elemSizeRt = creek.emit_state.emitUnaryCall(state, u64Doir, "std.comptime_to_runtime", elemSizeComp);
	immutable rowBytes = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", rowStride, elemSizeRt);
	auto rowVal = creek.emit_state.EmittedValue(rowPtr, basePtr.typeId, false, false, rowPtr != doir.core.strings.refused);
	rowVal.vlaElemType = base.vlaElemType;
	rowVal.vlaDimCount = cast(ubyte) (base.vlaDimCount - 1);
	foreach (i; 0 .. rowVal.vlaDimCount)
		rowVal.vlaDimCounts[i] = base.vlaDimCounts[i + 1];
	rowVal.vlaCountName = rowVal.vlaDimCounts[0];
	rowVal.vlaSizeName = rowBytes;
	return rowVal;
}

private creek.emit_state.EmittedValue emitMemberAccess(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, ecrs.registry.EntityId suffixNode, bool isArrow) @trusted {
	if (creek.emit_types.findDirectChild(state, suffixNode, state.grammar.rules.qualifiedMemberName) != ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "qualified member access requires a call expression");
		return creek.emit_state.EmittedValue.init;
	}
	immutable identNode = creek.emit_types.findMemberIdent(state, suffixNode);
	const fieldName = creek.emit_types.extractIdentifierText(state, identNode);
	creek.types.TypeId recordId = receiver.typeId;
	if (isArrow) {
		immutable baseType = creek.emit_types.decayType(*state.types, receiver.typeId);
		if (baseType == creek.types.invalidType || creek.types.typeOf(*state.types, baseType).kind != creek.types.TypeKind.pointer) {
			cast(void) creek.emit_state.failEmit(state, "arrow operator requires a pointer to struct or union");
			return creek.emit_state.EmittedValue.init;
		}
		recordId = creek.types.typeOf(*state.types, baseType).inner;
	}
	if (recordId == creek.types.invalidType
		|| (creek.types.typeOf(*state.types, recordId).kind != creek.types.TypeKind.record
			&& creek.types.typeOf(*state.types, recordId).kind != creek.types.TypeKind.slice)) {
		cast(void) creek.emit_state.failEmit(state, isArrow ? "arrow operator requires a pointer to struct or union" : "member access requires a struct or union");
		return creek.emit_state.EmittedValue.init;
	}
	immutable path = creek.types.resolvePromotedField(*state.types, recordId, fieldName);
	if (path.status == creek.types.FieldLookupStatus.ambiguous) {
		cast(void) creek.emit_state.failEmit(state, "ambiguous member field access across sibling `using` fields (CK-UsingField)");
		return creek.emit_state.EmittedValue.init;
	}
	if (path.status != creek.types.FieldLookupStatus.found) {
		cast(void) creek.emit_state.failEmit(state, "struct or union has no such member field");
		return creek.emit_state.EmittedValue.init;
	}
	if (!isArrow && !receiver.isLvalue && (receiver.isComptimeValue || state.emitPureComptime || state.inComptimeExpr || !state.inFunction))
		return emitComptimeMemberAccessPath(state, receiver, recordId, path);
	immutable accessKind = isArrow ? creek.emit_ns.MemberAccessKind.arrow : creek.emit_ns.MemberAccessKind.dot;
	return emitProjectUsingPath(state, receiver, recordId, path.steps[0 .. path.stepCount], accessKind, ProjectionTarget.leafField);
}

/// Inherited container qualifiers passed into `emitRecordFieldAddrByIndex`.
package struct FieldAccessQuals {
	bool inheritedVolatile = false; /// True when the enclosing record or pointer carries `volatile`.
	bool containerConst = false; /// True when the enclosing record or pointer carries `const`.
}

/// Computes the field pointer lvalue for `recordId.fields[fieldIndex]` with inherited container qualifiers.
package creek.emit_state.EmittedValue emitRecordFieldAddrByIndex(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, creek.types.TypeId recordId, size_t fieldIndex, FieldAccessQuals quals) @trusted {
	immutable inheritedVolatile = quals.inheritedVolatile;
	immutable containerConst = quals.containerConst;
	if (fieldIndex >= fp.dynarray.size(creek.types.typeOf(*state.types, recordId).fields)) {
		cast(void) creek.emit_state.failEmit(state, "struct or union has no such member field");
		return creek.emit_state.EmittedValue.init;
	}
	const fieldInfo = creek.types.typeOf(*state.types, recordId).fields[fieldIndex];
	immutable effVolatile = inheritedVolatile || fieldInfo.isVolatile;
	immutable effAtomic = fieldInfo.isAtomic;
	immutable fieldConst = fieldInfo.mutability == creek.types.FieldMutability.mutable_
		? false
		: (fieldInfo.mutability == creek.types.FieldMutability.constant_ ? true : containerConst);
	if (fieldInfo.bitWidth > 0) {
		immutable backingIndex = fieldInfo.backingFieldIndex;
		immutable backingType = creek.types.typeOf(*state.types, recordId).fields[backingIndex].fieldType;
		immutable backingPtrType = creek.types.makePointer(*state.types, backingType);
		immutable backingPtrDoir = creek.types.ensureDoirType(*state.types, backingPtrType, state.typesBlock, *state.strings);
		immutable backingEntity = creek.emit_state.ensureFieldEntity(state, recordId, backingIndex);
		immutable backingAddr = creek.emit_state.emitBinaryCall(state, backingPtrDoir, "std.types.field_pointer", base.doirName, backingEntity);
		auto bitVal = creek.emit_state.EmittedValue(backingAddr, fieldInfo.fieldType, true, false, backingAddr != doir.core.strings.refused, effVolatile, effAtomic, true, fieldInfo.bitOffset, fieldInfo.bitWidth, backingType);
		bitVal.isConst = fieldConst;
		bitVal.paramPointeeSlot = base.paramPointeeSlot;
		return bitVal;
	}
	immutable fieldType = fieldInfo.fieldType;
	immutable fieldPtrType = creek.types.makePointer(*state.types, fieldType);
	immutable fieldPtrDoir = creek.types.ensureDoirType(*state.types, fieldPtrType, state.typesBlock, *state.strings);
	immutable fieldEntity = creek.emit_state.ensureFieldEntity(state, recordId, fieldIndex);
	if (fieldInfo.erasedPointer) {
		immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
		immutable voidPtrPtr = creek.types.makePointer(*state.types, voidPtr);
		immutable voidPtrPtrDoir = creek.types.ensureDoirType(*state.types, voidPtrPtr, state.typesBlock, *state.strings);
		immutable rawFieldAddr = creek.emit_state.emitBinaryCall(state, voidPtrPtrDoir, "std.types.field_pointer", base.doirName, fieldEntity);
		immutable typedAddr = creek.emit_state.emitUnaryCall(state, fieldPtrDoir, "std.reinterpret_bits", rawFieldAddr);
		auto erasedVal = creek.emit_state.EmittedValue(typedAddr, fieldType, true, false, typedAddr != doir.core.strings.refused, effVolatile, effAtomic);
		erasedVal.isConst = fieldConst;
		erasedVal.paramPointeeSlot = base.paramPointeeSlot;
		return erasedVal;
	}
	immutable fieldAddr = creek.emit_state.emitBinaryCall(state, fieldPtrDoir, "std.types.field_pointer", base.doirName, fieldEntity);
	auto fieldVal = creek.emit_state.EmittedValue(fieldAddr, fieldType, true, false, fieldAddr != doir.core.strings.refused, effVolatile, effAtomic);
	fieldVal.isConst = fieldConst;
	fieldVal.paramPointeeSlot = base.paramPointeeSlot;
	return fieldVal;
}

private creek.emit_state.EmittedValue emitComptimeMemberAccessPath(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, creek.types.TypeId recordId, ref const creek.types.PromotedFieldPath path) @trusted {
	doir.core.strings.StringId currentDoir = base.doirName;
	creek.types.TypeId currentRec = recordId;
	creek.types.TypeId fieldType = creek.types.invalidType;
	foreach (stepPosition; 0 .. path.stepCount) {
		immutable stepField = path.steps[stepPosition];
		fieldType = creek.types.typeOf(*state.types, currentRec).fields[stepField].fieldType;
		immutable fieldDoir = creek.types.ensureDoirType(*state.types, fieldType, state.typesBlock, *state.strings);
		immutable fieldEntity = creek.emit_state.ensureFieldEntity(state, currentRec, stepField);
		currentDoir = creek.emit_state.emitBinaryCall(state, fieldDoir, "std.meta.field_of", currentDoir, fieldEntity);
		if (currentDoir == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		if (stepPosition + 1 < path.stepCount) {
			if (creek.types.typeOf(*state.types, fieldType).kind != creek.types.TypeKind.record) {
				cast(void) creek.emit_state.failEmit(state, "cannot dereference pointer `using` field in comptime value extraction");
				return creek.emit_state.EmittedValue.init;
			}
			currentRec = fieldType;
		}
	}
	immutable fieldKind = creek.types.typeOf(*state.types, fieldType).kind;
	immutable finalDoir = creek.types.ensureDoirType(*state.types, fieldType, state.typesBlock, *state.strings);
	if (base.isComptimeValue && state.inFunction && !state.emitPureComptime && !state.inComptimeExpr
		&& (creek.types.isIntegerKind(fieldKind) || creek.types.isFloatKind(fieldKind) || fieldKind == creek.types.TypeKind.pointer)) {
		immutable crossed = creek.emit_state.emitUnaryCall(state, finalDoir, "std.comptime_to_runtime", currentDoir);
		return creek.emit_state.EmittedValue(crossed, fieldType, false, false, crossed != doir.core.strings.refused);
	}
	auto result = creek.emit_state.EmittedValue(currentDoir, fieldType, false, false, true);
	result.isComptimeValue = base.isComptimeValue || fieldKind == creek.types.TypeKind.record;
	return result;
}

private creek.emit_state.EmittedValue emitQualifiedOrDirectOverloadCall(ref creek.emit_state.EmitState state, const(char)[] callName, size_t overloadSetIndex, ecrs.registry.EntityId callSuffix, size_t depth) @trusted {
	if (fp.string.contains(callName, "::")) {
		creek.types.TypeId outerRecord = creek.types.invalidType;
		creek.types.PromotedFieldPath usingPath;
		if (creek.emit_ns.lookupQualifiedUsingPath(state, callName, outerRecord, usingPath) && usingPath.stepCount > 0) {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
			scope(exit) fp.dynarray.free(argNodes);
			collectCallArguments(state, callSuffix, argNodes);
			if (fp.dynarray.size(argNodes) > 0) {
				immutable firstArg = emitExpression(state, argNodes[0], depth + 1);
				if (!firstArg.valid) return creek.emit_state.EmittedValue.init;
				creek.emit_state.EmittedValue projected;
				if (tryProjectQualifiedFirstArg(state, firstArg, outerRecord, usingPath, projected))
					return creek.emit_overload.emitProjectedOverloadSetCall(state, overloadSetIndex, projected, fp.dynarray.slice(argNodes)[1 .. $], depth + 1);
			}
		}
	}
	return creek.emit_overload.emitOverloadSetCall(state, overloadSetIndex, callSuffix, depth + 1);
}

private creek.emit_state.EmittedValue emitQualifiedOrDirectTemplateCall(ref creek.emit_state.EmitState state, const(char)[] callName, ref const creek.emit_state.SymbolEntry sym, ecrs.registry.EntityId callSuffix, size_t depth) @trusted {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) tmplArgs;
	scope(exit) fp.dynarray.free(tmplArgs);
	collectCallArguments(state, callSuffix, tmplArgs);
	if (fp.string.contains(callName, "::") && fp.dynarray.size(tmplArgs) > 0) {
		creek.types.TypeId outerRecord = creek.types.invalidType;
		creek.types.PromotedFieldPath usingPath;
		if (creek.emit_ns.lookupQualifiedUsingPath(state, callName, outerRecord, usingPath) && usingPath.stepCount > 0) {
			immutable firstArg = emitExpression(state, tmplArgs[0], depth + 1);
			if (!firstArg.valid) return creek.emit_state.EmittedValue.init;
			creek.emit_state.EmittedValue projected;
			if (tryProjectQualifiedFirstArg(state, firstArg, outerRecord, usingPath, projected))
				return creek.emit_comptime.emitTemplateFunctionCall(state, sym, &projected, fp.dynarray.slice(tmplArgs)[1 .. $], depth + 1);
		}
	}
	return creek.emit_comptime.emitTemplateFunctionCall(state, sym, null, fp.dynarray.slice(tmplArgs), depth + 1);
}

private creek.emit_ns.UfcsOutcome tryEmitQualifiedUsingCall(ref creek.emit_state.EmitState state, const(char)[] callName, ref creek.emit_state.SymbolEntry sym, ecrs.registry.EntityId callSuffix, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	creek.types.TypeId outerRecord = creek.types.invalidType;
	creek.types.PromotedFieldPath usingPath;
	if (!creek.emit_ns.lookupQualifiedUsingPath(state, callName, outerRecord, usingPath) || usingPath.stepCount == 0)
		return creek.emit_ns.UfcsOutcome.notApplicable;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectCallArguments(state, callSuffix, argNodes);
	if (fp.dynarray.size(argNodes) == 0) return creek.emit_ns.UfcsOutcome.notApplicable;
	immutable firstArg = emitExpression(state, argNodes[0], depth + 1);
	if (!firstArg.valid) return creek.emit_ns.UfcsOutcome.failed;
	creek.emit_state.EmittedValue projected;
	if (!tryProjectQualifiedFirstArg(state, firstArg, outerRecord, usingPath, projected))
		return creek.emit_ns.UfcsOutcome.notApplicable;
	return creek.emit_ns.emitUsingProjectedDirectCall(state, sym, projected, fp.dynarray.slice(argNodes)[1 .. $], depth + 1, resultOut);
}

private bool tryProjectQualifiedFirstArg(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue firstArg, creek.types.TypeId outerRecord, ref const creek.types.PromotedFieldPath usingPath, ref creek.emit_state.EmittedValue projectedOut) @trusted {
	const argInfo = &creek.types.typeOf(*state.types, firstArg.typeId);
	if (argInfo.kind == creek.types.TypeKind.pointer && argInfo.inner == outerRecord) {
		projectedOut = emitProjectUsingPath(state, firstArg, outerRecord, usingPath.steps[0 .. usingPath.stepCount], creek.emit_ns.MemberAccessKind.arrow, ProjectionTarget.usingReceiver);
		return projectedOut.valid;
	}
	if (firstArg.typeId == outerRecord) {
		projectedOut = emitProjectUsingPath(state, firstArg, outerRecord, usingPath.steps[0 .. usingPath.stepCount], creek.emit_ns.MemberAccessKind.dot, ProjectionTarget.usingReceiver);
		return projectedOut.valid;
	}
	return false;
}

private doir.core.strings.StringId computeIncDecNext(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, doir.core.strings.StringId doirType, doir.core.strings.StringId oldName, bool isIncrement) {
	immutable kind = creek.types.typeOf(*state.types, targetType).kind;
	if (kind == creek.types.TypeKind.pointer) {
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable delta = creek.emit_state.emitRuntimeInteger(state, u64Id, 1UL, isIncrement ? creek.emit_state.SignKind.positive : creek.emit_state.SignKind.negative);
		return creek.emit_state.emitBinaryCall(state, doirType, "std.pointers.element_pointer", oldName, delta);
	}
	if (creek.types.isFloatKind(kind)) {
		immutable one = creek.emit_state.emitRuntimeFloat(state, targetType, 1.0);
		return creek.emit_state.emitBinaryCall(state, doirType, isIncrement ? "std.float.add" : "std.float.subtract", oldName, one);
	}
	if (kind == creek.types.TypeKind.bool_) {
		if (isIncrement)
			return creek.emit_state.emitRuntimeInteger(state, targetType, 1UL, creek.emit_state.SignKind.positive);
		immutable asU1 = creek.emit_state.emitToU1(state, oldName, targetType);
		immutable flipped = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", asU1);
		return creek.emit_state.emitUnaryCall(state, doirType, "std.numbers.widen", flipped);
	}
	if (kind == creek.types.TypeKind.bitInt_) {
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable oneInt = creek.emit_state.emitRuntimeInteger(state, intId, 1UL, creek.emit_state.SignKind.positive);
		immutable lhsVal = creek.emit_state.EmittedValue(oldName, targetType, false, false, true);
		immutable rhsVal = creek.emit_state.EmittedValue(oneInt, intId, false, false, oneInt != doir.core.strings.refused);
		immutable rule = isIncrement ? state.grammar.rules.opAdd : state.grammar.rules.opSub;
		return creek.emit_bitint.emitBitIntBinary(state, rule, targetType, lhsVal, rhsVal).doirName;
	}
	immutable one = creek.emit_state.emitRuntimeInteger(state, targetType, 1UL, creek.emit_state.SignKind.positive);
	return creek.emit_state.emitBinaryCall(state, doirType, isIncrement ? "std.integer.add" : "std.integer.subtract", oldName, one);
}

private creek.emit_state.EmittedValue emitAtomicCasIncDec(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, doir.core.strings.StringId doirType, bool isIncrement, bool isPrefix) {
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, target.typeId), state.typesBlock, *state.strings);
	immutable expSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", doirType);
	immutable nextSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", doirType);
	immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
	immutable initOld = creek.emit_state.emitBinaryCall(state, doirType, "std.atomics.load", target.doirName, orderId);
	cast(void) creek.emit_state.emitBinaryCall(state, doirType, "std.pointers.store", expSlot, initOld);

	immutable loopLabel = creek.emit_state.freshName(state, "_acas_");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) doir.core.builders.pushCall(state.activeBlock, loopLabel, doir.core.strings.intern(*state.strings, "std.label"), doir.core.strings.intern(*state.strings, "std.place_label"), emptyArgs[]);
	immutable curOld = creek.emit_state.emitUnaryCall(state, doirType, "std.pointers.load", expSlot);
	immutable desired = computeIncDecNext(state, target.typeId, doirType, curOld, isIncrement);
	cast(void) creek.emit_state.emitBinaryCall(state, doirType, "std.pointers.store", nextSlot, desired);

	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable okName = creek.emit_state.freshName(state, "_acas_ok_");
	immutable doir.core.strings.StringId[5] casArgs = [target.doirName, expSlot, desired, orderId, orderId];
	if (doir.core.builders.pushCall(state.activeBlock, okName, u1Doir, doir.core.strings.intern(*state.strings, "std.atomics.compare_exchange_weak"), casArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	immutable retry = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", okName);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", retry, loopLabel);
	immutable loadedResult = creek.emit_state.emitUnaryCall(state, doirType, "std.pointers.load", isPrefix ? nextSlot : expSlot);
	return creek.emit_state.EmittedValue(loadedResult, target.typeId, false, false, loadedResult != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitIncDec(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, bool isIncrement, bool isPrefix) {
	if (!target.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "increment/decrement requires a modifiable lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	if (target.isConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot modify `const` lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	creek.emit_state.markParamPointeeMutated(state, target.paramPointeeSlot);
	if (creek.types.isScopedEnum(*state.types, target.typeId)) {
		cast(void) creek.emit_state.failEmit(state, "cannot increment or decrement `enum struct` value; cast explicitly to its underlying integer type");
		return creek.emit_state.EmittedValue.init;
	}
	immutable doirType = creek.types.ensureDoirType(*state.types, target.typeId, state.typesBlock, *state.strings);
	immutable kind = creek.types.typeOf(*state.types, target.typeId).kind;
	if (!creek.types.isIntegerKind(kind) && !creek.types.isFloatKind(kind) && kind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "increment/decrement requires a real or pointer operand");
		return creek.emit_state.EmittedValue.init;
	}
	if (target.isAtomic) {
		if (creek.types.isIntegerKind(kind) && kind != creek.types.TypeKind.bool_) {
			immutable one = creek.emit_state.emitRuntimeInteger(state, target.typeId, 1UL, creek.emit_state.SignKind.positive);
			immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
			const fetchOp = isIncrement ? "std.atomics.fetch_add" : "std.atomics.fetch_subtract";
			immutable oldAtomic = creek.emit_state.emitTernaryCall(state, doirType, fetchOp, target.doirName, one, orderId);
			if (!isPrefix) return creek.emit_state.EmittedValue(oldAtomic, target.typeId, false, false, oldAtomic != doir.core.strings.refused);
			immutable nextAtomic = creek.emit_state.emitBinaryCall(state, doirType, isIncrement ? "std.integer.add" : "std.integer.subtract", oldAtomic, one);
			return creek.emit_state.EmittedValue(nextAtomic, target.typeId, false, false, nextAtomic != doir.core.strings.refused);
		}
		return emitAtomicCasIncDec(state, target, doirType, isIncrement, isPrefix);
	}
	immutable oldVal = toRvalue(state, target);
	if (!oldVal.valid) return oldVal;
	immutable nextVal = computeIncDecNext(state, target.typeId, doirType, oldVal.doirName, isIncrement);
	if (target.isBitfield) {
		immutable packed = emitBitfieldStore(state, target, creek.emit_state.EmittedValue(nextVal, target.typeId, false, false, true));
		if (!packed.valid) return creek.emit_state.EmittedValue.init;
		auto bfRes = creek.emit_state.EmittedValue(isPrefix ? packed.doirName : oldVal.doirName, target.typeId, false, false, true);
		bfRes.bitWidth = target.bitWidth;
		return bfRes;
	}
	const storeCallee = target.isVolatile ? "std.pointers.store_volatile" : "std.pointers.store";
	immutable stored = creek.emit_state.emitBinaryCall(state, doirType, storeCallee, target.doirName, nextVal);
	if (stored == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(isPrefix ? nextVal : oldVal.doirName, target.typeId, false, false, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, unary operators, sizeof, alignof
private creek.emit_state.EmittedValue emitUnary(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	const rawText = creek.emit_types.cstTrimmedText(state, node);
	if (fp.string.startsWith(rawText, "constexpr") && children.length > 0
		&& parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId != state.grammar.rules.postfixExpression)
		return creek.emit_comptime.emitComptimeExprValue(state, children[$ - 1], creek.types.invalidType, depth + 1);
	if (fp.string.startsWith(rawText, "__extension__") && children.length > 0)
		return emitExpression(state, children[$ - 1], depth);
	if (fp.string.startsWith(rawText, "sizeof") || fp.string.startsWith(rawText, "alignof") || fp.string.startsWith(rawText, "_Alignof") || fp.string.startsWith(rawText, "__alignof"))
		return emitSizeofOrAlignof(state, children, !fp.string.startsWith(rawText, "sizeof"), depth);
	if (fp.string.startsWith(rawText, "++") || fp.string.startsWith(rawText, "--")) {
		immutable target = emitExpression(state, children[$ - 1], depth);
		if (!target.valid) return target;
		const incSym = fp.string.startsWith(rawText, "++") ? "++" : "--";
		creek.emit_state.EmittedValue opRes;
		immutable outcome = creek.emit_operator.tryEmitUnaryOperator(state, incSym, target, creek.emit_operator.IncDecPosition.prefix, depth + 1, opRes);
		if (outcome == creek.emit_operator.OperatorOutcome.matched) return opRes;
		if (outcome == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
		return emitIncDec(state, target, rawText[0] == '+', true);
	}
	if (children.length == 2 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == state.grammar.rules.unaryOperator) {
		const opText = creek.emit_types.normalizeOperatorToken(creek.emit_types.cstTrimmedText(state, children[0]));
		return applyUnaryOperator(state, opText, children[1], depth);
	}
	if (children.length == 1) return emitExpression(state, children[0], depth);
	return creek.emit_state.EmittedValue.init;
}

private creek.emit_state.EmittedValue emitUnaryComplex(ref creek.emit_state.EmitState state, const(char)[] opText, const creek.emit_state.EmittedValue operand, creek.types.TypeKind opKind) {
	if (opText == "+") return operand;
	immutable elemType = creek.types.complexElementType(*state.types, operand.typeId);
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	immutable doirType = creek.types.ensureDoirType(*state.types, operand.typeId, state.typesBlock, *state.strings);
	immutable re = creek.emit_state.emitUnaryCall(state, elemDoir, creek.emit_state.complexOpName(opKind, "real"), operand.doirName);
	immutable im = creek.emit_state.emitUnaryCall(state, elemDoir, creek.emit_state.complexOpName(opKind, "imag"), operand.doirName);
	immutable negRe = creek.emit_state.emitUnaryCall(state, elemDoir, "std.float.negate", re);
	immutable negIm = creek.emit_state.emitUnaryCall(state, elemDoir, "std.float.negate", im);
	immutable negated = creek.emit_state.emitBinaryCall(state, doirType, creek.emit_state.complexOpName(opKind, "make"), negRe, negIm);
	return creek.emit_state.EmittedValue(negated, operand.typeId, false, false, negated != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, unary `&` address-of lowering (including lazy read-only slot for Creek `constexpr` scalars)
private creek.emit_state.EmittedValue emitAddressOfOperator(ref creek.emit_state.EmitState state, ecrs.registry.EntityId operandNode, size_t depth) {
	const targetName = creek.emit_types.extractIdentifierText(state, operandNode);
	if (auto targetSym = creek.emit_state.lookupSymbol(state, targetName)) {
		if (targetSym.kind == creek.emit_state.SymbolKind.overloadSet) {
			cast(void) creek.emit_state.failEmit(state, "cannot take address of overload set; take address of an individual member function instead");
			return creek.emit_state.EmittedValue.init;
		}
		if (targetSym.kind == creek.emit_state.SymbolKind.comptimeConstant && !targetSym.hasStringConstant)
			return materializeConstexprScalarAddress(state, *targetSym);
	}
	immutable lval = emitExpression(state, operandNode, depth);
	if (lval.valid && lval.isStringLiteral) {
		immutable arrType = creek.types.makeArray(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), lval.comptimeStringLen + 1);
		immutable ptrType = creek.types.makePointer(*state.types, arrType);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
		immutable castPtr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.reinterpret_bits", lval.doirName);
		return creek.emit_state.EmittedValue(castPtr, ptrType, false, false, castPtr != doir.core.strings.refused);
	}
	if (lval.valid && !lval.isLvalue && creek.types.typeOf(*state.types, lval.typeId).kind == creek.types.TypeKind.function_)
		return creek.emit_state.emitFunctionAddress(state, lval.doirName, lval.typeId);
	if (lval.valid && lval.isBitfield) {
		cast(void) creek.emit_state.failEmit(state, "cannot take address of a bit-field");
		return creek.emit_state.EmittedValue.init;
	}
	if (lval.valid && lval.isVectorLane) {
		cast(void) creek.emit_state.failEmit(state, "cannot take address of a `creek::Vector` lane");
		return creek.emit_state.EmittedValue.init;
	}
	if (!lval.valid || !lval.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "address-of requires an addressable lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	if (lval.paramPointerSlot != fp.pointer.notFound)
		creek.emit_state.markParamPointeeMutated(state, lval.paramPointerSlot);
	auto addrVal = creek.emit_state.EmittedValue(lval.doirName, creek.types.makePointer(*state.types, lval.typeId, lvalueQualifiers(lval)), false, false, true);
	addrVal.paramPointerSlot = lval.paramPointeeSlot;
	return addrVal;
}

private creek.emit_state.EmittedValue materializeConstexprScalarAddress(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry symbol) {
	immutable ptrType = creek.types.makePointer(*state.types, symbol.typeId, creek.types.PointerQualifiers.const_);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (symbol.lazyAddressSlot == doir.core.strings.unnamed) {
		immutable slotName = emitConstexprStaticSlot(state, symbol, ptrDoir);
		if (slotName == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		symbol.lazyAddressSlot = slotName;
	}
	if (!state.inFunction || state.emitPureComptime)
		return creek.emit_state.EmittedValue(symbol.lazyAddressSlot, ptrType, false, false, true);
	immutable runtimePtr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.comptime_to_runtime", symbol.lazyAddressSlot);
	return creek.emit_state.EmittedValue(runtimePtr, ptrType, false, false, runtimePtr != doir.core.strings.refused);
}

private doir.core.strings.StringId emitConstexprStaticSlot(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry symbol, doir.core.strings.StringId ptrDoir) {
	immutable valDoir = creek.types.ensureDoirType(*state.types, symbol.typeId, state.typesBlock, *state.strings);
	immutable valName = creek.emit_state.freshName(state, "_cev_");
	immutable valKind = creek.types.typeOf(*state.types, symbol.typeId).kind;
	immutable isNeg = !symbol.isUnsignedConstant && symbol.constantValue < 0 && creek.types.isSignedKind(valKind);
	immutable magnitude = isNeg ? (0UL - cast(ulong) symbol.constantValue) : cast(ulong) symbol.constantValue;
	immutable constData = (symbol.hasFloatConstant || creek.types.isFloatKind(valKind))
		? doir.core.components.ast.floatConstant(symbol.hasFloatConstant ? symbol.floatConstantValue : cast(double) symbol.constantValue)
		: (isNeg ? doir.core.components.ast.negativeIntegerConstant(magnitude) : doir.core.components.ast.integerConstant(magnitude));
	if (doir.core.builders.pushConstant(state.rootBlock, valName, valDoir, constData) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable slotName = creek.emit_state.freshName(state, "_c_ceaddr_");
	immutable doir.core.strings.StringId[1] allocArgs = [valName];
	if (doir.core.builders.pushCall(state.rootBlock, slotName, ptrDoir, doir.core.strings.intern(*state.strings, "std.static.allocate_read_only"), allocArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return slotName;
}

private creek.emit_state.EmittedValue emitUnaryDereference(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawOperand) {
	immutable ptrVal = toRvalue(state, rawOperand);
	if (!ptrVal.valid || creek.types.typeOf(*state.types, ptrVal.typeId).kind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "dereference requires a pointer");
		return creek.emit_state.EmittedValue.init;
	}
	immutable innerType = creek.types.typeOf(*state.types, ptrVal.typeId).inner;
	if (creek.types.typeOf(*state.types, innerType).kind == creek.types.TypeKind.function_)
		return ptrVal;
	immutable quals = creek.types.typeOf(*state.types, ptrVal.typeId).pointerQuals;
	immutable isVol = (cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	immutable isAtom = (cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	auto derefVal = creek.emit_state.EmittedValue(ptrVal.doirName, innerType, true, false, true, isVol, isAtom);
	derefVal.isConst = (cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	derefVal.paramPointeeSlot = ptrVal.paramPointerSlot;
	return derefVal;
}

// bounded: `creek.emit_state.maxEmitDepth`, unary operator lowering
private creek.emit_state.EmittedValue applyUnaryOperator(ref creek.emit_state.EmitState state, const(char)[] opText, ecrs.registry.EntityId operandNode, size_t depth) {
	if (opText == "&")
		return emitAddressOfOperator(state, operandNode, depth);
	immutable rawOperand = emitExpression(state, operandNode, depth);
	if (!rawOperand.valid) return rawOperand;
	creek.emit_state.EmittedValue opRes;
	immutable opOut = creek.emit_operator.tryEmitUnaryOperator(state, opText, rawOperand, creek.emit_operator.IncDecPosition.prefix, depth + 1, opRes);
	if (opOut == creek.emit_operator.OperatorOutcome.matched) return opRes;
	if (opOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	if (opText == "*")
		return emitUnaryDereference(state, rawOperand);
	immutable operand = toRvalue(state, rawOperand);
	if (!operand.valid) return operand;
	immutable opKind = creek.types.typeOf(*state.types, operand.typeId).kind;
	if (opKind == creek.types.TypeKind.void_ || opKind == creek.types.TypeKind.record) {
		cast(void) creek.emit_state.failEmit(state, "invalid operand to unary operator");
		return creek.emit_state.EmittedValue.init;
	}
	if (creek.types.isScopedEnum(*state.types, operand.typeId)) {
		cast(void) creek.emit_state.failEmit(state, "cannot apply unary operator to `enum struct` value; cast explicitly to its underlying integer type");
		return creek.emit_state.EmittedValue.init;
	}
	if (opText == "!") {
		immutable flag = creek.emit_state.emitToU1(state, operand.doirName, operand.typeId);
		immutable inverted = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", flag);
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable asInt = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_int"), "creek.ops.bool_to_int", inverted);
		return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
	}
	if (opKind == creek.types.TypeKind.typeParam) {
		if (opText == "+") return operand;
		immutable polyDoir = creek.emit_state.emitTypeName(state, operand.typeId);
		const polyOp = opText == "~" ? "creek.ops.poly_bit_not" : "creek.ops.poly_neg";
		immutable polyOut = creek.emit_state.emitUnaryCall(state, polyDoir, polyOp, operand.doirName);
		return creek.emit_state.EmittedValue(polyOut, operand.typeId, false, false, polyOut != doir.core.strings.refused);
	}
	if (opKind == creek.types.TypeKind.pointer || opKind == creek.types.TypeKind.nullptrT || (opText == "~" && (creek.types.isFloatKind(opKind) || creek.types.isComplexKind(opKind)))) {
		cast(void) creek.emit_state.failEmit(state, "invalid operand to unary arithmetic or bitwise operator");
		return creek.emit_state.EmittedValue.init;
	}
	if (opKind == creek.types.TypeKind.bitInt_)
		return creek.emit_bitint.emitBitIntUnary(state, opText, operand);
	if (creek.types.isComplexKind(opKind))
		return emitUnaryComplex(state, opText, operand, opKind);
	if (opKind == creek.types.TypeKind.vector_)
		return emitUnaryVector(state, opText, operand);
	if (creek.types.typeOf(*state.types, operand.typeId).isNominalDistinct)
		return emitUnaryDistinct(state, opText, operand);
	immutable promotedType = bitfieldOrIntegerPromote(*state.types, operand);
	immutable promoted = creek.emit_state.emitConvert(state, operand.doirName, operand.typeId, promotedType);
	if (opText == "+") return creek.emit_state.EmittedValue(promoted, promotedType, false, false, promoted != doir.core.strings.refused);
	immutable doirType = creek.types.ensureDoirType(*state.types, promotedType, state.typesBlock, *state.strings);
	const callee = opText == "~"
		? "std.bitwise_not"
		: (creek.types.isFloatKind(creek.types.typeOf(*state.types, promotedType).kind) ? "std.float.negate" : "std.integer.negate");
	immutable outcome = creek.emit_state.emitUnaryCall(state, doirType, callee, promoted);
	return creek.emit_state.EmittedValue(outcome, promotedType, false, false, outcome != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, sizeof and alignof comptime/VLA lowering
private creek.emit_state.EmittedValue emitSizeofOrAlignof(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, bool isAlignof, size_t depth) @trusted {
	creek.types.TypeId targetType = creek.types.invalidType;
	ecrs.registry.EntityId typeNameChild = ecrs.registry.invalidEntity;
	foreach (child; children) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == state.grammar.rules.typeName) {
			typeNameChild = child;
			immutable resolved = creek.emit_types.resolveTypeNameWithVla(state, child, depth);
			if (resolved.ok) {
				if (!isAlignof && resolved.typeofVlaSizeName != doir.core.strings.unnamed) {
					immutable sizeTypeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
					return creek.emit_state.EmittedValue(resolved.typeofVlaSizeName, sizeTypeId, false, false, true);
				}
				if (!isAlignof && resolved.vlaDimCount > 0)
					return emitRuntimeVlaTypeSizeof(state, resolved.vlaDims[0 .. resolved.vlaDimCount], resolved.vlaLeafType, depth + 1);
				targetType = resolved.typeId;
			}
			break;
		}
	}
	if (targetType == creek.types.invalidType && children.length > 0) {
		immutable vlaExprSize = !isAlignof ? tryEmitVlaExprSizeof(state, children[$ - 1]) : creek.emit_state.EmittedValue.init;
		if (vlaExprSize.valid) return vlaExprSize;
		immutable reflTarget = creek.emit_reflect.tryResolveReflectionTypeExpr(state, children[$ - 1]);
		if (reflTarget != creek.types.invalidType) {
			targetType = reflTarget;
		} else {
			if (creek.emit_types.isBitfieldExpression(state, children[$ - 1], depth + 1)) {
				cast(void) creek.emit_state.failEmit(state, "cannot apply `sizeof`/`alignof` to a bit-field");
				return creek.emit_state.EmittedValue.init;
			}
			targetType = inferSizeofExprType(state, typeNameChild, children[$ - 1], depth + 1);
		}
	}
	if (targetType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "cannot determine type for sizeof/alignof");
		return creek.emit_state.EmittedValue.init;
	}
	const targetInfo = creek.types.typeOf(*state.types, targetType);
	if (targetInfo.kind == creek.types.TypeKind.void_
		|| (targetInfo.kind == creek.types.TypeKind.record && !targetInfo.recordComplete)
		|| (!isAlignof && targetInfo.kind == creek.types.TypeKind.array && targetInfo.arraySize == 0)) {
		cast(void) creek.emit_state.failEmit(state, "cannot apply sizeof/alignof to incomplete or void type");
		return creek.emit_state.EmittedValue.init;
	}
	immutable typeDoir = creek.emit_state.emitTypeName(state, targetType);
	immutable sizeTypeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable sizeDoirType = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	const callee = isAlignof ? "creek.ops.alignof_bytes" : "creek.ops.sizeof_bytes";
	immutable compSize = creek.emit_state.emitUnaryCall(state, sizeDoirType, callee, typeDoir);
	if (state.emitPureComptime)
		return creek.emit_state.EmittedValue(compSize, sizeTypeId, false, false, compSize != doir.core.strings.refused);
	immutable runSize = creek.emit_state.emitUnaryCall(state, sizeDoirType, "std.comptime_to_runtime", compSize);
	return creek.emit_state.EmittedValue(runSize, sizeTypeId, false, false, runSize != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitRuntimeVlaTypeSizeof(ref creek.emit_state.EmitState state, const(creek.emit_types.ArrayDimSpec)[] dims, creek.types.TypeId leafType, size_t depth) {
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable u64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	immutable leafDoir = creek.types.ensureDoirType(*state.types, leafType, state.typesBlock, *state.strings);
	immutable leafSizeComp = creek.emit_state.emitUnaryCall(state, u64Doir, "creek.ops.sizeof_bytes", leafDoir);
	doir.core.strings.StringId total = creek.emit_state.emitUnaryCall(state, u64Doir, "std.comptime_to_runtime", leafSizeComp);
	foreach (ref dim; dims) {
		doir.core.strings.StringId dimVal = doir.core.strings.refused;
		if (dim.runtimeExpr != ecrs.registry.invalidEntity) {
			immutable emitted = emitRvalue(state, dim.runtimeExpr, depth);
			if (!emitted.valid) return creek.emit_state.EmittedValue.init;
			dimVal = creek.emit_state.emitConvert(state, emitted.doirName, emitted.typeId, u64Id);
		} else {
			dimVal = creek.emit_state.emitRuntimeInteger(state, u64Id, cast(ulong) dim.staticCount, creek.emit_state.SignKind.positive);
		}
		total = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", total, dimVal);
	}
	return creek.emit_state.EmittedValue(total, u64Id, false, false, total != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue tryEmitVlaExprSizeof(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, exprNode);
	if (raw.length == 0) return creek.emit_state.EmittedValue.init;
	// Strip outer parens `(a)` or `(a[0])`.
	size_t start = 0;
	size_t stop = raw.length;
	while (start + 1 < stop && raw[start] == '(' && raw[stop - 1] == ')') {
		++start;
		--stop;
	}
	const trimmed = raw[start .. stop];
	size_t identEnd = 0;
	while (identEnd < trimmed.length && ((trimmed[identEnd] >= 'a' && trimmed[identEnd] <= 'z')
		|| (trimmed[identEnd] >= 'A' && trimmed[identEnd] <= 'Z')
		|| (trimmed[identEnd] >= '0' && trimmed[identEnd] <= '9') || trimmed[identEnd] == '_'))
		++identEnd;
	if (identEnd == 0) return creek.emit_state.EmittedValue.init;
	const sym = creek.emit_state.lookupSymbol(state, trimmed[0 .. identEnd]);
	if (sym is null || !sym.isVla || sym.vlaSizeName == doir.core.strings.unnamed)
		return creek.emit_state.EmittedValue.init;
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	if (identEnd == trimmed.length)
		return creek.emit_state.EmittedValue(sym.vlaSizeName, u64Id, false, false, true);
	// Count top-level `[...]` subscript steps on a multi-dimensional VLA (`sizeof(a[0])`).
	size_t subCount = 0;
	size_t pos = identEnd;
	while (pos < trimmed.length) {
		while (pos < trimmed.length && (trimmed[pos] == ' ' || trimmed[pos] == '\t')) ++pos;
		if (pos >= trimmed.length) break;
		if (trimmed[pos] != '[') return creek.emit_state.EmittedValue.init;
		int bracketDepth = 0;
		while (pos < trimmed.length) {
			if (trimmed[pos] == '[') ++bracketDepth;
			else if (trimmed[pos] == ']') { --bracketDepth; if (bracketDepth == 0) { ++pos; break; } }
			++pos;
		}
		if (bracketDepth != 0) return creek.emit_state.EmittedValue.init;
		++subCount;
	}
	if (subCount == 0 || subCount >= sym.vlaDimCount) return creek.emit_state.EmittedValue.init;
	immutable u64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	immutable elemDoir = creek.types.ensureDoirType(*state.types, sym.vlaElemType, state.typesBlock, *state.strings);
	immutable elemSizeComp = creek.emit_state.emitUnaryCall(state, u64Doir, "creek.ops.sizeof_bytes", elemDoir);
	doir.core.strings.StringId total = creek.emit_state.emitUnaryCall(state, u64Doir, "std.comptime_to_runtime", elemSizeComp);
	foreach (dimIndex; subCount .. sym.vlaDimCount)
		total = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", total, sym.vlaDimCounts[dimIndex]);
	return creek.emit_state.EmittedValue(total, u64Id, false, false, total != doir.core.strings.refused);
}

private creek.types.TypeId inferSizeofExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId typeNameChild, ecrs.registry.EntityId fallbackNode, size_t depth) @trusted {
	immutable direct = creek.emit_types.inferExpressionType(state, fallbackNode, depth);
	if (direct != creek.types.invalidType || typeNameChild == ecrs.registry.invalidEntity)
		return direct;
	const rawExpr = creek.emit_types.cstTrimmedText(state, typeNameChild);
	if (rawExpr.length == 0) return creek.types.invalidType;
	immutable savedRoot = state.cstRoot;
	auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, rawExpr, creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!reparsed.ok) return creek.types.invalidType;
	state.cstRoot = reparsed.root;
	scope(exit) state.cstRoot = savedRoot;
	return creek.emit_types.inferExpressionType(state, reparsed.root, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, SYN-Typedef disambiguation for `(a) - b`
private creek.emit_state.EmittedValue emitCastOrBinary(ref creek.emit_state.EmitState state, ecrs.registry.EntityId typeNode, ecrs.registry.EntityId operandNode, size_t depth) @trusted {
	// `SYN-Typedef` point 3: `(a) - b` parses as cast in context-free PEG; if `a` is a value (not typedef), emit binary op.
	const typeText = creek.emit_types.cstTrimmedText(state, typeNode);
	if (creek.emit_state.lookupTypedef(state, typeText) == creek.types.invalidType) {
		const sym = creek.emit_state.lookupSymbol(state, typeText);
		if (sym !is null) {
			const opChildren = parse.cst.childrenOf(*state.store, operandNode);
			if (opChildren.length == 1 && parse.cst.syntaxNodeOf(*state.store, opChildren[0]).ruleId == state.grammar.rules.unaryExpression) {
				const innerChildren = parse.cst.childrenOf(*state.store, opChildren[0]);
				if (innerChildren.length == 2 && parse.cst.syntaxNodeOf(*state.store, innerChildren[0]).ruleId == state.grammar.rules.unaryOperator) {
					const opText = creek.emit_types.normalizeOperatorToken(creek.emit_types.cstTrimmedText(state, innerChildren[0]));
					immutable leftRaw = emitNamedSymbolValue(state, creek.emit_types.extractIdentifierText(state, typeNode));
					immutable rightVal = emitRvalue(state, innerChildren[1], depth);
					if (opText == "-" || opText == "+" || opText == "*" || opText == "&") {
						creek.emit_state.EmittedValue opRes;
						immutable opOut = creek.emit_operator.tryEmitBinaryOperator(state, opText, leftRaw, rightVal, depth + 1, opRes);
						if (opOut == creek.emit_operator.OperatorOutcome.matched) return opRes;
						if (opOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
					}
					immutable leftVal = toRvalue(state, leftRaw);
					if (opText == "-") return emitBinaryValues(state, state.grammar.rules.opSub, leftVal, rightVal);
					if (opText == "+") return emitBinaryValues(state, state.grammar.rules.opAdd, leftVal, rightVal);
					if (opText == "*") return emitBinaryValues(state, state.grammar.rules.opMul, leftVal, rightVal);
					if (opText == "&") return emitBinaryValues(state, state.grammar.rules.opBitAnd, leftVal, rightVal);
				}
			}
		}
	}
	immutable targetType = creek.emit_types.resolveTypeName(state, typeNode, depth);
	if (targetType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "unresolved type in cast expression");
		return creek.emit_state.EmittedValue.init;
	}
	immutable rawOperand = emitExpression(state, operandNode, depth);
	if (!rawOperand.valid) return rawOperand;
	if (creek.types.typeOf(*state.types, targetType).kind == creek.types.TypeKind.void_) {
		if (!discardUnusedValue(state, rawOperand, DiscardMode.explicitVoidCast)) return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, targetType, false, true, true);
	}
	if (creek.types.typeOf(*state.types, rawOperand.typeId).kind == creek.types.TypeKind.record && rawOperand.typeId != targetType) {
		creek.emit_state.EmittedValue convRes;
		immutable convOut = creek.emit_operator.tryEmitConversion(state, rawOperand, targetType, creek.emit_operator.ConversionContext.explicitCast, depth + 1, convRes);
		if (convOut == creek.emit_operator.OperatorOutcome.matched) return convRes;
		if (convOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	}
	immutable operand = toRvalue(state, rawOperand);
	if (!operand.valid) return operand;
	immutable converted = creek.emit_state.emitConvertValue(state, operand, targetType, creek.emit_state.ConvertContext.explicitCast);
	auto result = creek.emit_state.EmittedValue(converted, targetType, false, false, converted != doir.core.strings.refused);
	if (creek.types.typeOf(*state.types, targetType).kind == creek.types.TypeKind.pointer)
		result.paramPointerSlot = operand.paramPointerSlot;
	if (operand.isNullPtrConst) {
		const dstInfo = creek.types.typeOf(*state.types, targetType);
		if (creek.types.isIntegerKind(dstInfo.kind)
			|| (dstInfo.kind == creek.types.TypeKind.pointer
				&& dstInfo.pointerQuals == creek.types.PointerQualifiers.none
				&& creek.types.typeOf(*state.types, dstInfo.inner).kind == creek.types.TypeKind.void_))
			result.isNullPtrConst = true;
	}
	return result;
}

private const(char)[] prattBinaryOpSymbol(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	if (rule == rules.opAdd) return "+";
	if (rule == rules.opSub) return "-";
	if (rule == rules.opMul) return "*";
	if (rule == rules.opDiv) return "/";
	if (rule == rules.opRem) return "%";
	if (rule == rules.opShl) return "<<";
	if (rule == rules.opShr) return ">>";
	if (rule == rules.opSpaceship) return "<=>";
	if (rule == rules.opLe) return "<=";
	if (rule == rules.opGe) return ">=";
	if (rule == rules.opLt) return "<";
	if (rule == rules.opGt) return ">";
	if (rule == rules.opEq) return "==";
	if (rule == rules.opNe) return "!=";
	if (rule == rules.opBitAnd) return "&";
	if (rule == rules.opBitXor) return "^";
	if (rule == rules.opBitOr) return "|";
	if (rule == rules.opLogAnd) return "&&";
	return "";
}

private creek.emit_state.EmittedValue emitEqualityBinary(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftRaw, ecrs.registry.EntityId rightNode, size_t depth) {
	immutable savedEqTarget = state.expectedTargetType;
	if (leftRaw.typeId != creek.types.invalidType) {
		const leftInfo = &creek.types.typeOf(*state.types, leftRaw.typeId);
		if (fp.dynarray.size(leftInfo.enumMembers) > 0 || leftInfo.isTaggedUnion)
			state.expectedTargetType = leftRaw.typeId;
	}
	immutable rightRaw = emitExpression(state, rightNode, depth);
	state.expectedTargetType = savedEqTarget;
	if (!rightRaw.valid) return rightRaw;
	immutable cmpKind = rule == state.grammar.rules.opEq ? creek.emit_slice.SliceCompareKind.equal : creek.emit_slice.SliceCompareKind.notEqual;
	if (creek.types.typeOf(*state.types, leftRaw.typeId).kind == creek.types.TypeKind.slice
		|| creek.types.typeOf(*state.types, rightRaw.typeId).kind == creek.types.TypeKind.slice)
		return creek.emit_slice.emitSliceEquality(state, cmpKind, leftRaw, rightRaw);
	immutable rightVal = toRvalue(state, rightRaw);
	if (!rightVal.valid) return rightVal;
	creek.emit_state.EmittedValue opRes;
	immutable opOut = creek.emit_operator.tryEmitBinaryOperator(state, prattBinaryOpSymbol(state.grammar.rules, rule), leftRaw, rightVal, depth + 1, opRes);
	if (opOut == creek.emit_operator.OperatorOutcome.matched) return opRes;
	if (opOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	if (rule == state.grammar.rules.opNe) {
		immutable eqOut = creek.emit_operator.tryEmitBinaryOperator(state, "==", leftRaw, rightVal, depth + 1, opRes);
		if (eqOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
		if (eqOut == creek.emit_operator.OperatorOutcome.matched) {
			immutable eqU1 = creek.emit_state.emitToU1(state, opRes.doirName, opRes.typeId);
			immutable neU1 = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", eqU1);
			immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
			const widenOp = state.emitPureComptime ? "std.numbers.widen" : "creek.ops.bool_to_int";
			immutable asInt = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_int"), widenOp, neU1);
			return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
		}
	}
	if (leftRaw.typeId == rightRaw.typeId && creek.types.typeOf(*state.types, leftRaw.typeId).isTaggedUnion)
		return creek.emit_slice.emitTaggedUnionEquality(state, cmpKind, leftRaw, rightRaw, depth + 1);
	if (leftRaw.typeId == rightRaw.typeId && creek.types.typeOf(*state.types, leftRaw.typeId).kind == creek.types.TypeKind.record
		&& creek.types.typeOf(*state.types, leftRaw.typeId).recordKind == creek.types.RecordKind.struct_)
		return creek.emit_slice.emitStructEquality(state, cmpKind, leftRaw, rightRaw, depth + 1);
	immutable leftVal = toRvalue(state, leftRaw);
	if (!leftVal.valid) return leftVal;
	return emitBinaryValues(state, rule, leftVal, rightVal);
}

// bounded: `creek.emit_state.maxEmitDepth`, Pratt binary operator dispatch
private creek.emit_state.EmittedValue emitBinary(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId leftNode, ecrs.registry.EntityId rightNode, size_t depth) {
	const rules = &state.grammar.rules;
	if (rule == rules.opLogAnd || rule == rules.opLogOr)
		return emitShortCircuitLogical(state, rule == rules.opLogAnd, leftNode, rightNode, depth);
	if (rule == rules.opEq || rule == rules.opNe) {
		auto leftConst = creek.emit_types.evaluateConstantExpr(state, leftNode, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(leftConst);
		auto rightConst = creek.emit_types.evaluateConstantExpr(state, rightNode, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(rightConst);
		if (leftConst.kind == creek.emit_types.ConstantKind.stringBytes && rightConst.kind == creek.emit_types.ConstantKind.stringBytes
			&& (creek.types.typeOf(*state.types, leftConst.typeId).kind == creek.types.TypeKind.comptimeString
				|| creek.types.typeOf(*state.types, rightConst.typeId).kind == creek.types.TypeKind.comptimeString)) {
			immutable eq = fp.string.slice(leftConst.textValue) == fp.string.slice(rightConst.textValue);
			immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
			immutable lit = creek.emit_state.emitRuntimeInteger(state, intId, (rule == rules.opEq ? eq : !eq) ? 1UL : 0UL, creek.emit_state.SignKind.positive);
			return creek.emit_state.EmittedValue(lit, intId, false, false, lit != doir.core.strings.refused);
		}
	}
	immutable isCmp = isComparisonRule(*rules, rule);
	immutable savedLeftTarget = state.expectedTargetType;
	if (isCmp) {
		const leftTrim = creek.emit_types.cstTrimmedText(state, leftNode);
		if (leftTrim.length > 1 && leftTrim[0] == '.') {
			immutable rhsInf = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, rightNode, depth + 1));
			if (rhsInf != creek.types.invalidType && (creek.types.typeOf(*state.types, rhsInf).isTaggedUnion || fp.dynarray.size(creek.types.typeOf(*state.types, rhsInf).enumMembers) > 0))
				state.expectedTargetType = rhsInf;
		}
	}
	immutable leftRaw = emitExpression(state, leftNode, depth);
	state.expectedTargetType = savedLeftTarget;
	if (!leftRaw.valid) return leftRaw;
	if (rule == rules.opEq || rule == rules.opNe)
		return emitEqualityBinary(state, rule, leftRaw, rightNode, depth);
	immutable savedRightTarget = state.expectedTargetType;
	if (isCmp && leftRaw.typeId != creek.types.invalidType && fp.dynarray.size(creek.types.typeOf(*state.types, leftRaw.typeId).enumMembers) > 0)
		state.expectedTargetType = leftRaw.typeId;
	immutable rightVal = emitRvalue(state, rightNode, depth);
	state.expectedTargetType = savedRightTarget;
	if (!rightVal.valid) return rightVal;
	creek.emit_state.EmittedValue opRes;
	immutable opOut = creek.emit_operator.tryEmitBinaryOperator(state, prattBinaryOpSymbol(*rules, rule), leftRaw, rightVal, depth + 1, opRes);
	if (opOut == creek.emit_operator.OperatorOutcome.matched) return opRes;
	if (opOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	if (rule == rules.opLt || rule == rules.opLe || rule == rules.opGt || rule == rules.opGe) {
		immutable spOut = tryEmitSpaceshipRelational(state, rule, leftRaw, rightVal, depth, opRes);
		if (spOut == creek.emit_operator.OperatorOutcome.matched) return opRes;
		if (spOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	}
	immutable leftVal = toRvalue(state, leftRaw);
	if (!leftVal.valid) return leftVal;
	return emitBinaryValues(state, rule, leftVal, rightVal);
}

private creek.emit_operator.OperatorOutcome tryEmitSpaceshipRelational(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftRaw, const creek.emit_state.EmittedValue rightVal, size_t depth, ref creek.emit_state.EmittedValue resultOut) {
	creek.emit_state.EmittedValue cmpVal;
	immutable spOut = creek.emit_operator.tryEmitBinaryOperator(state, "<=>", leftRaw, rightVal, depth + 1, cmpVal);
	if (spOut != creek.emit_operator.OperatorOutcome.matched) return spOut;
	immutable cmpRval = toRvalue(state, cmpVal);
	if (!cmpRval.valid) return creek.emit_operator.OperatorOutcome.failed;
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable zeroId = creek.emit_state.emitRuntimeInteger(state, intId, 0UL, creek.emit_state.SignKind.positive);
	if (zeroId == doir.core.strings.refused) return creek.emit_operator.OperatorOutcome.failed;
	resultOut = emitComparison(state, rule, cmpRval, creek.emit_state.EmittedValue(zeroId, intId, false, false, true));
	return resultOut.valid ? creek.emit_operator.OperatorOutcome.matched : creek.emit_operator.OperatorOutcome.failed;
}

private bool isComparisonRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.opEq || rule == rules.opNe || rule == rules.opLt
		|| rule == rules.opLe || rule == rules.opGt || rule == rules.opGe || rule == rules.opSpaceship;
}

private bool isIntegerOnlyBinaryRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.opRem || rule == rules.opShl || rule == rules.opShr
		|| rule == rules.opBitAnd || rule == rules.opBitOr || rule == rules.opBitXor;
}

private creek.emit_state.EmittedValue emitBinaryComplex(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, creek.types.TypeId commonType, creek.types.TypeKind commonKind, doir.core.strings.StringId doirType, doir.core.strings.StringId leftConverted, doir.core.strings.StringId rightConverted) {
	const rules = &state.grammar.rules;
	const(char)[] complexOp;
	if (rule == rules.opAdd) complexOp = "add";
	else if (rule == rules.opSub) complexOp = "sub";
	else if (rule == rules.opMul) complexOp = "mul";
	else if (rule == rules.opDiv) complexOp = "div";
	else {
		cast(void) creek.emit_state.failEmit(state, "invalid binary operator for complex operand");
		return creek.emit_state.EmittedValue.init;
	}
	immutable outcome = creek.emit_state.emitBinaryCall(state, doirType, creek.emit_state.complexOpName(commonKind, complexOp), leftConverted, rightConverted);
	return creek.emit_state.EmittedValue(outcome, commonType, false, false, outcome != doir.core.strings.refused);
}

private bool tryEmitNonScalarBinary(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal, creek.types.TypeKind leftKind, creek.types.TypeKind rightKind, ref creek.emit_state.EmittedValue resultOut) {
	const rules = &state.grammar.rules;
	if (leftKind == creek.types.TypeKind.void_ || rightKind == creek.types.TypeKind.void_
		|| leftKind == creek.types.TypeKind.record || rightKind == creek.types.TypeKind.record) {
		cast(void) creek.emit_state.failEmit(state, "invalid operands to binary operator");
		return true;
	}
	if (leftKind == creek.types.TypeKind.vector_ || rightKind == creek.types.TypeKind.vector_) {
		resultOut = emitBinaryVector(state, rule, leftVal, rightVal);
		return true;
	}
	if (creek.types.typeOf(*state.types, leftVal.typeId).isNominalDistinct
		|| creek.types.typeOf(*state.types, rightVal.typeId).isNominalDistinct) {
		resultOut = emitBinaryDistinct(state, rule, leftVal, rightVal);
		return true;
	}
	if (isComparisonRule(*rules, rule)) {
		resultOut = emitComparison(state, rule, leftVal, rightVal);
		return true;
	}
	if (leftKind == creek.types.TypeKind.nullptrT || rightKind == creek.types.TypeKind.nullptrT) {
		cast(void) creek.emit_state.failEmit(state, "invalid binary operator for `nullptr_t` operand");
		return true;
	}
	if (creek.types.isScopedEnum(*state.types, leftVal.typeId) || creek.types.isScopedEnum(*state.types, rightVal.typeId)) {
		cast(void) creek.emit_state.failEmit(state, "cannot perform arithmetic or bitwise operations on `enum struct` value; cast explicitly to its underlying integer type");
		return true;
	}
	if (leftKind == creek.types.TypeKind.pointer || rightKind == creek.types.TypeKind.pointer) {
		if (rule == rules.opAdd || rule == rules.opSub)
			resultOut = emitPointerArithmetic(state, rule == rules.opAdd, leftVal, rightVal);
		else
			cast(void) creek.emit_state.failEmit(state, "invalid binary operator for pointer operand");
		return true;
	}
	if (leftKind == creek.types.TypeKind.typeParam || rightKind == creek.types.TypeKind.typeParam) {
		resultOut = emitPolyBinary(state, rule, leftVal, rightVal);
		return true;
	}
	return false;
}

private creek.emit_state.EmittedValue emitBinaryValues(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	const rules = &state.grammar.rules;
	immutable leftKind = creek.types.typeOf(*state.types, leftVal.typeId).kind;
	immutable rightKind = creek.types.typeOf(*state.types, rightVal.typeId).kind;
	creek.emit_state.EmittedValue specialRes;
	if (tryEmitNonScalarBinary(state, rule, leftVal, rightVal, leftKind, rightKind, specialRes))
		return specialRes;

	creek.types.TypeId commonType = creek.types.invalidType;
	if (rule == rules.opShl || rule == rules.opShr) {
		if (!creek.types.isIntegerKind(leftKind) || !creek.types.isIntegerKind(rightKind)) {
			cast(void) creek.emit_state.failEmit(state, "shift operator requires integer operands");
			return creek.emit_state.EmittedValue.init;
		}
		commonType = bitfieldOrIntegerPromote(*state.types, leftVal);
	} else {
		immutable leftProm = bitfieldOrIntegerPromote(*state.types, leftVal);
		immutable rightProm = bitfieldOrIntegerPromote(*state.types, rightVal);
		commonType = creek.types.usualArithmeticType(*state.types, leftProm, rightProm);
	}
	immutable doirType = creek.types.ensureDoirType(*state.types, commonType, state.typesBlock, *state.strings);
	immutable commonKind = creek.types.typeOf(*state.types, commonType).kind;
	if (commonKind == creek.types.TypeKind.bitInt_)
		return creek.emit_bitint.emitBitIntBinary(state, rule, commonType, leftVal, rightVal);
	immutable leftConverted = creek.emit_state.emitConvert(state, leftVal.doirName, leftVal.typeId, commonType);
	immutable rightConverted = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, commonType);
	if (leftConverted == doir.core.strings.refused || rightConverted == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	if (creek.types.isComplexKind(commonKind))
		return emitBinaryComplex(state, rule, commonType, commonKind, doirType, leftConverted, rightConverted);
	immutable isFloat = creek.types.isFloatKind(commonKind);
	if (isFloat && isIntegerOnlyBinaryRule(*rules, rule)) {
		cast(void) creek.emit_state.failEmit(state, "bitwise, shift, or remainder operator requires integer operands");
		return creek.emit_state.EmittedValue.init;
	}

	const(char)[] callee;
	if (rule == rules.opAdd) callee = isFloat ? "std.float.add" : "std.integer.add";
	else if (rule == rules.opSub) callee = isFloat ? "std.float.subtract" : "std.integer.subtract";
	else if (rule == rules.opMul) callee = isFloat ? "std.float.multiply" : "std.integer.multiply";
	else if (rule == rules.opDiv) callee = isFloat ? "std.float.divide" : "std.integer.divide";
	else if (rule == rules.opRem) callee = "std.integer.remainder";
	else if (rule == rules.opShl) callee = "std.shift_left";
	else if (rule == rules.opShr) callee = "std.shift_right";
	else if (rule == rules.opBitAnd) callee = "std.bitwise_and";
	else if (rule == rules.opBitOr) callee = "std.bitwise_or";
	else if (rule == rules.opBitXor) callee = "std.bitwise_xor";
	else return creek.emit_state.EmittedValue.init;

	immutable outcome = creek.emit_state.emitBinaryCall(state, doirType, callee, leftConverted, rightConverted);
	return creek.emit_state.EmittedValue(outcome, commonType, false, false, outcome != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitPolyBinary(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	const rules = &state.grammar.rules;
	immutable polyType = creek.types.typeOf(*state.types, leftVal.typeId).kind == creek.types.TypeKind.typeParam
		? leftVal.typeId
		: rightVal.typeId;
	immutable leftConv = creek.emit_state.emitConvert(state, leftVal.doirName, leftVal.typeId, polyType);
	immutable rightConv = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, polyType);
	immutable polyDoir = creek.emit_state.emitTypeName(state, polyType);
	const(char)[] callee;
	if (rule == rules.opAdd) callee = "creek.ops.poly_add";
	else if (rule == rules.opSub) callee = "creek.ops.poly_sub";
	else if (rule == rules.opMul) callee = "creek.ops.poly_mul";
	else if (rule == rules.opDiv) callee = "creek.ops.poly_div";
	else if (rule == rules.opRem) callee = "creek.ops.poly_rem";
	else if (rule == rules.opShl) callee = "creek.ops.poly_shl";
	else if (rule == rules.opShr) callee = "creek.ops.poly_shr";
	else if (rule == rules.opBitAnd) callee = "creek.ops.poly_bit_and";
	else if (rule == rules.opBitOr) callee = "creek.ops.poly_bit_or";
	else if (rule == rules.opBitXor) callee = "creek.ops.poly_bit_xor";
	else return creek.emit_state.EmittedValue.init;
	immutable outcome = creek.emit_state.emitBinaryCall(state, polyDoir, callee, leftConv, rightConv);
	return creek.emit_state.EmittedValue(outcome, polyType, false, false, outcome != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitPointerArithmetic(ref creek.emit_state.EmitState state, bool isAdd, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	immutable leftIsPtr = creek.types.typeOf(*state.types, leftVal.typeId).kind == creek.types.TypeKind.pointer;
	immutable rightIsPtr = creek.types.typeOf(*state.types, rightVal.typeId).kind == creek.types.TypeKind.pointer;
	if (isAdd && leftIsPtr && rightIsPtr) {
		cast(void) creek.emit_state.failEmit(state, "cannot add two pointers");
		return creek.emit_state.EmittedValue.init;
	}
	if (!isAdd && !leftIsPtr && rightIsPtr) {
		cast(void) creek.emit_state.failEmit(state, "cannot subtract a pointer from a scalar");
		return creek.emit_state.EmittedValue.init;
	}
	if (!isAdd && leftIsPtr && rightIsPtr) {
		immutable leftInner = creek.types.typeOf(*state.types, leftVal.typeId).inner;
		immutable rightInner = creek.types.typeOf(*state.types, rightVal.typeId).inner;
		const leftInnerInfo = creek.types.typeOf(*state.types, leftInner);
		const rightInnerInfo = creek.types.typeOf(*state.types, rightInner);
		if (leftInnerInfo.kind == creek.types.TypeKind.void_ || rightInnerInfo.kind == creek.types.TypeKind.void_
			|| leftInnerInfo.kind == creek.types.TypeKind.function_ || rightInnerInfo.kind == creek.types.TypeKind.function_
			|| (leftInnerInfo.kind == creek.types.TypeKind.record && !leftInnerInfo.recordComplete)
			|| !creek.emit_state.pointerTargetTypesCompatible(*state.types, leftInner, rightInner)) {
			cast(void) creek.emit_state.failEmit(state, "cannot subtract pointers to incompatible or incomplete types");
			return creek.emit_state.EmittedValue.init;
		}
		immutable diffType = creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
		immutable diffDoir = doir.core.strings.intern(*state.strings, "creek.types.c_ptrdiff");
		immutable rightConverted = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, leftVal.typeId, creek.emit_state.ConvertContext.explicitCast);
		auto diff = creek.emit_state.emitBinaryCall(state, diffDoir, "std.pointers.difference", leftVal.doirName, rightConverted);
		if (creek.types.containsTypeParam(*state.types, leftInner)) {
			immutable elemDoir = creek.emit_state.emitTypeName(state, leftInner);
			immutable sizeDoir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
			immutable compSize = creek.emit_state.emitUnaryCall(state, sizeDoir, "creek.ops.sizeof_bytes", elemDoir);
			immutable runSize = creek.emit_state.emitUnaryCall(state, sizeDoir, "std.comptime_to_runtime", compSize);
			immutable runSigned = creek.emit_state.emitUnaryCall(state, diffDoir, "std.reinterpret_bits", runSize);
			diff = creek.emit_state.emitBinaryCall(state, diffDoir, "std.integer.divide", diff, runSigned);
		} else {
			immutable elemBytes = creek.types.typeSizeBytes(*state.types, leftInner);
			if (elemBytes > 1) {
				immutable stride = creek.emit_state.emitRuntimeInteger(state, diffType, elemBytes, creek.emit_state.SignKind.positive);
				diff = creek.emit_state.emitBinaryCall(state, diffDoir, "std.integer.divide", diff, stride);
			}
		}
		return creek.emit_state.EmittedValue(diff, diffType, false, false, diff != doir.core.strings.refused);
	}
	immutable ptrVal = leftIsPtr ? leftVal : rightVal;
	immutable intVal = leftIsPtr ? rightVal : leftVal;
	if (!creek.types.isIntegerKind(creek.types.typeOf(*state.types, intVal.typeId).kind)) {
		cast(void) creek.emit_state.failEmit(state, "pointer offset must be an integer");
		return creek.emit_state.EmittedValue.init;
	}
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	auto offset = creek.emit_state.emitConvert(state, intVal.doirName, intVal.typeId, u64Id);
	if (!isAdd) offset = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_ulong"), "std.integer.negate", offset);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrVal.typeId, state.typesBlock, *state.strings);
	immutable shifted = creek.emit_state.emitBinaryCall(state, ptrDoir, "std.pointers.element_pointer", ptrVal.doirName, offset);
	auto shiftedVal = creek.emit_state.EmittedValue(shifted, ptrVal.typeId, false, false, shifted != doir.core.strings.refused);
	shiftedVal.paramPointerSlot = ptrVal.paramPointerSlot;
	return shiftedVal;
}

private bool resolveNullptrComparisonCommon(ref creek.emit_state.EmitState state, bool isEquality, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal, bool leftIsNull, bool rightIsNull, bool leftIsPtr, bool rightIsPtr, ref creek.types.TypeId commonOut) {
	if (!isEquality)
		return creek.emit_state.failEmit(state, "relational comparison is not valid on `nullptr_t`");
	if (leftIsNull && rightIsNull) { commonOut = leftVal.typeId; return true; }
	if (leftIsPtr) { commonOut = leftVal.typeId; return true; }
	if (rightIsPtr) { commonOut = rightVal.typeId; return true; }
	if ((leftIsNull && rightVal.isNullPtrConst) || (rightIsNull && leftVal.isNullPtrConst)) {
		commonOut = leftIsNull ? leftVal.typeId : rightVal.typeId;
		return true;
	}
	return creek.emit_state.failEmit(state, "cannot compare `nullptr_t` with non-pointer value");
}

private bool resolveComparisonCommonType(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal, bool leftScoped, ref creek.types.TypeId commonOut) {
	const rules = &state.grammar.rules;
	immutable isEquality = rule == rules.opEq || rule == rules.opNe;
	if (leftScoped) {
		commonOut = leftVal.typeId;
		return true;
	}
	const leftInfo = creek.types.typeOf(*state.types, leftVal.typeId);
	const rightInfo = creek.types.typeOf(*state.types, rightVal.typeId);
	immutable leftIsPtr = leftInfo.kind == creek.types.TypeKind.pointer;
	immutable rightIsPtr = rightInfo.kind == creek.types.TypeKind.pointer;
	immutable leftIsNull = leftInfo.kind == creek.types.TypeKind.nullptrT;
	immutable rightIsNull = rightInfo.kind == creek.types.TypeKind.nullptrT;
	if (leftIsNull || rightIsNull)
		return resolveNullptrComparisonCommon(state, isEquality, leftVal, rightVal, leftIsNull, rightIsNull, leftIsPtr, rightIsPtr, commonOut);
	if (leftIsPtr && rightIsPtr) {
		immutable leftVoid = creek.types.typeOf(*state.types, leftInfo.inner).kind == creek.types.TypeKind.void_;
		immutable rightVoid = creek.types.typeOf(*state.types, rightInfo.inner).kind == creek.types.TypeKind.void_;
		immutable leftFn = creek.types.typeOf(*state.types, leftInfo.inner).kind == creek.types.TypeKind.function_;
		immutable rightFn = creek.types.typeOf(*state.types, rightInfo.inner).kind == creek.types.TypeKind.function_;
		immutable compat = isEquality
			? (leftVal.isNullPtrConst || rightVal.isNullPtrConst || creek.emit_state.pointerTargetTypesCompatible(*state.types, leftInfo.inner, rightInfo.inner))
			: (!leftFn && !rightFn && (leftVoid == rightVoid) && creek.emit_state.pointerTargetTypesCompatible(*state.types, leftInfo.inner, rightInfo.inner));
		if (!compat) return creek.emit_state.failEmit(state, "cannot compare incompatible pointer types");
		immutable mergedQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) leftInfo.pointerQuals | cast(ubyte) rightInfo.pointerQuals);
		if (leftVal.isNullPtrConst && !rightVal.isNullPtrConst) { commonOut = rightVal.typeId; return true; }
		if (rightVal.isNullPtrConst && !leftVal.isNullPtrConst) { commonOut = leftVal.typeId; return true; }
		if (leftVoid) { commonOut = creek.types.makePointer(*state.types, leftInfo.inner, mergedQuals); return true; }
		if (rightVoid) { commonOut = creek.types.makePointer(*state.types, rightInfo.inner, mergedQuals); return true; }
		commonOut = creek.types.makePointer(*state.types, leftInfo.inner, mergedQuals);
		return true;
	}
	if (leftIsPtr || rightIsPtr) {
		immutable otherNull = leftIsPtr ? rightVal.isNullPtrConst : leftVal.isNullPtrConst;
		if (!isEquality || !otherNull)
			return creek.emit_state.failEmit(state, "cannot compare pointer with non-null integer");
		commonOut = leftIsPtr ? leftVal.typeId : rightVal.typeId;
		return true;
	}
	immutable leftProm = bitfieldOrIntegerPromote(*state.types, leftVal);
	immutable rightProm = bitfieldOrIntegerPromote(*state.types, rightVal);
	commonOut = creek.types.usualArithmeticType(*state.types, leftProm, rightProm);
	if (creek.types.isComplexKind(creek.types.typeOf(*state.types, commonOut).kind) && !isEquality)
		return creek.emit_state.failEmit(state, "relational comparison is not valid on `_Complex` values");
	return true;
}

/// Compares two scalar, pointer, float, or complex rvalues according to `rule` (`==`, `!=`, `<`, `<=`, `>`, `>=`, `<=>`), returning `c_int`.
package creek.emit_state.EmittedValue emitComparison(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	const rules = &state.grammar.rules;
	immutable leftKind = creek.types.typeOf(*state.types, leftVal.typeId).kind;
	immutable rightKind = creek.types.typeOf(*state.types, rightVal.typeId).kind;
	if (leftKind == creek.types.TypeKind.typeParam || rightKind == creek.types.TypeKind.typeParam) {
		immutable polyType = leftKind == creek.types.TypeKind.typeParam ? leftVal.typeId : rightVal.typeId;
		immutable leftConv = creek.emit_state.emitConvertValue(state, leftVal, polyType);
		immutable rightConv = creek.emit_state.emitConvertValue(state, rightVal, polyType);
		const(char)[] polyCmp;
		if (rule == rules.opEq) polyCmp = "creek.ops.poly_eq";
		else if (rule == rules.opNe) polyCmp = "creek.ops.poly_ne";
		else if (rule == rules.opLt) polyCmp = "creek.ops.poly_lt";
		else if (rule == rules.opLe) polyCmp = "creek.ops.poly_le";
		else if (rule == rules.opGt) polyCmp = "creek.ops.poly_gt";
		else polyCmp = "creek.ops.poly_ge";
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable cmpOut = creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_int"), polyCmp, leftConv, rightConv);
		return creek.emit_state.EmittedValue(cmpOut, intId, false, false, cmpOut != doir.core.strings.refused);
	}
	immutable leftScoped = creek.types.isScopedEnum(*state.types, leftVal.typeId);
	immutable rightScoped = creek.types.isScopedEnum(*state.types, rightVal.typeId);
	if ((leftScoped || rightScoped) && leftVal.typeId != rightVal.typeId) {
		cast(void) creek.emit_state.failEmit(state, "cannot compare `enum struct` with a different type; cast explicitly to compare underlying values");
		return creek.emit_state.EmittedValue.init;
	}
	creek.types.TypeId commonType = creek.types.invalidType;
	if (!resolveComparisonCommonType(state, rule, leftVal, rightVal, leftScoped, commonType))
		return creek.emit_state.EmittedValue.init;
	immutable leftConverted = creek.emit_state.emitConvertValue(state, leftVal, commonType);
	immutable rightConverted = creek.emit_state.emitConvertValue(state, rightVal, commonType);
	if (leftConverted == doir.core.strings.refused || rightConverted == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	immutable commonKind = creek.types.typeOf(*state.types, commonType).kind;
	if (commonKind == creek.types.TypeKind.nullptrT) {
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable resVal = creek.emit_state.emitRuntimeInteger(state, intId, rule == rules.opEq ? 1UL : 0UL, creek.emit_state.SignKind.positive);
		return creek.emit_state.EmittedValue(resVal, intId, false, false, resVal != doir.core.strings.refused);
	}
	if (commonKind == creek.types.TypeKind.bitInt_)
		return creek.emit_bitint.emitBitIntCompare(state, rule, commonType, leftConverted, rightConverted);
	if (creek.types.isComplexKind(commonKind))
		return emitComplexComparison(state, rule == rules.opEq, commonType, leftConverted, rightConverted);
	immutable isFloat = creek.types.isFloatKind(commonKind);

	if (rule == rules.opSpaceship)
		return emitSpaceshipComparison(state, isFloat, leftConverted, rightConverted);
	const(char)[] callee;
	if (rule == rules.opEq) callee = isFloat ? "std.float.is_equal" : "std.integer.is_equal";
	else if (rule == rules.opNe) callee = isFloat ? "std.float.is_not_equal" : "std.integer.is_not_equal";
	else if (rule == rules.opLt) callee = isFloat ? "std.float.is_less" : "std.integer.is_less";
	else if (rule == rules.opLe) callee = isFloat ? "std.float.is_less_equal" : "std.integer.is_less_equal";
	else if (rule == rules.opGt) callee = isFloat ? "std.float.is_greater" : "std.integer.is_greater";
	else callee = isFloat ? "std.float.is_greater_equal" : "std.integer.is_greater_equal";

	immutable flag = creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), callee, leftConverted, rightConverted);
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	const widenOp = state.emitPureComptime ? "std.numbers.widen" : "creek.ops.bool_to_int";
	immutable asInt = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_int"), widenOp, flag);
	return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitSpaceshipComparison(ref creek.emit_state.EmitState state, bool isFloat, doir.core.strings.StringId leftConverted, doir.core.strings.StringId rightConverted) {
	if (state.grammar.dialect != creek.driver.Dialect.creek) {
		cast(void) creek.emit_state.failEmit(state, "`<=>` three-way comparison requires Creek mode");
		return creek.emit_state.EmittedValue.init;
	}
	immutable ltOp = isFloat ? "std.float.is_less" : "std.integer.is_less";
	immutable gtOp = isFloat ? "std.float.is_greater" : "std.integer.is_greater";
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	const widenOp = state.emitPureComptime ? "std.numbers.widen" : "creek.ops.bool_to_int";
	immutable ltFlag = creek.emit_state.emitBinaryCall(state, u1Doir, ltOp, leftConverted, rightConverted);
	immutable gtFlag = creek.emit_state.emitBinaryCall(state, u1Doir, gtOp, leftConverted, rightConverted);
	immutable ltInt = creek.emit_state.emitUnaryCall(state, intDoir, widenOp, ltFlag);
	immutable gtInt = creek.emit_state.emitUnaryCall(state, intDoir, widenOp, gtFlag);
	immutable diff = creek.emit_state.emitBinaryCall(state, intDoir, "std.integer.subtract", gtInt, ltInt);
	return creek.emit_state.EmittedValue(diff, intId, false, false, diff != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, short-circuit `&&` and `||`
private creek.emit_state.EmittedValue emitShortCircuitLogical(ref creek.emit_state.EmitState state, bool isAnd, ecrs.registry.EntityId leftNode, ecrs.registry.EntityId rightNode, size_t depth) {
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable intPtrId = creek.types.makePointer(*state.types, intId);
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable intPtrDoir = creek.types.ensureDoirType(*state.types, intPtrId, state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, intPtrDoir, "std.stack.allocate", intDoir);
	immutable endLabel = creek.emit_state.freshName(state, "_sc_end_");

	immutable leftVal = emitRvalue(state, leftNode, depth);
	if (!leftVal.valid) return creek.emit_state.EmittedValue.init;
	if (leftVal.isVoid) {
		cast(void) creek.emit_state.failEmit(state, "cannot convert `void` expression to boolean in logical operator");
		return creek.emit_state.EmittedValue.init;
	}
	immutable leftFlag = creek.emit_state.emitToU1(state, leftVal.doirName, leftVal.typeId);
	immutable shortVal = creek.emit_state.emitRuntimeInteger(state, intId, isAnd ? 0UL : 1UL, creek.emit_state.SignKind.positive);
	cast(void) creek.emit_state.emitBinaryCall(state, intDoir, "std.pointers.store", slot, shortVal);

	immutable jumpCond = isAnd
		? creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", leftFlag)
		: leftFlag;
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", jumpCond, endLabel);

	immutable rightVal = emitRvalue(state, rightNode, depth);
	if (!rightVal.valid) return creek.emit_state.EmittedValue.init;
	if (rightVal.isVoid) {
		cast(void) creek.emit_state.failEmit(state, "cannot convert `void` expression to boolean in logical operator");
		return creek.emit_state.EmittedValue.init;
	}
	immutable rightFlag = creek.emit_state.emitToU1(state, rightVal.doirName, rightVal.typeId);
	immutable rightInt = creek.emit_state.emitUnaryCall(state, intDoir, "creek.ops.bool_to_int", rightFlag);
	cast(void) creek.emit_state.emitBinaryCall(state, intDoir, "std.pointers.store", slot, rightInt);

	immutable labelType = doir.core.strings.intern(*state.strings, "std.label");
	immutable placeLabel = doir.core.strings.intern(*state.strings, "std.place_label");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) doir.core.builders.pushCall(state.activeBlock, endLabel, labelType, placeLabel, emptyArgs[]);
	immutable loaded = creek.emit_state.emitUnaryCall(state, intDoir, "std.pointers.load", slot);
	return creek.emit_state.EmittedValue(loaded, intId, false, false, loaded != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, ternary `cond ? then : else`
private creek.emit_state.EmittedValue emitTernary(ref creek.emit_state.EmitState state, ecrs.registry.EntityId condNode, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, size_t depth) {
	immutable savedAllowOr = state.allowDivergingOr;
	state.allowDivergingOr = false;
	scope(exit) state.allowDivergingOr = savedAllowOr;
	immutable savedExpected = state.expectedTargetType;
	state.expectedTargetType = creek.types.invalidType;
	immutable condVal = emitRvalue(state, condNode, depth);
	state.expectedTargetType = savedExpected;
	if (!condVal.valid) return creek.emit_state.EmittedValue.init;
	immutable condFlag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	immutable inferredTernary = creek.emit_types.inferTernaryType(state, thenNode, elseNode, depth + 1);
	immutable aggType = inferredTernary != creek.types.invalidType ? inferredTernary : savedExpected;
	if (state.emitPureComptime)
		return emitComptimeTernary(state, condFlag, thenNode, elseNode, aggType, depth);
	immutable notCond = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.logical_not", condFlag);
	immutable elseLabel = creek.emit_state.freshName(state, "_tern_else_");
	immutable endLabel = creek.emit_state.freshName(state, "_tern_end_");

	if (aggType != creek.types.invalidType) {
		if (creek.types.typeOf(*state.types, aggType).kind == creek.types.TypeKind.void_)
			return emitVoidTernary(state, notCond, thenNode, elseNode, elseLabel, endLabel, depth);
		return emitAggregateTernary(state, notCond, thenNode, elseNode, aggType, elseLabel, endLabel, depth);
	}

	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable resPtrId = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.long_));
	immutable i64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_long");
	immutable resPtrDoir = creek.types.ensureDoirType(*state.types, resPtrId, state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, resPtrDoir, "std.stack.allocate", i64Doir);

	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notCond, elseLabel);
	immutable thenVal = emitRvalue(state, thenNode, depth);
	if (!thenVal.valid) return creek.emit_state.EmittedValue.init;
	immutable resultType = thenVal.isVoid ? intId : thenVal.typeId;
	if (!thenVal.isVoid) {
		immutable packedThen = creek.emit_state.emitConvertValue(state, thenVal, creek.types.builtinType(*state.types, creek.types.TypeKind.long_), creek.emit_state.ConvertContext.explicitCast);
		cast(void) creek.emit_state.emitBinaryCall(state, i64Doir, "std.pointers.store", slot, packedThen);
	}
	cast(void) creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to", endLabel);

	immutable labelType = doir.core.strings.intern(*state.strings, "std.label");
	immutable placeLabel = doir.core.strings.intern(*state.strings, "std.place_label");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) doir.core.builders.pushCall(state.activeBlock, elseLabel, labelType, placeLabel, emptyArgs[]);
	immutable elseVal = emitRvalue(state, elseNode, depth);
	if (!elseVal.valid) return creek.emit_state.EmittedValue.init;
	if (!elseVal.isVoid) {
		immutable alignedElse = creek.emit_state.emitConvertValue(state, elseVal, resultType);
		immutable packedElse = creek.emit_state.emitConvert(state, alignedElse, resultType, creek.types.builtinType(*state.types, creek.types.TypeKind.long_), creek.emit_state.ConvertContext.explicitCast);
		cast(void) creek.emit_state.emitBinaryCall(state, i64Doir, "std.pointers.store", slot, packedElse);
	}
	cast(void) doir.core.builders.pushCall(state.activeBlock, endLabel, labelType, placeLabel, emptyArgs[]);
	if (thenVal.isVoid) return creek.emit_state.EmittedValue(doir.core.strings.unnamed, thenVal.typeId, false, true, true);
	immutable rawLoaded = creek.emit_state.emitUnaryCall(state, i64Doir, "std.pointers.load", slot);
	immutable finalVal = creek.emit_state.emitConvert(state, rawLoaded, creek.types.builtinType(*state.types, creek.types.TypeKind.long_), resultType, creek.emit_state.ConvertContext.explicitCast);
	return creek.emit_state.EmittedValue(finalVal, resultType, false, false, finalVal != doir.core.strings.refused);
}

private struct ComptimeTernaryBranch {
	bool ok = false;
	bool isComptime = false;
}

private ComptimeTernaryBranch emitComptimeTernaryBranch(ref creek.emit_state.EmitState state, doir.core.strings.StringId blkName, ecrs.registry.EntityId branchNode, ref creek.types.TypeId resultType, bool isVoid, size_t depth) @trusted {
	immutable blkId = doir.core.builders.pushBlock(state.activeBlock, blkName, doir.core.strings.intern(*state.strings, "block")).block;
	if (blkId == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating comptime ternary branch block");
		return ComptimeTernaryBranch.init;
	}
	immutable savedBlock = state.activeBlock.block;
	immutable savedTerm = state.blockTerminated;
	immutable savedTarget = state.expectedTargetType;
	state.activeBlock.block = blkId;
	state.blockTerminated = false;
	state.expectedTargetType = resultType;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.blockTerminated = savedTerm;
		state.expectedTargetType = savedTarget;
	}
	immutable branchVal = isVoid ? emitExpression(state, branchNode, depth) : emitRvalue(state, branchNode, depth);
	if (!branchVal.valid) return ComptimeTernaryBranch.init;
	if (isVoid || branchVal.isVoid) return ComptimeTernaryBranch(true, branchVal.isComptimeValue);
	if (resultType == creek.types.invalidType) resultType = branchVal.typeId;
	immutable conv = creek.emit_lambda.convertArgPreservingFnRef(state, branchVal, resultType, branchNode);
	if (conv == doir.core.strings.refused) return ComptimeTernaryBranch.init;
	immutable doir.core.strings.StringId[1] resArgs = [conv];
	immutable pushed = doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.block_result"), resArgs[]) != ecrs.registry.invalidEntity;
	return ComptimeTernaryBranch(pushed, branchVal.isComptimeValue);
}

private creek.emit_state.EmittedValue emitComptimeTernary(ref creek.emit_state.EmitState state, doir.core.strings.StringId condFlag, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, creek.types.TypeId resultType, size_t depth) @trusted {
	immutable isVoid = resultType != creek.types.invalidType
		&& creek.types.typeOf(*state.types, resultType).kind == creek.types.TypeKind.void_;
	immutable thenName = creek.emit_state.freshName(state, "_ct_then_");
	immutable elseName = creek.emit_state.freshName(state, "_ct_else_");
	immutable thenBranch = emitComptimeTernaryBranch(state, thenName, thenNode, resultType, isVoid, depth);
	if (!thenBranch.ok) return creek.emit_state.EmittedValue.init;
	immutable elseBranch = emitComptimeTernaryBranch(state, elseName, elseNode, resultType, isVoid, depth);
	if (!elseBranch.ok) return creek.emit_state.EmittedValue.init;
	immutable doir.core.strings.StringId[3] ifArgs = [condFlag, thenName, elseName];
	if (isVoid || resultType == creek.types.invalidType) {
		immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
	}
	immutable resDoir = creek.emit_state.emitTypeName(state, resultType);
	immutable resName = creek.emit_state.freshName(state, "_ct_tern_");
	if (doir.core.builders.pushCall(state.activeBlock, resName, resDoir, doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	auto result = creek.emit_state.EmittedValue(resName, resultType, false, false, true);
	immutable resKind = creek.types.typeOf(*state.types, resultType).kind;
	result.isComptimeValue = thenBranch.isComptime || elseBranch.isComptime
		|| resKind == creek.types.TypeKind.record || resKind == creek.types.TypeKind.type_ || resKind == creek.types.TypeKind.doirType;
	return result;
}

private creek.emit_state.EmittedValue emitVoidTernary(ref creek.emit_state.EmitState state, doir.core.strings.StringId notCond, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, doir.core.strings.StringId elseLabel, doir.core.strings.StringId endLabel, size_t depth) {
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable labelType = doir.core.strings.intern(*state.strings, "std.label");
	immutable placeLabel = doir.core.strings.intern(*state.strings, "std.place_label");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notCond, elseLabel);
	immutable thenVal = emitExpression(state, thenNode, depth);
	if (!thenVal.valid || !discardUnusedValue(state, thenVal)) return creek.emit_state.EmittedValue.init;
	if (!state.blockTerminated)
		cast(void) creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to", endLabel);
	state.blockTerminated = false;
	cast(void) doir.core.builders.pushCall(state.activeBlock, elseLabel, labelType, placeLabel, emptyArgs[]);
	immutable elseVal = emitExpression(state, elseNode, depth);
	if (!elseVal.valid || !discardUnusedValue(state, elseVal)) return creek.emit_state.EmittedValue.init;
	state.blockTerminated = false;
	cast(void) doir.core.builders.pushCall(state.activeBlock, endLabel, labelType, placeLabel, emptyArgs[]);
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
}

private creek.emit_state.EmittedValue emitAggregateTernary(ref creek.emit_state.EmitState state, doir.core.strings.StringId notCond, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, creek.types.TypeId resultType, doir.core.strings.StringId elseLabel, doir.core.strings.StringId endLabel, size_t depth) {
	immutable resDoir = creek.emit_state.emitTypeName(state, resultType);
	immutable resPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, resultType));
	immutable slot = creek.emit_state.emitUnaryCall(state, resPtrDoir, "std.stack.allocate", resDoir);
	immutable savedTarget = state.expectedTargetType;
	state.expectedTargetType = resultType;
	scope(exit) state.expectedTargetType = savedTarget;

	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notCond, elseLabel);
	immutable thenVal = emitRvalue(state, thenNode, depth);
	if (!thenVal.valid) return creek.emit_state.EmittedValue.init;
	if (!state.blockTerminated && !thenVal.isVoid) {
		immutable convThen = creek.emit_lambda.convertArgPreservingFnRef(state, thenVal, resultType, thenNode);
		if (convThen == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		cast(void) creek.emit_state.emitBinaryCall(state, resDoir, "std.pointers.store", slot, convThen);
		cast(void) creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to", endLabel);
	}

	immutable labelType = doir.core.strings.intern(*state.strings, "std.label");
	immutable placeLabel = doir.core.strings.intern(*state.strings, "std.place_label");
	immutable doir.core.strings.StringId[0] emptyArgs;
	state.blockTerminated = false;
	cast(void) doir.core.builders.pushCall(state.activeBlock, elseLabel, labelType, placeLabel, emptyArgs[]);
	immutable elseVal = emitRvalue(state, elseNode, depth);
	if (!elseVal.valid) return creek.emit_state.EmittedValue.init;
	if (!state.blockTerminated && !elseVal.isVoid) {
		immutable convElse = creek.emit_lambda.convertArgPreservingFnRef(state, elseVal, resultType, elseNode);
		if (convElse == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		cast(void) creek.emit_state.emitBinaryCall(state, resDoir, "std.pointers.store", slot, convElse);
	}
	state.blockTerminated = false;
	cast(void) doir.core.builders.pushCall(state.activeBlock, endLabel, labelType, placeLabel, emptyArgs[]);

	immutable loaded = creek.emit_state.emitUnaryCall(state, resDoir, "std.pointers.load", slot);
	return creek.emit_state.EmittedValue(loaded, resultType, false, false, loaded != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitTargetBracedAssignment(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lhsNode, const creek.emit_state.EmittedValue leftTarget, const(char)[] opText, ecrs.registry.EntityId targetBraced, size_t depth) @trusted {
	if (opText != "=") {
		cast(void) creek.emit_state.failEmit(state, "target-typed braced initializer is only valid with `=` assignment");
		return creek.emit_state.EmittedValue.init;
	}
	if (!leftTarget.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "assignment left-hand side is not an lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	if (leftTarget.isConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot assign to `const` lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	creek.emit_state.markParamPointeeMutated(state, leftTarget.paramPointeeSlot);
	creek.emit_cxx.warnBitwiseRaiiCopyOrAssign(state, leftTarget.typeId, creek.emit_cxx.RaiiCopyKind.assignment);
	immutable built = creek.emit_init.emitTargetBracedValue(state, leftTarget.typeId, targetBraced, depth + 1);
	if (!built.valid) return creek.emit_state.EmittedValue.init;
	immutable rhsVal = toRvalue(state, built);
	if (!rhsVal.valid) return creek.emit_state.EmittedValue.init;
	if (creek.types.typeOf(*state.types, leftTarget.typeId).kind == creek.types.TypeKind.slice) {
		const lhsIdent = creek.emit_types.extractIdentifierText(state, lhsNode);
		if (lhsIdent.length > 0) {
			if (auto lhsSym = creek.emit_state.lookupSymbol(state, lhsIdent)) {
				if (lhsSym.kind == creek.emit_state.SymbolKind.localSlot)
					lhsSym.sliceBacksLocal = true;
			}
		}
	}
	immutable destDoirType = creek.emit_state.emitTypeName(state, leftTarget.typeId);
	const storeCallee = leftTarget.isVolatile ? "std.pointers.store_volatile" : "std.pointers.store";
	immutable stored = creek.emit_state.emitBinaryCall(state, destDoirType, storeCallee, leftTarget.doirName, rhsVal.doirName);
	return creek.emit_state.EmittedValue(stored, leftTarget.typeId, false, false, stored != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitSliceAssign(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lhsNode, const creek.emit_state.EmittedValue leftTarget, ecrs.registry.EntityId rhsNode, size_t depth) @trusted {
	if (!leftTarget.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "assignment left-hand side is not an lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	if (leftTarget.isConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot assign to `const` lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	creek.emit_state.markParamPointeeMutated(state, leftTarget.paramPointeeSlot);
	immutable savedExpected = state.expectedTargetType;
	state.expectedTargetType = leftTarget.typeId;
	immutable rawRight = emitExpression(state, rhsNode, depth);
	state.expectedTargetType = savedExpected;
	if (!rawRight.valid) return rawRight;
	const lhsIdent = creek.emit_types.extractIdentifierText(state, lhsNode);
	if (lhsIdent.length > 0) {
		if (auto lhsSym = creek.emit_state.lookupSymbol(state, lhsIdent)) {
			if (lhsSym.kind == creek.emit_state.SymbolKind.localSlot)
				lhsSym.sliceBacksLocal = creek.emit_slice.exprBacksLocalSliceStorage(state, rhsNode);
		}
	}
	immutable converted = creek.emit_slice.convertValueToSlice(state, rawRight, leftTarget.typeId);
	if (converted == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable destDoirType = creek.emit_state.emitTypeName(state, leftTarget.typeId);
	const storeCallee = leftTarget.isVolatile ? "std.pointers.store_volatile" : "std.pointers.store";
	immutable stored = creek.emit_state.emitBinaryCall(state, destDoirType, storeCallee, leftTarget.doirName, converted);
	return creek.emit_state.EmittedValue(stored, leftTarget.typeId, false, false, stored != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitConvertedLvalueStore(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue leftTarget, const creek.emit_state.EmittedValue valueToStore) {
	if (leftTarget.isBitfield) return emitBitfieldStore(state, leftTarget, valueToStore);
	if (leftTarget.isVectorLane) return emitVectorLaneStore(state, leftTarget, valueToStore);
	immutable converted = creek.emit_state.emitConvertValue(state, valueToStore, leftTarget.typeId);
	if (converted == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable destDoirType = creek.emit_state.emitTypeName(state, leftTarget.typeId);
	if (leftTarget.isAtomic) {
		immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
		immutable stored = creek.emit_state.emitTernaryCall(state, destDoirType, "std.atomics.store", leftTarget.doirName, converted, orderId);
		return creek.emit_state.EmittedValue(stored, leftTarget.typeId, false, false, stored != doir.core.strings.refused);
	}
	const storeCallee = leftTarget.isVolatile ? "std.pointers.store_volatile" : "std.pointers.store";
	immutable stored = creek.emit_state.emitBinaryCall(state, destDoirType, storeCallee, leftTarget.doirName, converted);
	return creek.emit_state.EmittedValue(stored, leftTarget.typeId, false, false, stored != doir.core.strings.refused);
}

private creek.emit_state.SymbolEntry* suspendMovedLhsForReinit(ref creek.emit_state.EmitState state, const(char)[] opText, ecrs.registry.EntityId lhsNode) @trusted {
	if (opText != "=") return null;
	const lhsIdentText = creek.emit_types.cstTrimmedText(state, lhsNode);
	if (lhsIdentText.length == 0 || fp.string.contains(lhsIdentText, " ") || fp.string.contains(lhsIdentText, "."))
		return null;
	auto candidateSym = creek.emit_state.lookupSymbol(state, lhsIdentText);
	if (candidateSym is null || !candidateSym.isMoved) return null;
	candidateSym.isMoved = false;
	return candidateSym;
}

private creek.emit_state.EmittedValue emitMoveOnlyAssign(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue leftTarget, const creek.emit_state.EmittedValue rightRaw, creek.emit_state.SymbolEntry* reinitMovedSym) {
	if (!leftTarget.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "assignment left-hand side is not an lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	if (leftTarget.isConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot assign to `const` lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	doir.core.strings.StringId movedDoir = doir.core.strings.refused;
	if (!creek.emit_cxx.emitMoveOnlyTransfer(state, rightRaw, leftTarget.typeId, movedDoir))
		return creek.emit_state.EmittedValue.init;
	if (reinitMovedSym !is null) reinitMovedSym.isMoved = false;
	immutable destDoir = creek.emit_state.emitTypeName(state, leftTarget.typeId);
	immutable stored = creek.emit_state.emitBinaryCall(state, destDoir, "std.pointers.store", leftTarget.doirName, movedDoir);
	return creek.emit_state.EmittedValue(stored, leftTarget.typeId, false, false, stored != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue finishAssignStore(ref creek.emit_state.EmitState state, const(char)[] opText, const creek.emit_state.EmittedValue leftTarget, const creek.emit_state.EmittedValue rightRaw, size_t depth) @trusted {
	creek.emit_state.EmittedValue assignOpRes;
	immutable assignOut = creek.emit_operator.tryEmitBinaryOperator(state, opText, leftTarget, rightRaw, depth + 1, assignOpRes);
	if (assignOut == creek.emit_operator.OperatorOutcome.matched) {
		creek.emit_state.markParamPointeeMutated(state, leftTarget.paramPointeeSlot);
		return assignOpRes;
	}
	if (assignOut == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	immutable rightSource = toRvalue(state, rightRaw);
	if (!rightSource.valid) return rightSource;
	if (!leftTarget.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "assignment left-hand side is not an lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	if (leftTarget.isConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot assign to `const` lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	creek.emit_state.markParamPointeeMutated(state, leftTarget.paramPointeeSlot);
	if (opText == "=")
		creek.emit_cxx.warnBitwiseRaiiCopyOrAssign(state, leftTarget.typeId, creek.emit_cxx.RaiiCopyKind.assignment);
	if (leftTarget.isAtomic && opText != "=") {
		immutable leftKind = creek.types.typeOf(*state.types, leftTarget.typeId).kind;
		if (creek.types.isIntegerKind(leftKind) && leftKind != creek.types.TypeKind.bool_) {
			immutable atomicRes = tryEmitAtomicCompoundAssign(state, opText, leftTarget, rightSource);
			if (atomicRes.valid) return atomicRes;
		}
		return emitAtomicCasCompoundAssign(state, opText, leftTarget, rightSource);
	}
	creek.emit_state.EmittedValue valueToStore = rightSource;
	if (opText != "=") {
		immutable currentVal = toRvalue(state, leftTarget);
		immutable binRule = compoundOpRule(state.grammar.rules, opText);
		valueToStore = emitBinaryValues(state, binRule, currentVal, rightSource);
		if (!valueToStore.valid) return valueToStore;
	}
	return emitConvertedLvalueStore(state, leftTarget, valueToStore);
}

// bounded: `creek.emit_state.maxEmitDepth`, plain and compound assignments
private creek.emit_state.EmittedValue emitAssignment(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lhsNode, ecrs.registry.EntityId opNode, ecrs.registry.EntityId rhsNode, size_t depth) @trusted {
	immutable outerAllowOr = state.allowDivergingOr;
	state.allowDivergingOr = false;
	scope(exit) state.allowDivergingOr = outerAllowOr;
	const opText = creek.emit_types.normalizeOperatorToken(creek.emit_types.cstTrimmedText(state, opNode));
	if (opText == "=") {
		creek.emit_state.EmittedValue computedRes;
		immutable subAssign = creek.emit_operator.tryEmitSubscriptAssignOperator(state, lhsNode, rhsNode, depth + 1, computedRes);
		if (subAssign == creek.emit_operator.OperatorOutcome.matched) return computedRes;
		if (subAssign == creek.emit_operator.OperatorOutcome.failed) return creek.emit_state.EmittedValue.init;
	}
	auto reinitMovedSym = suspendMovedLhsForReinit(state, opText, lhsNode);
	immutable leftTarget = emitExpression(state, lhsNode, depth);
	if (reinitMovedSym !is null) reinitMovedSym.isMoved = true;
	if (!leftTarget.valid) return creek.emit_state.EmittedValue.init;
	immutable targetBraced = creek.emit_init.findTargetBracedNode(state, rhsNode);
	if (targetBraced != ecrs.registry.invalidEntity) {
		if (reinitMovedSym !is null) reinitMovedSym.isMoved = false;
		return emitTargetBracedAssignment(state, lhsNode, leftTarget, opText, targetBraced, depth);
	}
	immutable rhsIsNestedAssign = parse.cst.syntaxNodeOf(*state.store, rhsNode).ruleId == state.grammar.rules.assignmentExpression
		&& parse.cst.childrenOf(*state.store, rhsNode).length == 3;
	immutable rhsAllowOr = outerAllowOr && opText == "=" && !rhsIsNestedAssign;
	if (opText == "=" && creek.types.typeOf(*state.types, leftTarget.typeId).specialRecord == creek.types.SpecialRecordKind.functionRef) {
		state.allowDivergingOr = rhsAllowOr;
		return emitFunctionRefAssign(state, lhsNode, leftTarget, rhsNode, depth);
	}
	if (opText == "=" && creek.types.typeOf(*state.types, leftTarget.typeId).kind == creek.types.TypeKind.slice) {
		state.allowDivergingOr = rhsAllowOr;
		return emitSliceAssign(state, lhsNode, leftTarget, rhsNode, depth);
	}
	immutable savedAssignExpected = state.expectedTargetType;
	if (opText == "=") state.expectedTargetType = leftTarget.typeId;
	state.allowDivergingOr = rhsAllowOr;
	immutable rightRaw = emitExpression(state, rhsNode, depth);
	state.allowDivergingOr = false;
	state.expectedTargetType = savedAssignExpected;
	if (!rightRaw.valid) return rightRaw;
	if (opText == "=" && creek.types.typeOf(*state.types, leftTarget.typeId).kind == creek.types.TypeKind.record
		&& creek.types.typeOf(*state.types, leftTarget.typeId).isMoveOnly)
		return emitMoveOnlyAssign(state, leftTarget, rightRaw, reinitMovedSym);
	if (reinitMovedSym !is null) reinitMovedSym.isMoved = false;
	return finishAssignStore(state, opText, leftTarget, rightRaw, depth);
}

private creek.emit_state.EmittedValue tryEmitAtomicCompoundAssign(ref creek.emit_state.EmitState state, const(char)[] opText, const creek.emit_state.EmittedValue leftTarget, const creek.emit_state.EmittedValue rightSource) {
	const fetchOp = atomicCompoundFetchOp(opText);
	if (fetchOp.length == 0) return creek.emit_state.EmittedValue.init;
	immutable rhsConv = creek.emit_state.emitConvertValue(state, rightSource, leftTarget.typeId);
	immutable destDoir = creek.types.ensureDoirType(*state.types, leftTarget.typeId, state.typesBlock, *state.strings);
	immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
	immutable oldVal = creek.emit_state.emitTernaryCall(state, destDoir, fetchOp, leftTarget.doirName, rhsConv, orderId);
	immutable combined = emitBinaryValues(state, compoundOpRule(state.grammar.rules, opText), creek.emit_state.EmittedValue(oldVal, leftTarget.typeId, false, false, oldVal != doir.core.strings.refused), creek.emit_state.EmittedValue(rhsConv, leftTarget.typeId, false, false, true));
	if (!combined.valid) return combined;
	immutable narrowed = creek.emit_state.emitConvertValue(state, combined, leftTarget.typeId);
	return creek.emit_state.EmittedValue(narrowed, leftTarget.typeId, false, false, narrowed != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitAtomicCasCompoundAssign(ref creek.emit_state.EmitState state, const(char)[] opText, const creek.emit_state.EmittedValue leftTarget, const creek.emit_state.EmittedValue rightSource) {
	immutable destDoir = creek.types.ensureDoirType(*state.types, leftTarget.typeId, state.typesBlock, *state.strings);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, leftTarget.typeId), state.typesBlock, *state.strings);
	immutable expSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", destDoir);
	immutable nextSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", destDoir);
	immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
	immutable initOld = creek.emit_state.emitBinaryCall(state, destDoir, "std.atomics.load", leftTarget.doirName, orderId);
	cast(void) creek.emit_state.emitBinaryCall(state, destDoir, "std.pointers.store", expSlot, initOld);

	immutable loopLabel = creek.emit_state.freshName(state, "_acmp_");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) doir.core.builders.pushCall(state.activeBlock, loopLabel, doir.core.strings.intern(*state.strings, "std.label"), doir.core.strings.intern(*state.strings, "std.place_label"), emptyArgs[]);
	immutable curOld = creek.emit_state.emitUnaryCall(state, destDoir, "std.pointers.load", expSlot);
	immutable binRule = compoundOpRule(state.grammar.rules, opText);
	immutable computed = emitBinaryValues(state, binRule, creek.emit_state.EmittedValue(curOld, leftTarget.typeId, false, false, curOld != doir.core.strings.refused), rightSource);
	if (!computed.valid) return computed;
	immutable desired = creek.emit_state.emitConvertValue(state, computed, leftTarget.typeId);
	if (desired == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	cast(void) creek.emit_state.emitBinaryCall(state, destDoir, "std.pointers.store", nextSlot, desired);

	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable okName = creek.emit_state.freshName(state, "_acmp_ok_");
	immutable doir.core.strings.StringId[5] casArgs = [leftTarget.doirName, expSlot, desired, orderId, orderId];
	if (doir.core.builders.pushCall(state.activeBlock, okName, u1Doir, doir.core.strings.intern(*state.strings, "std.atomics.compare_exchange_weak"), casArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	immutable retry = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", okName);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", retry, loopLabel);
	immutable loadedResult = creek.emit_state.emitUnaryCall(state, destDoir, "std.pointers.load", nextSlot);
	return creek.emit_state.EmittedValue(loadedResult, leftTarget.typeId, false, false, loadedResult != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitFunctionRefAssign(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lhsNode, const creek.emit_state.EmittedValue leftTarget, ecrs.registry.EntityId rhsNode, size_t depth) {
	if (!leftTarget.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "assignment left-hand side is not an lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	if (leftTarget.isConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot assign to `const` lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	creek.emit_state.markParamPointeeMutated(state, leftTarget.paramPointeeSlot);
	immutable rawRight = emitExpression(state, rhsNode, depth);
	if (!rawRight.valid) return rawRight;
	const lhsIdent = creek.emit_types.extractIdentifierText(state, lhsNode);
	if (lhsIdent.length > 0) {
		if (auto lhsSym = creek.emit_state.lookupSymbol(state, lhsIdent)) {
			if (lhsSym.kind == creek.emit_state.SymbolKind.localSlot)
				lhsSym.isFnRefBindingLocal = creek.emit_lambda.isLocalBackedFnRefInit(state, rawRight, rhsNode);
		}
	}
	immutable converted = creek.emit_lambda.convertArgPreservingFnRef(state, rawRight, leftTarget.typeId);
	if (converted == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable destDoirType = creek.emit_state.emitTypeName(state, leftTarget.typeId);
	immutable stored = creek.emit_state.emitBinaryCall(state, destDoirType, "std.pointers.store", leftTarget.doirName, converted);
	return creek.emit_state.EmittedValue(stored, leftTarget.typeId, false, false, stored != doir.core.strings.refused);
}

private creek.types.PointerQualifiers lvalueQualifiers(const creek.emit_state.EmittedValue value) @safe {
	ubyte bits = 0;
	if (value.isConst) bits |= cast(ubyte) creek.types.PointerQualifiers.const_;
	if (value.isVolatile) bits |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
	if (value.isAtomic) bits |= cast(ubyte) creek.types.PointerQualifiers.atomic_;
	return cast(creek.types.PointerQualifiers) bits;
}

private creek.types.PointerQualifiers arrayDecayQualifiers(ref const creek.emit_state.EmitState state, const creek.emit_state.EmittedValue value) {
	ubyte bits = cast(ubyte) lvalueQualifiers(value);
	if (creek.types.typeOf(*state.types, value.typeId).arrayConstElements)
		bits |= cast(ubyte) creek.types.PointerQualifiers.const_;
	return cast(creek.types.PointerQualifiers) bits;
}

private creek.emit_state.EmittedValue emitBitfieldLoadWord(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, doir.core.strings.StringId wordPtr, creek.types.TypeId wordType, uint bitInWord) {
	immutable storageBits = creek.types.scalarBits(creek.types.typeOf(*state.types, wordType).kind);
	immutable storageDoir = creek.types.ensureDoirType(*state.types, wordType, state.typesBlock, *state.strings);
	const loadCallee = target.isVolatile ? "std.pointers.load_volatile" : "std.pointers.load";
	immutable rawWord = creek.emit_state.emitUnaryCall(state, storageDoir, loadCallee, wordPtr);
	if (creek.types.isSignedKind(creek.types.typeOf(*state.types, target.typeId).kind)) {
		immutable signedStorage = signedIntegerTypeForBits(*state.types, storageBits);
		immutable signedDoir = creek.types.ensureDoirType(*state.types, signedStorage, state.typesBlock, *state.strings);
		auto word = creek.emit_state.emitUnaryCall(state, signedDoir, "std.reinterpret_bits", rawWord);
		immutable leftShift = storageBits - (bitInWord + target.bitWidth);
		if (leftShift > 0) {
			immutable shiftL = creek.emit_state.emitRuntimeInteger(state, signedStorage, cast(ulong) leftShift, creek.emit_state.SignKind.positive);
			word = creek.emit_state.emitBinaryCall(state, signedDoir, "std.shift_left", word, shiftL);
		}
		immutable rightShift = storageBits - target.bitWidth;
		if (rightShift > 0) {
			immutable shiftR = creek.emit_state.emitRuntimeInteger(state, signedStorage, cast(ulong) rightShift, creek.emit_state.SignKind.positive);
			word = creek.emit_state.emitBinaryCall(state, signedDoir, "std.shift_right", word, shiftR);
		}
		immutable converted = creek.emit_state.emitConvert(state, word, signedStorage, target.typeId);
		auto loadedResult = creek.emit_state.EmittedValue(converted, target.typeId, false, false, converted != doir.core.strings.refused);
		loadedResult.bitWidth = target.bitWidth;
		return loadedResult;
	}
	doir.core.strings.StringId word = rawWord;
	if (bitInWord > 0) {
		immutable shiftR = creek.emit_state.emitRuntimeInteger(state, wordType, cast(ulong) bitInWord, creek.emit_state.SignKind.positive);
		word = creek.emit_state.emitBinaryCall(state, storageDoir, "std.shift_right", word, shiftR);
	}
	if (target.bitWidth < storageBits) {
		immutable ulong mask = (1UL << target.bitWidth) - 1UL;
		immutable maskConst = creek.emit_state.emitRuntimeInteger(state, wordType, mask, creek.emit_state.SignKind.positive);
		word = creek.emit_state.emitBinaryCall(state, storageDoir, "std.bitwise_and", word, maskConst);
	}
	immutable converted = creek.emit_state.emitConvert(state, word, wordType, target.typeId);
	auto loadedResult = creek.emit_state.EmittedValue(converted, target.typeId, false, false, converted != doir.core.strings.refused);
	loadedResult.bitWidth = target.bitWidth;
	return loadedResult;
}

private creek.emit_state.EmittedValue emitBitfieldLoadBytes(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, doir.core.strings.StringId startBytePtr, uint bitInByte, uint spanBytes) {
	immutable u64Type = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable u64Doir = creek.types.ensureDoirType(*state.types, u64Type, state.typesBlock, *state.strings);
	immutable u8Type = creek.types.builtinType(*state.types, creek.types.TypeKind.uchar);
	immutable u8Doir = creek.types.ensureDoirType(*state.types, u8Type, state.typesBlock, *state.strings);
	immutable bytePtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, u8Type), state.typesBlock, *state.strings);
	const loadCallee = target.isVolatile ? "std.pointers.load_volatile" : "std.pointers.load";
	doir.core.strings.StringId accum = creek.emit_state.emitRuntimeInteger(state, u64Type, 0UL, creek.emit_state.SignKind.positive);
	uint consumed = 0;
	foreach (k; 0 .. spanBytes) {
		immutable uint startBit = k == 0 ? bitInByte : 0;
		immutable uint remBits = target.bitWidth - consumed;
		immutable uint bitsHere = (8 - startBit) < remBits ? (8 - startBit) : remBits;
		auto curBytePtr = startBytePtr;
		if (k > 0) {
			immutable kConst = creek.emit_state.emitRuntimeInteger(state, u64Type, cast(ulong) k, creek.emit_state.SignKind.positive);
			curBytePtr = creek.emit_state.emitBinaryCall(state, bytePtrDoir, "std.pointers.element_pointer", startBytePtr, kConst);
		}
		immutable rawByte = creek.emit_state.emitUnaryCall(state, u8Doir, loadCallee, curBytePtr);
		auto piece = creek.emit_state.emitConvert(state, rawByte, u8Type, u64Type);
		if (startBit > 0) {
			immutable shR = creek.emit_state.emitRuntimeInteger(state, u64Type, cast(ulong) startBit, creek.emit_state.SignKind.positive);
			piece = creek.emit_state.emitBinaryCall(state, u64Doir, "std.shift_right", piece, shR);
		}
		if (startBit + bitsHere < 8) {
			immutable maskB = creek.emit_state.emitRuntimeInteger(state, u64Type, (1UL << bitsHere) - 1UL, creek.emit_state.SignKind.positive);
			piece = creek.emit_state.emitBinaryCall(state, u64Doir, "std.bitwise_and", piece, maskB);
		}
		if (consumed > 0) {
			immutable shL = creek.emit_state.emitRuntimeInteger(state, u64Type, cast(ulong) consumed, creek.emit_state.SignKind.positive);
			piece = creek.emit_state.emitBinaryCall(state, u64Doir, "std.shift_left", piece, shL);
		}
		accum = creek.emit_state.emitBinaryCall(state, u64Doir, "std.bitwise_or", accum, piece);
		consumed += bitsHere;
	}
	immutable retVal = extractStoredBitfieldValue(state, target, creek.emit_state.emitConvert(state, accum, u64Type, target.typeId), accum, u64Type, 64);
	auto loadedResult = creek.emit_state.EmittedValue(retVal, target.typeId, false, false, retVal != doir.core.strings.refused);
	loadedResult.bitWidth = target.bitWidth;
	return loadedResult;
}

private creek.emit_state.EmittedValue emitBitfieldLoad(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target) {
	immutable storageKind = creek.types.typeOf(*state.types, target.bitfieldStorageType).kind;
	if (storageKind != creek.types.TypeKind.array)
		return emitBitfieldLoadWord(state, target, target.doirName, target.bitfieldStorageType, target.bitOffset);
	immutable uint byteOff = target.bitOffset / 8;
	immutable uint bitInByte = target.bitOffset % 8;
	immutable uint spanBytes = (bitInByte + target.bitWidth + 7) / 8;
	immutable startBytePtr = emitBitfieldStartBytePtr(state, target, byteOff);
	if (startBytePtr == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (!state.emitPureComptime && (spanBytes == 1 || spanBytes == 2 || spanBytes == 4 || spanBytes == 8)) {
		immutable wordType = unsignedWordTypeForBytes(*state.types, spanBytes);
		doir.core.strings.StringId wordPtr = startBytePtr;
		if (spanBytes > 1) {
			immutable wordPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, wordType), state.typesBlock, *state.strings);
			wordPtr = creek.emit_state.emitUnaryCall(state, wordPtrDoir, "std.reinterpret_bits", startBytePtr);
		}
		return emitBitfieldLoadWord(state, target, wordPtr, wordType, bitInByte);
	}
	return emitBitfieldLoadBytes(state, target, startBytePtr, bitInByte, spanBytes);
}

private creek.emit_state.EmittedValue emitComplexComparison(ref creek.emit_state.EmitState state, bool isEqual, creek.types.TypeId complexType, doir.core.strings.StringId leftName, doir.core.strings.StringId rightName) {
	immutable kind = creek.types.typeOf(*state.types, complexType).kind;
	immutable elemType = creek.types.complexElementType(*state.types, complexType);
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable leftRe = creek.emit_state.emitUnaryCall(state, elemDoir, creek.emit_state.complexOpName(kind, "real"), leftName);
	immutable leftIm = creek.emit_state.emitUnaryCall(state, elemDoir, creek.emit_state.complexOpName(kind, "imag"), leftName);
	immutable rightRe = creek.emit_state.emitUnaryCall(state, elemDoir, creek.emit_state.complexOpName(kind, "real"), rightName);
	immutable rightIm = creek.emit_state.emitUnaryCall(state, elemDoir, creek.emit_state.complexOpName(kind, "imag"), rightName);
	const cmpCallee = isEqual ? "std.float.is_equal" : "std.float.is_not_equal";
	const combCallee = isEqual ? "std.logical_and" : "std.logical_or";
	immutable reCmp = creek.emit_state.emitBinaryCall(state, u1Doir, cmpCallee, leftRe, rightRe);
	immutable imCmp = creek.emit_state.emitBinaryCall(state, u1Doir, cmpCallee, leftIm, rightIm);
	immutable flag = creek.emit_state.emitBinaryCall(state, u1Doir, combCallee, reCmp, imCmp);
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable asInt = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_int"), "creek.ops.bool_to_int", flag);
	return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
}

private const(char)[] atomicCompoundFetchOp(const(char)[] opText) @safe {
	if (opText == "+=") return "std.atomics.fetch_add";
	if (opText == "-=") return "std.atomics.fetch_subtract";
	if (opText == "&=") return "std.atomics.fetch_and";
	if (opText == "|=") return "std.atomics.fetch_or";
	if (opText == "^=") return "std.atomics.fetch_xor";
	return null;
}

private bool isGnuCompatBuiltinName(const(char)[] name) @safe {
	return name == "__builtin_expect" || name == "__builtin_expect_with_probability"
		|| name == "__builtin_constant_p" || name == "__builtin_types_compatible_p"
		|| name == "__builtin_clz" || name == "__builtin_clzl" || name == "__builtin_clzll"
		|| name == "__builtin_ctz" || name == "__builtin_ctzl" || name == "__builtin_ctzll"
		|| name == "__builtin_popcount" || name == "__builtin_popcountl" || name == "__builtin_popcountll"
		|| name == "__builtin_bswap16" || name == "__builtin_bswap32" || name == "__builtin_bswap64"
		|| name == "__builtin_memcpy" || name == "__builtin_memmove" || name == "__builtin_memset"
		|| name == "__builtin_huge_val" || name == "__builtin_huge_valf" || name == "__builtin_huge_vall"
		|| name == "__builtin_inf" || name == "__builtin_inff" || name == "__builtin_infl"
		|| name == "__builtin_nan" || name == "__builtin_nanf" || name == "__builtin_nanl"
		|| name == "__builtin_add_overflow" || name == "__builtin_sub_overflow" || name == "__builtin_mul_overflow";
}

private bool isBuiltinCallName(const(char)[] name) @safe {
	return name == "__builtin_va_start" || name == "__builtin_va_end" || name == "__builtin_va_copy"
		|| name == "__builtin_va_arg" || name == "__builtin_complex"
		|| name == "creal" || name == "cimag" || name == "crealf" || name == "cimagf"
		|| name == "creall" || name == "cimagl"
		|| name == "creek::length" || name == "::creek::length"
		|| name == "creek::pointer" || name == "::creek::pointer"
		|| name == "creek::field" || name == "::creek::field"
		|| name == "__builtin_trap" || name == "__builtin_unreachable"
		|| name == "__builtin_offsetof" || name == "__builtin_alloca"
		|| isGnuCompatBuiltinName(name)
		|| name == "creek::expect" || name == "::creek::expect"
		|| name == "creek::panic" || name == "::creek::panic"
		|| name == "creek::unreachable" || name == "::creek::unreachable"
		|| name == "creek::assert" || name == "::creek::assert"
		|| name == "creek::debug_assert" || name == "::creek::debug_assert"
		|| name == "creek::type_name" || name == "::creek::type_name"
		|| name == "creek::overload_set" || name == "::creek::overload_set"
		|| name == "creek::move" || name == "::creek::move"
		|| name == "creek::has_attribute" || name == "::creek::has_attribute"
		|| name == "creek::get_attribute" || name == "::creek::get_attribute"
		|| name == "creek::cxx::vtable_pointer" || name == "::creek::cxx::vtable_pointer"
		|| fp.string.startsWith(name, "__creek_atomic_");
}

private bool tryEmitCreekNamespacedBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, const(ecrs.registry.EntityId)[] arguments, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	const leaf = creek.emit_ns.matchCreekBuiltinLeaf(state, name);
	if (leaf == "has_attribute") {
		resultOut = creek.emit_interop.emitCreekHasAttributeCall(state, arguments, depth);
		return true;
	}
	if (leaf == "get_attribute") {
		resultOut = creek.emit_interop.emitCreekGetAttributeCall(state, arguments, depth);
		return true;
	}
	if (leaf == "move") {
		resultOut = creek.emit_cxx.emitCreekMoveBuiltin(state, arguments, depth);
		return true;
	}
	if (leaf == "panic") {
		resultOut = creek.emit_interop.emitCreekPanicCall(state, arguments, depth);
		return true;
	}
	if (leaf == "assert") {
		resultOut = creek.emit_interop.emitCreekAssertCall(state, arguments, creek.emit_interop.AssertMode.always_, depth);
		return true;
	}
	if (leaf == "debug_assert") {
		resultOut = creek.emit_interop.emitCreekAssertCall(state, arguments, creek.emit_interop.AssertMode.debugOnly, depth);
		return true;
	}
	if (leaf == "type_name") {
		resultOut = creek.emit_reflect.emitCreekTypeNameBuiltin(state, arguments, depth);
		return true;
	}
	if (leaf == "cxx::vtable_pointer") {
		resultOut = creek.emit_cxx.emitCreekCxxVptrBuiltin(state, arguments, depth);
		return true;
	}
	if (leaf == "overload_set") {
		cast(void) creek.emit_state.failEmit(state, "`creek::overload_set` must initialize an `auto` binding or be invoked directly");
		return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, compiler builtin calls (`va_*`, `_Complex`, `<stdatomic.h>`, `creek::loop_*`, `creek::expect`, `creek::move`, `creek::cxx::vtable_pointer`)
private creek.emit_state.EmittedValue emitBuiltinCall(ref creek.emit_state.EmitState state, const(char)[] name, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	const leaf = creek.emit_ns.matchCreekBuiltinLeaf(state, name);
	if (leaf == "expect")
		return creek.emit_interop.emitCreekExpectCall(state, suffixNode, depth);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectCallArguments(state, suffixNode, argNodes);
	const arguments = fp.dynarray.slice(argNodes);
	creek.emit_state.EmittedValue creekResult;
	if (tryEmitCreekNamespacedBuiltin(state, name, arguments, depth, creekResult))
		return creekResult;
	if (name == "__builtin_trap") {
		if (!creek.emit_state.emitHaltTerminator(state))
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	}
	if (name == "__builtin_unreachable" || leaf == "unreachable") {
		if (!creek.emit_state.emitUnreachableTerminator(state))
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	}
	if (name == "__builtin_alloca") {
		if (arguments.length != 1) {
			cast(void) creek.emit_state.failEmit(state, "`__builtin_alloca` expects exactly one size argument");
			return creek.emit_state.EmittedValue.init;
		}
		immutable sizeVal = emitRvalue(state, arguments[0], depth);
		if (!sizeVal.valid) return creek.emit_state.EmittedValue.init;
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable sizeU64 = creek.emit_state.emitConvertValue(state, sizeVal, u64Id);
		immutable alignConst = creek.emit_state.emitRuntimeInteger(state, u64Id, 16UL, creek.emit_state.SignKind.positive);
		immutable voidPtrType = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
		immutable voidPtrDoir = creek.types.ensureDoirType(*state.types, voidPtrType, state.typesBlock, *state.strings);
		immutable pushed = creek.emit_state.emitBinaryCall(state, voidPtrDoir, "std.stack.push", sizeU64, alignConst);
		return creek.emit_state.EmittedValue(pushed, voidPtrType, false, false, pushed != doir.core.strings.refused);
	}
	if (name == "__builtin_offsetof") {
		auto offsetVal = creek.emit_types.evalBuiltinOffsetof(state, suffixNode, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(offsetVal);
		if (offsetVal.kind != creek.emit_types.ConstantKind.integer) {
			if (!state.failed) cast(void) creek.emit_state.failEmit(state, "invalid `__builtin_offsetof(type, member)`");
			return creek.emit_state.EmittedValue.init;
		}
		immutable ulongType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable emitted = creek.emit_state.emitRuntimeInteger(state, ulongType, cast(ulong) offsetVal.signedValue, creek.emit_state.SignKind.positive);
		return creek.emit_state.EmittedValue(emitted, ulongType, false, false, emitted != doir.core.strings.refused);
	}
	if (leaf == "field") {
		if (arguments.length != 2) {
			cast(void) creek.emit_state.failEmit(state, "`creek::field(obj, f)` expects two arguments");
			return creek.emit_state.EmittedValue.init;
		}
		immutable objVal = emitExpression(state, arguments[0], depth + 1);
		if (!objVal.valid) return creek.emit_state.EmittedValue.init;
		return creek.emit_reflect.emitCreekFieldAccess(state, objVal, arguments[1], creek.emit_ns.MemberAccessKind.dot);
	}
	if (leaf == "length")
		return emitCreekLenBuiltin(state, arguments, depth);
	if (leaf == "pointer")
		return creek.emit_slice.emitCreekPointerCall(state, arguments, depth);
	if (fp.string.startsWith(name, "__builtin_va_"))
		return emitVariadicBuiltin(state, name, arguments, depth);
	if (name == "__builtin_complex" || fp.string.startsWith(name, "creal") || fp.string.startsWith(name, "cimag"))
		return emitComplexBuiltin(state, name, arguments, depth);
	if (fp.string.startsWith(name, "__builtin_"))
		return emitGnuCompatBuiltin(state, name, suffixNode, arguments, depth);
	return emitAtomicBuiltin(state, name, arguments, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, GNU/C23 compiler builtins (`expect`, `clz`/`ctz`/`popcount`/`bswap`, `memcpy`/`memmove`/`memset`, `constant_p`, `types_compatible_p`, `inf`/`nan`, `*_overflow`)
private creek.emit_state.EmittedValue emitGnuCompatBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, ecrs.registry.EntityId suffixNode, const(ecrs.registry.EntityId)[] arguments, size_t depth) @trusted {
	if (name == "__builtin_expect" || name == "__builtin_expect_with_probability") {
		if (arguments.length < 2) {
			cast(void) creek.emit_state.failEmit(state, "`__builtin_expect` expects at least two arguments");
			return creek.emit_state.EmittedValue.init;
		}
		immutable exprVal = emitRvalue(state, arguments[0], depth + 1);
		if (!exprVal.valid) return creek.emit_state.EmittedValue.init;
		immutable longType = creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
		immutable converted = creek.emit_state.emitConvertValue(state, exprVal, longType);
		return creek.emit_state.EmittedValue(converted, longType, false, false, converted != doir.core.strings.refused);
	}
	if (name == "__builtin_constant_p" || name == "__builtin_types_compatible_p") {
		auto folded = name == "__builtin_constant_p"
			? creek.emit_types.evalBuiltinConstantP(state, suffixNode, depth + 1)
			: creek.emit_types.evalBuiltinTypesCompatibleP(state, suffixNode, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		immutable intType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable emitted = creek.emit_state.emitRuntimeInteger(state, intType, cast(ulong) folded.signedValue, creek.emit_state.SignKind.positive);
		return creek.emit_state.EmittedValue(emitted, intType, false, false, emitted != doir.core.strings.refused);
	}
	if (name == "__builtin_memcpy" || name == "__builtin_memmove" || name == "__builtin_memset")
		return emitGnuMemBuiltin(state, name, arguments, depth);
	if (name == "__builtin_add_overflow" || name == "__builtin_sub_overflow" || name == "__builtin_mul_overflow")
		return emitGnuOverflowBuiltin(state, name, arguments, depth);
	if (name == "__builtin_huge_val" || name == "__builtin_huge_valf" || name == "__builtin_huge_vall"
		|| name == "__builtin_inf" || name == "__builtin_inff" || name == "__builtin_infl"
		|| name == "__builtin_nan" || name == "__builtin_nanf" || name == "__builtin_nanl")
		return emitGnuFloatConstBuiltinValue(state, name);
	return emitGnuBitBuiltin(state, name, arguments, depth);
}

private creek.emit_state.EmittedValue emitGnuFloatConstBuiltinValue(ref creek.emit_state.EmitState state, const(char)[] name) {
	immutable isNan = name == "__builtin_nan" || name == "__builtin_nanf" || name == "__builtin_nanl";
	creek.types.TypeId targetType = creek.types.builtinType(*state.types, creek.types.TypeKind.double_);
	if (name == "__builtin_huge_valf" || name == "__builtin_inff" || name == "__builtin_nanf")
		targetType = creek.types.builtinType(*state.types, creek.types.TypeKind.float_);
	else if (name == "__builtin_huge_vall" || name == "__builtin_infl" || name == "__builtin_nanl")
		targetType = creek.types.builtinType(*state.types, creek.types.TypeKind.ldouble);
	immutable emitted = creek.emit_state.emitRuntimeFloat(state, targetType, isNan ? double.nan : double.infinity);
	return creek.emit_state.EmittedValue(emitted, targetType, false, false, emitted != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitGnuBitBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, const(ecrs.registry.EntityId)[] arguments, size_t depth) @trusted {
	if (arguments.length != 1) {
		cast(void) creek.emit_state.failEmit(state, "bit builtin expects exactly one argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable argVal = emitRvalue(state, arguments[0], depth + 1);
	if (!argVal.valid) return creek.emit_state.EmittedValue.init;
	creek.types.TypeKind argKind = creek.types.TypeKind.uint_;
	string doirOp = "std.integer.leading_zeros";
	bool returnInt = true;
	if (name == "__builtin_clzl" || name == "__builtin_ctzl" || name == "__builtin_popcountl") argKind = creek.types.TypeKind.ulong_;
	else if (name == "__builtin_clzll" || name == "__builtin_ctzll" || name == "__builtin_popcountll" || name == "__builtin_bswap64") argKind = creek.types.TypeKind.ullong;
	else if (name == "__builtin_bswap16") argKind = creek.types.TypeKind.ushort_;
	if (fp.string.startsWith(name, "__builtin_ctz")) doirOp = "std.integer.trailing_zeros";
	else if (fp.string.startsWith(name, "__builtin_popcount")) doirOp = "std.integer.count_ones";
	else if (fp.string.startsWith(name, "__builtin_bswap")) { doirOp = "std.integer.byte_swap"; returnInt = false; }
	immutable targetArgType = creek.types.builtinType(*state.types, argKind);
	immutable targetArgDoir = creek.types.ensureDoirType(*state.types, targetArgType, state.typesBlock, *state.strings);
	immutable converted = creek.emit_state.emitConvertValue(state, argVal, targetArgType);
	immutable called = creek.emit_state.emitUnaryCall(state, targetArgDoir, doirOp, converted);
	if (called == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (!returnInt) return creek.emit_state.EmittedValue(called, targetArgType, false, false, true);
	immutable intType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable asInt = creek.emit_state.emitConvert(state, called, targetArgType, intType);
	return creek.emit_state.EmittedValue(asInt, intType, false, false, asInt != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitGnuMemBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, const(ecrs.registry.EntityId)[] arguments, size_t depth) @trusted {
	if (arguments.length != 3) {
		cast(void) creek.emit_state.failEmit(state, "memory builtin expects three arguments");
		return creek.emit_state.EmittedValue.init;
	}
	immutable dstVal = emitRvalue(state, arguments[0], depth + 1);
	immutable midVal = emitRvalue(state, arguments[1], depth + 1);
	immutable lenVal = emitRvalue(state, arguments[2], depth + 1);
	if (!dstVal.valid || !midVal.valid || !lenVal.valid) return creek.emit_state.EmittedValue.init;
	immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable dstPtr = creek.emit_state.emitConvertValue(state, dstVal, voidPtr);
	immutable countArg = creek.emit_state.emitConvertValue(state, lenVal, sizeType);
	doir.core.strings.StringId midArg;
	string opName;
	if (name == "__builtin_memset") {
		midArg = creek.emit_state.emitConvertValue(state, midVal, creek.types.builtinType(*state.types, creek.types.TypeKind.uchar));
		opName = "std.memory.set";
	} else {
		midArg = creek.emit_state.emitConvertValue(state, midVal, voidPtr);
		opName = name == "__builtin_memmove" ? "std.memory.move" : "std.memory.copy";
	}
	immutable called = creek.emit_state.emitTernaryCall(state, bpDoir, opName, dstPtr, midArg, countArg);
	return creek.emit_state.EmittedValue(called, voidPtr, false, false, called != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitGnuOverflowBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, const(ecrs.registry.EntityId)[] arguments, size_t depth) @trusted {
	if (arguments.length != 3) {
		cast(void) creek.emit_state.failEmit(state, "overflow builtin expects three arguments");
		return creek.emit_state.EmittedValue.init;
	}
	immutable leftVal = emitRvalue(state, arguments[0], depth + 1);
	immutable rightVal = emitRvalue(state, arguments[1], depth + 1);
	immutable resPtr = emitRvalue(state, arguments[2], depth + 1);
	if (!leftVal.valid || !rightVal.valid || !resPtr.valid) return creek.emit_state.EmittedValue.init;
	const ptrInfo = &creek.types.typeOf(*state.types, resPtr.typeId);
	if (ptrInfo.kind != creek.types.TypeKind.pointer || !creek.types.isIntegerKind(creek.types.typeOf(*state.types, ptrInfo.inner).kind)) {
		cast(void) creek.emit_state.failEmit(state, "overflow builtin destination must be a pointer to an integer type");
		return creek.emit_state.EmittedValue.init;
	}
	immutable resType = ptrInfo.inner;
	immutable resKind = creek.types.typeOf(*state.types, resType).kind;
	immutable lhsKind = creek.types.typeOf(*state.types, leftVal.typeId).kind;
	immutable rhsKind = creek.types.typeOf(*state.types, rightVal.typeId).kind;
	immutable string arithOp = name == "__builtin_add_overflow" ? "std.integer.add"
		: (name == "__builtin_sub_overflow" ? "std.integer.subtract" : "std.integer.multiply");
	immutable string ovOp = name == "__builtin_add_overflow" ? "std.would_overflow.add"
		: (name == "__builtin_sub_overflow" ? "std.would_overflow.subtract" : "std.would_overflow.multiply");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable resDoir = creek.types.ensureDoirType(*state.types, resType, state.typesBlock, *state.strings);
	doir.core.strings.StringId wrappedRes;
	doir.core.strings.StringId ovFlag;
	if (lhsKind == resKind && rhsKind == resKind) {
		ovFlag = creek.emit_state.emitBinaryCall(state, u1Doir, ovOp, leftVal.doirName, rightVal.doirName);
		wrappedRes = creek.emit_state.emitBinaryCall(state, resDoir, arithOp, leftVal.doirName, rightVal.doirName);
	} else {
		immutable allUnsigned = !creek.types.isSignedKind(lhsKind) && !creek.types.isSignedKind(rhsKind) && !creek.types.isSignedKind(resKind);
		immutable wideType = creek.types.builtinType(*state.types, allUnsigned ? creek.types.TypeKind.uint128 : creek.types.TypeKind.int128);
		immutable wideDoir = creek.types.ensureDoirType(*state.types, wideType, state.typesBlock, *state.strings);
		immutable lhsW = creek.emit_state.emitConvertValue(state, leftVal, wideType);
		immutable rhsW = creek.emit_state.emitConvertValue(state, rightVal, wideType);
		immutable ovWide = creek.emit_state.emitBinaryCall(state, u1Doir, ovOp, lhsW, rhsW);
		immutable resW = creek.emit_state.emitBinaryCall(state, wideDoir, arithOp, lhsW, rhsW);
		wrappedRes = creek.emit_state.emitConvert(state, resW, wideType, resType);
		immutable roundTrip = creek.emit_state.emitConvert(state, wrappedRes, resType, wideType);
		immutable ovTrunc = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_not_equal", roundTrip, resW);
		ovFlag = creek.emit_state.emitBinaryCall(state, u1Doir, "std.logical_or", ovWide, ovTrunc);
	}
	if (creek.emit_state.emitBinaryCall(state, resDoir, "std.pointers.store", resPtr.doirName, wrappedRes) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	immutable boolDoir = creek.types.ensureDoirType(*state.types, boolType, state.typesBlock, *state.strings);
	immutable asBool = creek.emit_state.emitUnaryCall(state, boolDoir, "std.numbers.widen", ovFlag);
	return creek.emit_state.EmittedValue(asBool, boolType, false, false, asBool != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, `creek::length` for `constexpr char[]`, string literals, and fixed arrays
private creek.emit_state.EmittedValue emitCreekLenBuiltin(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] arguments, size_t depth) {
	if (arguments.length != 1) {
		cast(void) creek.emit_state.failEmit(state, "`creek::length` expects exactly one argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable sizeTypeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	auto folded = creek.emit_types.evaluateConstantExpr(state, arguments[0], depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.stringBytes) {
		immutable name = creek.emit_state.emitRuntimeInteger(state, sizeTypeId, cast(ulong) fp.string.size(folded.textValue), creek.emit_state.SignKind.positive);
		return creek.emit_state.EmittedValue(name, sizeTypeId, false, false, name != doir.core.strings.refused);
	}
	immutable inferred = creek.emit_types.inferExpressionType(state, arguments[0], depth + 1);
	if (inferred != creek.types.invalidType && creek.types.typeOf(*state.types, inferred).kind == creek.types.TypeKind.array) {
		immutable arrLen = creek.types.typeOf(*state.types, inferred).arraySize;
		if (arrLen > 0) {
			immutable name = creek.emit_state.emitRuntimeInteger(state, sizeTypeId, cast(ulong) arrLen, creek.emit_state.SignKind.positive);
			return creek.emit_state.EmittedValue(name, sizeTypeId, false, false, name != doir.core.strings.refused);
		}
	}
	return creek.emit_slice.emitCreekLenCall(state, arguments, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, `va_start`, `va_end`, `va_copy`, `va_arg`
private creek.emit_state.EmittedValue emitVariadicBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, const(ecrs.registry.EntityId)[] arguments, size_t depth) @trusted {
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	if (name == "__builtin_va_start" || name == "__builtin_va_end") {
		if (arguments.length < 1) return creek.emit_state.EmittedValue.init;
		immutable apVal = emitRvalue(state, arguments[0], depth);
		if (!apVal.valid) return creek.emit_state.EmittedValue.init;
		immutable callee = doir.core.strings.intern(*state.strings, name == "__builtin_va_start" ? "std.variadic.start" : "std.variadic.end");
		immutable doir.core.strings.StringId[1] callArgs = [apVal.doirName];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, callee, callArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
	}
	if (name == "__builtin_va_copy") {
		if (arguments.length < 2) return creek.emit_state.EmittedValue.init;
		immutable dstVal = emitRvalue(state, arguments[0], depth);
		immutable srcVal = emitRvalue(state, arguments[1], depth);
		if (!dstVal.valid || !srcVal.valid) return creek.emit_state.EmittedValue.init;
		immutable callee = doir.core.strings.intern(*state.strings, "std.variadic.copy");
		immutable doir.core.strings.StringId[2] callArgs = [dstVal.doirName, srcVal.doirName];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, callee, callArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
	}
	if (arguments.length < 2) return creek.emit_state.EmittedValue.init;
	immutable apVal = emitRvalue(state, arguments[0], depth);
	if (!apVal.valid) return creek.emit_state.EmittedValue.init;
	const typeText = creek.emit_types.cstTrimmedText(state, arguments[1]);
	immutable savedRoot = state.cstRoot;
	auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, typeText, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
	if (!reparsed.ok) {
		cast(void) creek.emit_state.failEmit(state, "invalid type name in `va_arg`");
		return creek.emit_state.EmittedValue.init;
	}
	state.cstRoot = reparsed.root;
	scope(exit) state.cstRoot = savedRoot;
	immutable typeNameNode = creek.emit_types.findDirectChild(state, reparsed.root, state.grammar.rules.typeName);
	immutable targetType = creek.emit_types.resolveTypeName(state, typeNameNode, depth + 1);
	if (targetType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "unresolved type in `va_arg`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable targetDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	immutable extracted = creek.emit_state.emitUnaryCall(state, targetDoir, "std.variadic.arg", apVal.doirName);
	return creek.emit_state.EmittedValue(extracted, targetType, false, false, extracted != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, `__builtin_complex`, `creal*`, `cimag*`
private creek.emit_state.EmittedValue emitComplexBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, const(ecrs.registry.EntityId)[] arguments, size_t depth) {
	if (name == "__builtin_complex") {
		if (arguments.length < 2) return creek.emit_state.EmittedValue.init;
		immutable reVal = emitRvalue(state, arguments[0], depth);
		immutable imVal = emitRvalue(state, arguments[1], depth);
		if (!reVal.valid || !imVal.valid) return creek.emit_state.EmittedValue.init;
		immutable elemKind = creek.types.typeOf(*state.types, reVal.typeId).kind;
		immutable complexKind = elemKind == creek.types.TypeKind.float_
			? creek.types.TypeKind.complexFloat
			: (elemKind == creek.types.TypeKind.ldouble ? creek.types.TypeKind.complexLdouble : creek.types.TypeKind.complexDouble);
		immutable complexType = creek.types.builtinType(*state.types, complexKind);
		immutable elemType = creek.types.complexElementType(*state.types, complexType);
		immutable reConv = creek.emit_state.emitConvert(state, reVal.doirName, reVal.typeId, elemType);
		immutable imConv = creek.emit_state.emitConvert(state, imVal.doirName, imVal.typeId, elemType);
		immutable complexDoir = creek.types.ensureDoirType(*state.types, complexType, state.typesBlock, *state.strings);
		immutable made = creek.emit_state.emitBinaryCall(state, complexDoir, creek.emit_state.complexOpName(complexKind, "make"), reConv, imConv);
		return creek.emit_state.EmittedValue(made, complexType, false, false, made != doir.core.strings.refused);
	}
	if (arguments.length < 1) return creek.emit_state.EmittedValue.init;
	immutable argVal = emitRvalue(state, arguments[0], depth);
	if (!argVal.valid) return creek.emit_state.EmittedValue.init;
	immutable isReal = fp.string.startsWith(name, "creal");
	immutable isFloat32 = name == "crealf" || name == "cimagf";
	immutable isLongDouble = name == "creall" || name == "cimagl";
	immutable complexKind = isFloat32
		? creek.types.TypeKind.complexFloat
		: (isLongDouble ? creek.types.TypeKind.complexLdouble : creek.types.TypeKind.complexDouble);
	immutable complexType = creek.types.builtinType(*state.types, complexKind);
	immutable elemType = creek.types.complexElementType(*state.types, complexType);
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	immutable convComplex = creek.emit_state.emitConvert(state, argVal.doirName, argVal.typeId, complexType);
	immutable part = creek.emit_state.emitUnaryCall(state, elemDoir, creek.emit_state.complexOpName(complexKind, isReal ? "real" : "imag"), convComplex);
	return creek.emit_state.EmittedValue(part, elemType, false, false, part != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, `<stdatomic.h>` builtin lowering
private creek.emit_state.EmittedValue emitAtomicBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, const(ecrs.registry.EntityId)[] arguments, size_t depth) {
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	if (name == "__creek_atomic_fence" && arguments.length >= 1) {
		immutable orderId = atomicOrderName(state, arguments[0], depth);
		immutable callee = doir.core.strings.intern(*state.strings, "std.atomics.fence");
		immutable doir.core.strings.StringId[1] callArgs = [orderId];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, callee, callArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
	}
	if (arguments.length < 2) return creek.emit_state.EmittedValue.init;
	immutable ptrVal = emitRvalue(state, arguments[0], depth);
	if (!ptrVal.valid || creek.types.typeOf(*state.types, ptrVal.typeId).kind != creek.types.TypeKind.pointer)
		return creek.emit_state.EmittedValue.init;
	immutable elemType = creek.types.typeOf(*state.types, ptrVal.typeId).inner;
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	if (name == "__creek_atomic_load") {
		immutable orderId = atomicOrderName(state, arguments[1], depth);
		immutable loaded = creek.emit_state.emitBinaryCall(state, elemDoir, "std.atomics.load", ptrVal.doirName, orderId);
		return creek.emit_state.EmittedValue(loaded, elemType, false, false, loaded != doir.core.strings.refused);
	}
	if (name == "__creek_atomic_cas_strong" || name == "__creek_atomic_cas_weak") {
		if (arguments.length < 5) return creek.emit_state.EmittedValue.init;
		immutable expVal = emitRvalue(state, arguments[1], depth);
		immutable desVal = emitRvalue(state, arguments[2], depth);
		if (!expVal.valid || !desVal.valid) return creek.emit_state.EmittedValue.init;
		immutable desConv = creek.emit_state.emitConvertValue(state, desVal, elemType);
		immutable succOrd = atomicOrderName(state, arguments[3], depth);
		immutable failOrd = atomicOrderName(state, arguments[4], depth);
		immutable flagName = creek.emit_state.freshName(state, "_cas_");
		immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
		immutable casCallee = doir.core.strings.intern(*state.strings, name == "__creek_atomic_cas_strong" ? "std.atomics.compare_exchange_strong" : "std.atomics.compare_exchange_weak");
		immutable doir.core.strings.StringId[5] casArgs = [ptrVal.doirName, expVal.doirName, desConv, succOrd, failOrd];
		if (doir.core.builders.pushCall(state.activeBlock, flagName, u1Doir, casCallee, casArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		immutable boolId = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
		immutable boolDoir = creek.types.ensureDoirType(*state.types, boolId, state.typesBlock, *state.strings);
		immutable widened = creek.emit_state.emitUnaryCall(state, boolDoir, "std.numbers.widen", flagName);
		return creek.emit_state.EmittedValue(widened, boolId, false, false, widened != doir.core.strings.refused);
	}
	if (arguments.length < 3) return creek.emit_state.EmittedValue.init;
	immutable argVal = emitRvalue(state, arguments[1], depth);
	if (!argVal.valid) return creek.emit_state.EmittedValue.init;
	doir.core.strings.StringId argConv = doir.core.strings.refused;
	if (creek.types.typeOf(*state.types, elemType).kind == creek.types.TypeKind.pointer
		&& (name == "__creek_atomic_fetch_add" || name == "__creek_atomic_fetch_sub")) {
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable u64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_ulong");
		auto deltaBytes = creek.emit_state.emitConvertValue(state, argVal, u64Id);
		immutable pointee = creek.types.typeOf(*state.types, elemType).inner;
		immutable elemBytes = creek.types.typeSizeBytes(*state.types, pointee);
		if (elemBytes > 1) {
			immutable stride = creek.emit_state.emitRuntimeInteger(state, u64Id, elemBytes, creek.emit_state.SignKind.positive);
			deltaBytes = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", deltaBytes, stride);
		}
		argConv = creek.emit_state.emitUnaryCall(state, elemDoir, "std.reinterpret_bits", deltaBytes);
	} else {
		argConv = creek.emit_state.emitConvertValue(state, argVal, elemType);
	}
	immutable orderId = atomicOrderName(state, arguments[2], depth);
	const doirOp = atomicBuiltinDoirOp(name);
	immutable outcome = creek.emit_state.emitTernaryCall(state, elemDoir, doirOp, ptrVal.doirName, argConv, orderId);
	if (name == "__creek_atomic_store")
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, outcome != doir.core.strings.refused);
	return creek.emit_state.EmittedValue(outcome, elemType, false, false, outcome != doir.core.strings.refused);
}


// --- SIMD `creek::Vector` & `creek::Distinct` lowering helpers ---------------

private creek.emit_state.EmittedValue emitVectorSubscript(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, ecrs.registry.EntityId indexNode, size_t depth) @trusted {
	immutable idxVal = emitRvalue(state, indexNode, depth);
	if (!idxVal.valid) return creek.emit_state.EmittedValue.init;
	immutable ulongType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable idxU64 = creek.emit_state.emitConvertValue(state, idxVal, ulongType);
	immutable idxPs = idxU64 != doir.core.strings.refused
		? creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.pointer_sized"), "std.reinterpret_bits", idxU64)
		: doir.core.strings.refused;
	if (idxPs == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable elemType = creek.types.typeOf(*state.types, base.typeId).inner;
	if (base.isLvalue) {
		auto laneVal = creek.emit_state.EmittedValue(base.doirName, elemType, true, false, true);
		laneVal.isVectorLane = true;
		laneVal.vectorSlotName = base.doirName;
		laneVal.vectorLaneIndex = idxPs;
		laneVal.vectorTypeId = base.typeId;
		laneVal.isConst = base.isConst;
		laneVal.paramPointeeSlot = base.paramPointeeSlot;
		return laneVal;
	}
	immutable elemDoir = creek.emit_state.emitTypeName(state, elemType);
	immutable extracted = creek.emit_state.emitBinaryCall(state, elemDoir, "std.vector.extract_lane", base.doirName, idxPs);
	return creek.emit_state.EmittedValue(extracted, elemType, false, false, extracted != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitVectorLaneLoad(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lane) {
	immutable vecDoir = creek.emit_state.emitTypeName(state, lane.vectorTypeId);
	immutable elemDoir = creek.emit_state.emitTypeName(state, lane.typeId);
	immutable loadedVec = creek.emit_state.emitUnaryCall(state, vecDoir, "std.pointers.load", lane.vectorSlotName);
	if (loadedVec == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable extracted = creek.emit_state.emitBinaryCall(state, elemDoir, "std.vector.extract_lane", loadedVec, lane.vectorLaneIndex);
	return creek.emit_state.EmittedValue(extracted, lane.typeId, false, false, extracted != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitVectorLaneStore(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue lane, const creek.emit_state.EmittedValue valueToStore) {
	immutable converted = creek.emit_state.emitConvertValue(state, valueToStore, lane.typeId);
	if (converted == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable vecDoir = creek.emit_state.emitTypeName(state, lane.vectorTypeId);
	immutable loadedVec = creek.emit_state.emitUnaryCall(state, vecDoir, "std.pointers.load", lane.vectorSlotName);
	if (loadedVec == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable updatedVec = creek.emit_state.emitTernaryCall(state, vecDoir, "std.vector.insert_lane", loadedVec, converted, lane.vectorLaneIndex);
	if (updatedVec == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (creek.emit_state.emitBinaryCall(state, vecDoir, "std.pointers.store", lane.vectorSlotName, updatedVec) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(converted, lane.typeId, false, false, true);
}

private creek.emit_state.EmittedValue emitUnaryVector(ref creek.emit_state.EmitState state, const(char)[] opText, const creek.emit_state.EmittedValue operand) {
	if (opText == "+") return operand;
	if (opText != "-") {
		cast(void) creek.emit_state.failEmit(state, "unsupported unary operator on `creek::Vector`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable elemType = creek.types.typeOf(*state.types, operand.typeId).inner;
	immutable elemKind = creek.types.typeOf(*state.types, elemType).kind;
	immutable zeroElem = creek.types.isFloatKind(elemKind)
		? creek.emit_state.emitRuntimeFloat(state, elemType, 0.0)
		: creek.emit_state.emitRuntimeInteger(state, elemType, 0UL, creek.emit_state.SignKind.positive);
	immutable vecDoir = creek.emit_state.emitTypeName(state, operand.typeId);
	immutable zeroVec = creek.emit_state.emitUnaryCall(state, vecDoir, "std.vector.splat", zeroElem);
	if (zeroVec == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable neg = creek.emit_state.emitBinaryCall(state, vecDoir, "std.vector.subtract", zeroVec, operand.doirName);
	return creek.emit_state.EmittedValue(neg, operand.typeId, false, false, neg != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitBinaryVector(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	if (leftVal.typeId != rightVal.typeId) {
		cast(void) creek.emit_state.failEmit(state, "`creek::Vector` binary operation requires identical vector types");
		return creek.emit_state.EmittedValue.init;
	}
	const rules = &state.grammar.rules;
	string vecOp;
	if (rule == rules.opAdd) vecOp = "std.vector.add";
	else if (rule == rules.opSub) vecOp = "std.vector.subtract";
	else if (rule == rules.opMul) vecOp = "std.vector.multiply";
	else if (rule == rules.opDiv) vecOp = "std.vector.divide";
	else if (rule == rules.opBitAnd) vecOp = "std.vector.bitwise_and";
	else if (rule == rules.opBitOr) vecOp = "std.vector.bitwise_or";
	else if (rule == rules.opBitXor) vecOp = "std.vector.bitwise_xor";
	else {
		cast(void) creek.emit_state.failEmit(state, "unsupported binary operator on `creek::Vector`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable vecDoir = creek.emit_state.emitTypeName(state, leftVal.typeId);
	immutable outcome = creek.emit_state.emitBinaryCall(state, vecDoir, vecOp, leftVal.doirName, rightVal.doirName);
	return creek.emit_state.EmittedValue(outcome, leftVal.typeId, false, false, outcome != doir.core.strings.refused);
}

private creek.types.TypeId unwrapDistinctScalarBase(ref const creek.types.TypeTable types, creek.types.TypeId id) {
	creek.types.TypeId currentType = id;
	for (size_t step = 0; step < 16; ++step) {
		const info = &creek.types.typeOf(types, currentType);
		if (!info.isNominalDistinct || info.distinctBase == creek.types.invalidType) break;
		currentType = info.distinctBase;
	}
	return currentType;
}

private creek.emit_state.EmittedValue emitUnaryDistinct(ref creek.emit_state.EmitState state, const(char)[] opText, const creek.emit_state.EmittedValue operand) {
	immutable baseType = unwrapDistinctScalarBase(*state.types, operand.typeId);
	immutable baseDoir = creek.emit_state.emitTypeName(state, baseType);
	immutable rawBase = creek.emit_state.emitUnaryCall(state, baseDoir, "std.reinterpret_bits", operand.doirName);
	if (rawBase == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (opText == "+") return operand;
	const callee = opText == "~"
		? "std.bitwise_not"
		: (creek.types.isFloatKind(creek.types.typeOf(*state.types, baseType).kind) ? "std.float.negate" : "std.integer.negate");
	immutable computed = creek.emit_state.emitUnaryCall(state, baseDoir, callee, rawBase);
	immutable distDoir = creek.emit_state.emitTypeName(state, operand.typeId);
	immutable wrapped = computed != doir.core.strings.refused
		? creek.emit_state.emitUnaryCall(state, distDoir, "std.reinterpret_bits", computed)
		: doir.core.strings.refused;
	return creek.emit_state.EmittedValue(wrapped, operand.typeId, false, false, wrapped != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitBinaryDistinct(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	if (leftVal.typeId != rightVal.typeId) {
		cast(void) creek.emit_state.failEmit(state, "cannot mix `creek::Distinct` type with incompatible operand; use an explicit cast");
		return creek.emit_state.EmittedValue.init;
	}
	immutable baseType = unwrapDistinctScalarBase(*state.types, leftVal.typeId);
	immutable baseDoir = creek.emit_state.emitTypeName(state, baseType);
	immutable lRaw = creek.emit_state.emitUnaryCall(state, baseDoir, "std.reinterpret_bits", leftVal.doirName);
	immutable rRaw = creek.emit_state.emitUnaryCall(state, baseDoir, "std.reinterpret_bits", rightVal.doirName);
	if (lRaw == doir.core.strings.refused || rRaw == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	immutable baseRes = emitBinaryValues(state, rule, creek.emit_state.EmittedValue(lRaw, baseType, false, false, true), creek.emit_state.EmittedValue(rRaw, baseType, false, false, true));
	if (!baseRes.valid || isComparisonRule(state.grammar.rules, rule)) return baseRes;
	immutable backBase = creek.emit_state.emitConvertValue(state, baseRes, baseType);
	immutable distDoir = creek.emit_state.emitTypeName(state, leftVal.typeId);
	immutable wrapped = backBase != doir.core.strings.refused
		? creek.emit_state.emitUnaryCall(state, distDoir, "std.reinterpret_bits", backBase)
		: doir.core.strings.refused;
	return creek.emit_state.EmittedValue(wrapped, leftVal.typeId, false, false, wrapped != doir.core.strings.refused);
}

private const(char)[] atomicBuiltinDoirOp(const(char)[] name) @safe {
	if (name == "__creek_atomic_store") return "std.atomics.store";
	if (name == "__creek_atomic_exchange") return "std.atomics.exchange";
	if (name == "__creek_atomic_fetch_add") return "std.atomics.fetch_add";
	if (name == "__creek_atomic_fetch_sub") return "std.atomics.fetch_subtract";
	if (name == "__creek_atomic_fetch_and") return "std.atomics.fetch_and";
	if (name == "__creek_atomic_fetch_or") return "std.atomics.fetch_or";
	return "std.atomics.fetch_xor";
}

private doir.core.strings.StringId atomicOrderName(ref creek.emit_state.EmitState state, ecrs.registry.EntityId orderNode, size_t depth) {
	auto folded = creek.emit_types.evaluateConstantExpr(state, orderNode, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		if (folded.signedValue == 0) return doir.core.strings.intern(*state.strings, "std.atomics.relaxed");
		if (folded.signedValue == 1 || folded.signedValue == 2) return doir.core.strings.intern(*state.strings, "std.atomics.acquire");
		if (folded.signedValue == 3) return doir.core.strings.intern(*state.strings, "std.atomics.release");
		if (folded.signedValue == 4) return doir.core.strings.intern(*state.strings, "std.atomics.acquire_release");
	}
	return doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
}

private parse.grammar.RuleId compoundOpRule(ref const creek.syntax.grammar.RuleIds rules, const(char)[] opText) @safe {
	if (opText == "+=") return rules.opAdd;
	if (opText == "-=") return rules.opSub;
	if (opText == "*=") return rules.opMul;
	if (opText == "/=") return rules.opDiv;
	if (opText == "%=") return rules.opRem;
	if (opText == "<<=") return rules.opShl;
	if (opText == ">>=") return rules.opShr;
	if (opText == "&=") return rules.opBitAnd;
	if (opText == "^=") return rules.opBitXor;
	return rules.opBitOr;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Expression lowering emits DOIR IR for arithmetic, comparisons, strings, and short-circuit operators.
	static import creek.driver;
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

	auto parsed = creek.syntax.grammar.parseInto(grammar, store, "(1 + 2 * 3) == 7 && 1", creek.syntax.grammar.GrammarEntry.standaloneExpression);
	state.cstRoot = parsed.root;
	immutable emitted = emitRvalue(state, parsed.root);
	assert(emitted.valid, "compound expression lowers to DOIR");
}
