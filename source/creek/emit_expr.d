/// Expression lowering and `SYN-Typedef` cast-vs-binary disambiguation over `libparse` CSTs (`creek.spec.md` §3–4).
module creek.emit_expr;

static import creek.emit_comptime;
static import creek.emit_init;
static import creek.emit_interop;
static import creek.emit_ns;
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
	if (isPrattBinaryOp(*rules, rule) && children.length == 2) return emitBinary(state, rule, children[0], children[1], depth + 1);
	if (rule == rules.castExpression && children.length == 2) return emitCastOrBinary(state, children[0], children[1], depth + 1);
	if (rule == rules.unaryExpression) return emitUnary(state, node, children, depth + 1);
	if (rule == rules.postfixExpression) return emitPostfix(state, children, depth + 1);
	if (rule == rules.compoundLiteral) return creek.emit_init.emitCompoundLiteral(state, node, depth + 1);
	if (rule == rules.genericSelection) {
		immutable selected = creek.emit_types.selectGenericAssociation(state, node, depth + 1);
		return selected != ecrs.registry.invalidEntity ? emitExpression(state, selected, depth + 1) : invalid;
	}
	if (isControlExprRule(*rules, rule)) return emitControlExpr(state, rule, node, depth + 1);
	if (rule == rules.primaryExpression) return emitPrimary(state, node, children, depth + 1);
	if (rule == rules.integerConstant) return emitIntegerNode(state, node);
	if (rule == rules.characterConstant) return emitCharNode(state, node);
	if (rule == rules.floatingConstant) return emitFloatNode(state, node);
	if (rule == rules.predefinedConstant) return emitPredefinedNode(state, node);
	if (rule == rules.stringLiteral) return emitStringNode(state, node);
	if (rule == rules.qualifiedIdentifier) return emitIdentifierRef(state, node);
	if (children.length == 1) return emitExpression(state, children[0], depth + 1);
	cast(void) creek.emit_state.failEmit(state, "unsupported expression form");
	return invalid;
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
		return value;
	}
	if (kind == creek.types.TypeKind.vaList) {
		immutable vaPtrType = creek.types.makePointer(*state.types, value.typeId);
		return creek.emit_state.EmittedValue(value.doirName, vaPtrType, false, false, true);
	}
	if (kind == creek.types.TypeKind.array) {
		immutable quals = lvalueQualifiers(value);
		immutable elemPtrType = creek.types.makePointer(*state.types, creek.types.typeOf(*state.types, value.typeId).inner, quals);
		immutable destDoirType = creek.emit_state.emitTypeName(state, elemPtrType);
		if (destDoirType == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		immutable decayed = creek.emit_state.emitUnaryCall(state, destDoirType, "std.reinterpret_bits", value.doirName);
		return creek.emit_state.EmittedValue(decayed, elemPtrType, false, false, decayed != doir.core.strings.refused);
	}
	if (value.isBitfield) return emitBitfieldLoad(state, value);
	immutable valDoirType = creek.emit_state.emitTypeName(state, value.typeId);
	if (valDoirType == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (value.isAtomic) {
		immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
		immutable loaded = creek.emit_state.emitBinaryCall(state, valDoirType, "std.atomics.load", value.doirName, orderId);
		return creek.emit_state.EmittedValue(loaded, value.typeId, false, false, loaded != doir.core.strings.refused);
	}
	const loadCallee = value.isVolatile ? "std.pointers.load_volatile" : "std.pointers.load";
	immutable loaded = creek.emit_state.emitUnaryCall(state, valDoirType, loadCallee, value.doirName);
	return creek.emit_state.EmittedValue(loaded, value.typeId, false, false, loaded != doir.core.strings.refused);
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
	immutable storageType = target.bitfieldStorageType;
	immutable storageBits = creek.types.scalarBits(creek.types.typeOf(*state.types, storageType).kind);
	immutable storageDoir = creek.types.ensureDoirType(*state.types, storageType, state.typesBlock, *state.strings);
	immutable convertedTarget = creek.emit_state.emitConvert(state, sourceValue.doirName, sourceValue.typeId, target.typeId);
	immutable inStorage = creek.emit_state.emitConvert(state, convertedTarget, target.typeId, storageType);

	immutable ulong widthMask = target.bitWidth >= 64 ? ~0UL : ((1UL << target.bitWidth) - 1UL);
	immutable ulong shiftedMask = widthMask << target.bitOffset;
	immutable ulong clearMask = storageBits == 32 ? ((~shiftedMask) & 0xFFFF_FFFFUL) : (~shiftedMask);

	immutable maskConst = creek.emit_state.emitRuntimeInteger(state, storageType, widthMask, creek.emit_state.SignKind.positive);
	auto packed = creek.emit_state.emitBinaryCall(state, storageDoir, "std.bitwise_and", inStorage, maskConst);
	if (target.bitOffset > 0) {
		immutable shiftConst = creek.emit_state.emitRuntimeInteger(state, storageType, cast(ulong) target.bitOffset, creek.emit_state.SignKind.positive);
		packed = creek.emit_state.emitBinaryCall(state, storageDoir, "std.shift_left", packed, shiftConst);
	}
	immutable oldWord = creek.emit_state.emitUnaryCall(state, storageDoir, "std.pointers.load", target.doirName);
	immutable clearConst = creek.emit_state.emitRuntimeInteger(state, storageType, clearMask, creek.emit_state.SignKind.positive);
	immutable cleared = creek.emit_state.emitBinaryCall(state, storageDoir, "std.bitwise_and", oldWord, clearConst);
	immutable merged = creek.emit_state.emitBinaryCall(state, storageDoir, "std.bitwise_or", cleared, packed);
	immutable stored = creek.emit_state.emitBinaryCall(state, storageDoir, "std.pointers.store", target.doirName, merged);
	if (stored == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(convertedTarget, target.typeId, false, false, true);
}


// --- helpers -----------------------------------------------------------------

private bool isControlExprRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.blockExpression || rule == rules.ifExpression || rule == rules.selectionStatement
		|| rule == rules.loopExpression || rule == rules.iterationStatement || rule == rules.labeledExpression;
}

// bounded: `creek.emit_state.maxEmitDepth`, dispatching Creek control-flow expressions to `creek.emit_stmt`
private creek.emit_state.EmittedValue emitControlExpr(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, size_t depth) {
	const rules = &state.grammar.rules;
	if (rule == rules.blockExpression)
		return creek.emit_stmt.emitBlockExprValue(state, node, null, creek.types.invalidType, depth);
	if (rule == rules.ifExpression || rule == rules.selectionStatement) {
		const rawIf = creek.emit_types.cstTrimmedText(state, node);
		if (fp.string.startsWith(rawIf, "comptime") || fp.string.startsWith(rawIf, "_Comptime"))
			return creek.emit_comptime.emitComptimeExprValue(state, node, creek.types.invalidType, depth);
		return creek.emit_stmt.emitIfExprValue(state, node, creek.types.invalidType, depth);
	}
	if (rule == rules.labeledExpression)
		return creek.emit_stmt.emitLabeledExprValue(state, node, creek.types.invalidType, doir.core.strings.unnamed, depth);
	return creek.emit_stmt.emitLoopExprValue(state, node, null, creek.types.invalidType, doir.core.strings.unnamed, depth);
}

private bool isPrattBinaryOp(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.opMul || rule == rules.opDiv || rule == rules.opRem
		|| rule == rules.opAdd || rule == rules.opSub || rule == rules.opShl
		|| rule == rules.opShr || rule == rules.opLe || rule == rules.opGe
		|| rule == rules.opLt || rule == rules.opGt || rule == rules.opEq
		|| rule == rules.opNe || rule == rules.opBitAnd || rule == rules.opBitXor
		|| rule == rules.opBitOr || rule == rules.opLogAnd || rule == rules.opLogOr;
}

private creek.emit_state.EmittedValue emitIntegerNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	if (fp.string.endsWith(raw, "wb") || fp.string.endsWith(raw, "WB")) {
		cast(void) creek.emit_state.failEmit(state, "arbitrary-precision _BitInt literal suffixes are not yet supported");
		return creek.emit_state.EmittedValue.init;
	}
	const lit = creek.emit_types.parseIntegerLiteral(state, raw);
	if (lit.kind != creek.emit_types.ConstantKind.integer) return creek.emit_state.EmittedValue.init;
	immutable name = creek.emit_state.emitRuntimeInteger(state, lit.typeId, cast(ulong) lit.signedValue, creek.emit_state.SignKind.positive);
	return creek.emit_state.EmittedValue(name, lit.typeId, false, false, name != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitCharNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	const lit = creek.emit_types.parseCharLiteral(state, creek.emit_types.cstTrimmedText(state, node));
	if (lit.kind != creek.emit_types.ConstantKind.integer) return creek.emit_state.EmittedValue.init;
	immutable name = creek.emit_state.emitRuntimeInteger(state, lit.typeId, cast(ulong) lit.signedValue, creek.emit_state.SignKind.positive);
	return creek.emit_state.EmittedValue(name, lit.typeId, false, false, name != doir.core.strings.refused);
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
	immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	return emitNullPointer(state, voidPtr);
}

private creek.emit_state.EmittedValue emitNullPointer(ref creek.emit_state.EmitState state, creek.types.TypeId ptrType) {
	immutable doirPtr = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (doirPtr == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable compNull = creek.emit_state.freshName(state, "_cnp_");
	immutable nullCallee = doir.core.strings.intern(*state.strings, "std.pointers.null");
	immutable doir.core.strings.StringId[0] emptyArgs;
	if (doir.core.builders.pushCall(state.activeBlock, compNull, doirPtr, nullCallee, emptyArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (state.emitPureComptime)
		return creek.emit_state.EmittedValue(compNull, ptrType, false, false, true);
	immutable runNull = creek.emit_state.emitUnaryCall(state, doirPtr, "std.comptime_to_runtime", compNull);
	return creek.emit_state.EmittedValue(runNull, ptrType, false, false, runNull != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitStringNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	fp.string.String decoded;
	scope(exit) fp.string.free(decoded);
	if (!creek.emit_types.decodeAdjacentStrings(state, node, decoded)) return creek.emit_state.EmittedValue.init;
	immutable name = creek.emit_state.emitRuntimeString(state, fp.string.slice(decoded));
	immutable charPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_));
	return creek.emit_state.EmittedValue(name, charPtr, false, false, name != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitComptimeSymbolValue(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym, const(char)[] resolvedDoirName) {
	if (resolvedDoirName.length > 0) {
		immutable refId = doir.core.strings.intern(*state.strings, resolvedDoirName);
		if (state.emitPureComptime || creek.types.typeOf(*state.types, sym.typeId).kind == creek.types.TypeKind.doirType)
			return creek.emit_state.EmittedValue(refId, sym.typeId, false, false, true);
		immutable doirType = creek.emit_state.emitTypeName(state, sym.typeId);
		immutable runtimeVal = creek.emit_state.emitUnaryCall(state, doirType, "std.comptime_to_runtime", refId);
		return creek.emit_state.EmittedValue(runtimeVal, sym.typeId, false, false, runtimeVal != doir.core.strings.refused);
	}
	if (sym.hasFloatConstant) {
		immutable fName = creek.emit_state.emitRuntimeFloat(state, sym.typeId, sym.floatConstantValue);
		return creek.emit_state.EmittedValue(fName, sym.typeId, false, false, fName != doir.core.strings.refused);
	}
	immutable isNeg = !sym.isUnsignedConstant && sym.constantValue < 0;
	immutable magnitude = isNeg ? (0UL - cast(ulong) sym.constantValue) : cast(ulong) sym.constantValue;
	immutable valName = creek.emit_state.emitRuntimeInteger(state, sym.typeId, magnitude, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
	return creek.emit_state.EmittedValue(valName, sym.typeId, false, false, valName != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitIdentifierRef(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	const name = creek.emit_types.extractIdentifierText(state, node);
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
	if (sym.kind == creek.emit_state.SymbolKind.localSlot) {
		if (state.inComptimeExpr && creek.emit_state.lookupSymbolScopeDepth(state, name) < state.comptimeScopeFloor) {
			cast(void) creek.emit_state.failEmit(state, "cannot reference runtime variable inside `comptime`");
			return creek.emit_state.EmittedValue.init;
		}
		immutable slotId = doir.core.strings.intern(*state.strings, fp.string.slice(sym.doirName));
		return creek.emit_state.EmittedValue(slotId, sym.typeId, true, false, true, sym.isVolatile, sym.isAtomic);
	}
	if (sym.kind == creek.emit_state.SymbolKind.globalSlot || sym.kind == creek.emit_state.SymbolKind.externGlobal) {
		if (state.inComptimeExpr) {
			if (sym.hasConstexprValue)
				return emitComptimeSymbolValue(state, *sym, null);
			cast(void) creek.emit_state.failEmit(state, "cannot reference mutable runtime global inside `comptime`");
			return creek.emit_state.EmittedValue.init;
		}
		if (!creek.emit_state.materializeExternSymbol(state, *sym)) return creek.emit_state.EmittedValue.init;
		immutable ptrType = creek.types.makePointer(*state.types, sym.typeId);
		immutable ptrDoirType = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
		immutable refId = doir.core.strings.intern(*state.strings, resolvedDoirName);
		immutable runtimeAddr = creek.emit_state.emitUnaryCall(state, ptrDoirType, "std.comptime_to_runtime", refId);
		return creek.emit_state.EmittedValue(runtimeAddr, sym.typeId, true, false, runtimeAddr != doir.core.strings.refused, sym.isVolatile, sym.isAtomic);
	}
	if (!creek.emit_state.materializeExternSymbol(state, *sym)) return creek.emit_state.EmittedValue.init;
	immutable fnId = doir.core.strings.intern(*state.strings, resolvedDoirName);
	return creek.emit_state.EmittedValue(fnId, sym.typeId, false, false, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, primary expression dispatch
private creek.emit_state.EmittedValue emitPrimary(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	if (children.length == 0) return creek.emit_state.EmittedValue.init;
	if (parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == state.grammar.rules.stringLiteral)
		return emitStringNode(state, node);
	return emitExpression(state, children[0], depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, comma expression sequence
private creek.emit_state.EmittedValue emitCommaExpression(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) {
	creek.emit_state.EmittedValue last;
	foreach (child; children) {
		last = emitRvalue(state, child, depth);
		if (!last.valid) return creek.emit_state.EmittedValue.init;
	}
	return last;
}

// bounded: `creek.emit_state.maxEmitDepth`, postfix chain (calls, indexing, member access, ++/--)
private creek.emit_state.EmittedValue emitPostfix(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	if (children.length == 0) return creek.emit_state.EmittedValue.init;
	size_t suffixStart = 1;
	creek.emit_state.EmittedValue current;
	if (children.length >= 2 && creek.emit_types.cstTrimmedText(state, children[1]).length > 0 && creek.emit_types.cstTrimmedText(state, children[1])[0] == '(') {
		const builtinName = creek.emit_types.cstTrimmedText(state, children[0]);
		if (isBuiltinCallName(builtinName)) {
			current = emitBuiltinCall(state, builtinName, children[1], depth + 1);
			if (!current.valid) return current;
			suffixStart = 2;
		} else {
			immutable doirOutcome = creek.emit_interop.tryEmitDoirPassthroughCall(state, children[0], children[1], depth + 1, current);
			if (doirOutcome == creek.emit_interop.DoirInteropOutcome.matched)
				suffixStart = 2;
			else if (doirOutcome == creek.emit_interop.DoirInteropOutcome.failed)
				return creek.emit_state.EmittedValue.init;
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
			current = emitSubscript(state, current, suffix, depth + 1);
			++index;
		} else if (text[0] == '.' || fp.string.startsWith(text, "->")) {
			if (index + 1 < children.length) {
				const nextText = creek.emit_types.cstTrimmedText(state, children[index + 1]);
				if (nextText.length > 0 && nextText[0] == '(') {
					creek.emit_state.EmittedValue ufcsResult;
					immutable accessKind = text[0] == '-' ? creek.emit_ns.MemberAccessKind.arrow : creek.emit_ns.MemberAccessKind.dot;
					immutable outcome = creek.emit_ns.tryEmitUfcsCall(state, current, suffix, children[index + 1], accessKind, depth + 1, ufcsResult);
					if (outcome == creek.emit_ns.UfcsOutcome.matched) {
						current = ufcsResult;
						index += 2;
						continue;
					}
					if (outcome == creek.emit_ns.UfcsOutcome.failed)
						return creek.emit_state.EmittedValue.init;
				}
			}
			current = emitMemberAccess(state, current, suffix, text[0] == '-');
			++index;
		} else if (text == "++" || text == "--") {
			current = emitIncDec(state, current, text == "++", false);
			++index;
		} else {
			++index;
		}
		if (!current.valid) return current;
	}
	return current;
}

// bounded: `creek.emit_state.maxEmitDepth`, function call arguments
private creek.emit_state.EmittedValue emitCall(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue callee, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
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
		return creek.emit_comptime.emitParameterizedCall(state, calleeVal.doirName, fnTypeId, fp.dynarray.slice(argNodes), depth + 1);
	if (creek.types.typeOf(*state.types, fnTypeId).fnStage == creek.types.FunctionStage.alwaysComptime && !state.inComptimeExpr)
		return emitAlwaysComptimeCall(state, calleeVal.doirName, fnTypeId, fp.dynarray.slice(argNodes), depth + 1);

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds;
	scope(exit) fp.dynarray.free(argIds);
	foreach (index, argNode; fp.dynarray.slice(argNodes)) {
		immutable evaluated = emitRvalue(state, argNode, depth);
		if (!evaluated.valid) return creek.emit_state.EmittedValue.init;
		creek.types.TypeId targetType = evaluated.typeId;
		if (index < fixedCount)
			targetType = creek.types.typeOf(*state.types, fnTypeId).parameters[index];
		else if (isVariadic)
			targetType = creek.types.defaultArgumentPromotion(*state.types, evaluated.typeId);
		immutable converted = creek.emit_state.emitConvert(state, evaluated.doirName, evaluated.typeId, targetType);
		if (converted == doir.core.strings.refused || !fp.dynarray.pushBack(argIds, converted))
			return creek.emit_state.EmittedValue.init;
	}

	immutable isVoid = creek.types.typeOf(*state.types, returnType).kind == creek.types.TypeKind.void_;
	immutable resultName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_call_");
	immutable returnDoirType = isVoid
		? doir.core.strings.intern(*state.strings, "void")
		: creek.emit_state.emitTypeName(state, returnType);
	if (doir.core.builders.pushCall(state.activeBlock, resultName, returnDoirType, calleeVal.doirName, fp.dynarray.slice(argIds)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resultName, returnType, false, isVoid, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, calling a `comptime` function from runtime code
private creek.emit_state.EmittedValue emitAlwaysComptimeCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeName, creek.types.TypeId fnTypeId, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	immutable returnType = creek.types.typeOf(*state.types, fnTypeId).inner;
	immutable fixedCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).parameters);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds;
	scope(exit) fp.dynarray.free(argIds);
	foreach (index, argNode; argNodes) {
		immutable targetType = index < fixedCount
			? creek.types.typeOf(*state.types, fnTypeId).parameters[index]
			: creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		auto folded = creek.emit_types.evaluateComptimeOrFold(state, argNode, targetType, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind == creek.emit_types.ConstantKind.invalid) {
			cast(void) creek.emit_state.failEmit(state, "argument to `comptime` function must be known at compile time");
			return creek.emit_state.EmittedValue.init;
		}
		immutable savedPure = state.emitPureComptime;
		state.emitPureComptime = true;
		doir.core.strings.StringId argId = doir.core.strings.refused;
		if (folded.kind == creek.emit_types.ConstantKind.floating) {
			argId = creek.emit_state.emitRuntimeFloat(state, targetType, folded.floatValue, folded.rawFloatText);
		} else {
			immutable isNeg = creek.types.isSignedKind(creek.types.typeOf(*state.types, targetType).kind) && !folded.isUnsigned && folded.signedValue < 0;
			immutable magnitude = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
			argId = creek.emit_state.emitRuntimeInteger(state, targetType, magnitude, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
		}
		state.emitPureComptime = savedPure;
		if (argId == doir.core.strings.refused || !fp.dynarray.pushBack(argIds, argId))
			return creek.emit_state.EmittedValue.init;
	}
	immutable isVoid = creek.types.typeOf(*state.types, returnType).kind == creek.types.TypeKind.void_;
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
	immutable basePtr = toRvalue(state, base);
	if (!basePtr.valid || creek.types.typeOf(*state.types, basePtr.typeId).kind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "subscripted value is not a pointer or array");
		return creek.emit_state.EmittedValue.init;
	}
	immutable indexNode = creek.emit_types.findDirectChild(state, suffixNode, state.grammar.rules.expression);
	immutable indexVal = emitRvalue(state, indexNode, depth);
	if (!indexVal.valid) return creek.emit_state.EmittedValue.init;
	immutable ptrSizeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable scaledIndex = creek.emit_state.emitConvert(state, indexVal.doirName, indexVal.typeId, ptrSizeId);
	immutable ptrDoirType = creek.emit_state.emitTypeName(state, basePtr.typeId);
	immutable elemAddr = creek.emit_state.emitBinaryCall(state, ptrDoirType, "std.pointers.element_pointer", basePtr.doirName, scaledIndex);
	immutable elemType = creek.types.typeOf(*state.types, basePtr.typeId).inner;
	immutable quals = creek.types.typeOf(*state.types, basePtr.typeId).pointerQuals;
	immutable isVol = (cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	immutable isAtom = (cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	return creek.emit_state.EmittedValue(elemAddr, elemType, true, false, elemAddr != doir.core.strings.refused, isVol, isAtom);
}

private creek.emit_state.EmittedValue emitMemberAccess(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, ecrs.registry.EntityId suffixNode, bool isArrow) @trusted {
	creek.emit_state.EmittedValue base = receiver;
	creek.types.TypeId recordId = receiver.typeId;
	bool inheritedVolatile = receiver.isVolatile;
	if (isArrow) {
		base = toRvalue(state, receiver);
		if (!base.valid || creek.types.typeOf(*state.types, base.typeId).kind != creek.types.TypeKind.pointer) {
			cast(void) creek.emit_state.failEmit(state, "arrow operator requires a pointer to struct or union");
			return creek.emit_state.EmittedValue.init;
		}
		recordId = creek.types.typeOf(*state.types, base.typeId).inner;
		inheritedVolatile = (cast(ubyte) creek.types.typeOf(*state.types, base.typeId).pointerQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	} else if (!base.isLvalue) {
		if (creek.types.typeOf(*state.types, recordId).kind != creek.types.TypeKind.record) {
			cast(void) creek.emit_state.failEmit(state, "member access requires a struct or union");
			return creek.emit_state.EmittedValue.init;
		}
		if (base.isComptimeValue || state.emitPureComptime || state.inComptimeExpr || !state.inFunction)
			return emitComptimeMemberAccess(state, base, recordId, suffixNode);
		immutable recDoir = creek.types.ensureDoirType(*state.types, recordId, state.typesBlock, *state.strings);
		immutable ptrType = creek.types.makePointer(*state.types, recordId);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
		immutable tmpSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", recDoir);
		if (tmpSlot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", tmpSlot, base.doirName) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
		base = creek.emit_state.EmittedValue(tmpSlot, recordId, true, false, true);
	}
	immutable identNode = creek.emit_types.findDirectChild(state, suffixNode, state.grammar.rules.identifier);
	const fieldName = creek.emit_types.extractIdentifierText(state, identNode);
	immutable fieldIndex = creek.types.findField(*state.types, recordId, fieldName);
	if (fieldIndex == fp.pointer.notFound) {
		cast(void) creek.emit_state.failEmit(state, "struct or union has no such member field");
		return creek.emit_state.EmittedValue.init;
	}
	const fieldInfo = creek.types.typeOf(*state.types, recordId).fields[fieldIndex];
	if (fieldInfo.bitWidth > 0) {
		immutable backingIndex = fieldInfo.backingFieldIndex;
		immutable backingType = creek.types.typeOf(*state.types, recordId).fields[backingIndex].fieldType;
		immutable backingPtrType = creek.types.makePointer(*state.types, backingType);
		immutable backingPtrDoir = creek.types.ensureDoirType(*state.types, backingPtrType, state.typesBlock, *state.strings);
		immutable backingEntity = creek.emit_state.ensureFieldEntity(state, recordId, backingIndex);
		immutable backingAddr = creek.emit_state.emitBinaryCall(state, backingPtrDoir, "std.types.field_pointer", base.doirName, backingEntity);
		return creek.emit_state.EmittedValue(backingAddr, fieldInfo.fieldType, true, false, backingAddr != doir.core.strings.refused, inheritedVolatile, false, true, fieldInfo.bitOffset, fieldInfo.bitWidth, backingType);
	}
	immutable fieldType = fieldInfo.fieldType;
	immutable isErased = fieldInfo.erasedPointer;
	immutable fieldPtrType = creek.types.makePointer(*state.types, fieldType);
	immutable fieldPtrDoir = creek.types.ensureDoirType(*state.types, fieldPtrType, state.typesBlock, *state.strings);
	immutable fieldEntity = creek.emit_state.ensureFieldEntity(state, recordId, fieldIndex);
	if (isErased) {
		immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
		immutable voidPtrPtr = creek.types.makePointer(*state.types, voidPtr);
		immutable voidPtrPtrDoir = creek.types.ensureDoirType(*state.types, voidPtrPtr, state.typesBlock, *state.strings);
		immutable rawFieldAddr = creek.emit_state.emitBinaryCall(state, voidPtrPtrDoir, "std.types.field_pointer", base.doirName, fieldEntity);
		immutable typedAddr = creek.emit_state.emitUnaryCall(state, fieldPtrDoir, "std.reinterpret_bits", rawFieldAddr);
		return creek.emit_state.EmittedValue(typedAddr, fieldType, true, false, typedAddr != doir.core.strings.refused, inheritedVolatile);
	}
	immutable fieldAddr = creek.emit_state.emitBinaryCall(state, fieldPtrDoir, "std.types.field_pointer", base.doirName, fieldEntity);
	return creek.emit_state.EmittedValue(fieldAddr, fieldType, true, false, fieldAddr != doir.core.strings.refused, inheritedVolatile);
}

private creek.emit_state.EmittedValue emitComptimeMemberAccess(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, creek.types.TypeId recordId, ecrs.registry.EntityId suffixNode) @trusted {
	immutable identNode = creek.emit_types.findDirectChild(state, suffixNode, state.grammar.rules.identifier);
	const fieldName = creek.emit_types.extractIdentifierText(state, identNode);
	immutable fieldIndex = creek.types.findField(*state.types, recordId, fieldName);
	if (fieldIndex == fp.pointer.notFound) {
		cast(void) creek.emit_state.failEmit(state, "struct or union has no such member field");
		return creek.emit_state.EmittedValue.init;
	}
	immutable fieldType = creek.types.typeOf(*state.types, recordId).fields[fieldIndex].fieldType;
	immutable fieldKind = creek.types.typeOf(*state.types, fieldType).kind;
	immutable fieldDoir = creek.types.ensureDoirType(*state.types, fieldType, state.typesBlock, *state.strings);
	immutable fieldEntity = creek.emit_state.ensureFieldEntity(state, recordId, fieldIndex);
	immutable extracted = creek.emit_state.emitBinaryCall(state, fieldDoir, "std.meta.field_of", base.doirName, fieldEntity);
	if (extracted == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	if (base.isComptimeValue && state.inFunction && !state.emitPureComptime && !state.inComptimeExpr
		&& (creek.types.isIntegerKind(fieldKind) || creek.types.isFloatKind(fieldKind) || fieldKind == creek.types.TypeKind.pointer)) {
		immutable crossed = creek.emit_state.emitUnaryCall(state, fieldDoir, "std.comptime_to_runtime", extracted);
		return creek.emit_state.EmittedValue(crossed, fieldType, false, false, crossed != doir.core.strings.refused);
	}
	auto result = creek.emit_state.EmittedValue(extracted, fieldType, false, false, true);
	result.isComptimeValue = base.isComptimeValue || fieldKind == creek.types.TypeKind.record;
	return result;
}

private creek.emit_state.EmittedValue emitIncDec(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target, bool isIncrement, bool isPrefix) {
	if (!target.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "increment/decrement requires a modifiable lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	immutable doirType = creek.types.ensureDoirType(*state.types, target.typeId, state.typesBlock, *state.strings);
	immutable kind = creek.types.typeOf(*state.types, target.typeId).kind;
	if (target.isAtomic && creek.types.isIntegerKind(kind)) {
		immutable one = creek.emit_state.emitRuntimeInteger(state, target.typeId, 1UL, creek.emit_state.SignKind.positive);
		immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
		const fetchOp = isIncrement ? "std.atomics.fetch_add" : "std.atomics.fetch_subtract";
		immutable oldAtomic = creek.emit_state.emitTernaryCall(state, doirType, fetchOp, target.doirName, one, orderId);
		if (!isPrefix) return creek.emit_state.EmittedValue(oldAtomic, target.typeId, false, false, oldAtomic != doir.core.strings.refused);
		immutable nextAtomic = creek.emit_state.emitBinaryCall(state, doirType, isIncrement ? "std.integer.add" : "std.integer.subtract", oldAtomic, one);
		return creek.emit_state.EmittedValue(nextAtomic, target.typeId, false, false, nextAtomic != doir.core.strings.refused);
	}
	immutable oldVal = toRvalue(state, target);
	if (!oldVal.valid) return oldVal;
	doir.core.strings.StringId nextVal = doir.core.strings.refused;
	if (kind == creek.types.TypeKind.pointer) {
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable delta = creek.emit_state.emitRuntimeInteger(state, u64Id, 1UL, isIncrement ? creek.emit_state.SignKind.positive : creek.emit_state.SignKind.negative);
		nextVal = creek.emit_state.emitBinaryCall(state, doirType, "std.pointers.element_pointer", oldVal.doirName, delta);
	} else {
		immutable one = creek.emit_state.emitRuntimeInteger(state, target.typeId, 1UL, creek.emit_state.SignKind.positive);
		const callee = isIncrement ? "std.integer.add" : "std.integer.subtract";
		nextVal = creek.emit_state.emitBinaryCall(state, doirType, callee, oldVal.doirName, one);
	}
	if (target.isBitfield) {
		immutable packed = emitBitfieldStore(state, target, creek.emit_state.EmittedValue(nextVal, target.typeId, false, false, true));
		if (!packed.valid) return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(isPrefix ? nextVal : oldVal.doirName, target.typeId, false, false, true);
	}
	const storeCallee = target.isVolatile ? "std.pointers.store_volatile" : "std.pointers.store";
	immutable stored = creek.emit_state.emitBinaryCall(state, doirType, storeCallee, target.doirName, nextVal);
	if (stored == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(isPrefix ? nextVal : oldVal.doirName, target.typeId, false, false, true);
}

// bounded: `creek.emit_state.maxEmitDepth`, unary operators, sizeof, alignof
private creek.emit_state.EmittedValue emitUnary(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	const rawText = creek.emit_types.cstTrimmedText(state, node);
	if ((fp.string.startsWith(rawText, "comptime") || fp.string.startsWith(rawText, "_Comptime")) && children.length > 0)
		return creek.emit_comptime.emitComptimeExprValue(state, children[$ - 1], creek.types.invalidType, depth + 1);
	if (fp.string.startsWith(rawText, "__extension__") && children.length > 0)
		return emitExpression(state, children[$ - 1], depth);
	if (fp.string.startsWith(rawText, "sizeof") || fp.string.startsWith(rawText, "alignof") || fp.string.startsWith(rawText, "_Alignof") || fp.string.startsWith(rawText, "__alignof"))
		return emitSizeofOrAlignof(state, children, !fp.string.startsWith(rawText, "sizeof"), depth);
	if (fp.string.startsWith(rawText, "++") || fp.string.startsWith(rawText, "--")) {
		immutable target = emitExpression(state, children[$ - 1], depth);
		return target.valid ? emitIncDec(state, target, rawText[0] == '+', true) : target;
	}
	if (children.length == 2 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == state.grammar.rules.unaryOperator) {
		const opText = creek.emit_types.cstTrimmedText(state, children[0]);
		return applyUnaryOperator(state, opText, children[1], depth);
	}
	if (children.length == 1) return emitExpression(state, children[0], depth);
	return creek.emit_state.EmittedValue.init;
}

// bounded: `creek.emit_state.maxEmitDepth`, unary operator lowering
private creek.emit_state.EmittedValue applyUnaryOperator(ref creek.emit_state.EmitState state, const(char)[] opText, ecrs.registry.EntityId operandNode, size_t depth) {
	if (opText == "&") {
		immutable lval = emitExpression(state, operandNode, depth);
		if (lval.valid && !lval.isLvalue && creek.types.typeOf(*state.types, lval.typeId).kind == creek.types.TypeKind.function_)
			return creek.emit_state.emitFunctionAddress(state, lval.doirName, lval.typeId);
		if (!lval.valid || !lval.isLvalue) {
			cast(void) creek.emit_state.failEmit(state, "address-of requires an addressable lvalue");
			return creek.emit_state.EmittedValue.init;
		}
		return creek.emit_state.EmittedValue(lval.doirName, creek.types.makePointer(*state.types, lval.typeId, lvalueQualifiers(lval)), false, false, true);
	}
	if (opText == "*") {
		immutable ptrVal = emitRvalue(state, operandNode, depth);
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
		return creek.emit_state.EmittedValue(ptrVal.doirName, innerType, true, false, true, isVol, isAtom);
	}
	immutable operand = emitRvalue(state, operandNode, depth);
	if (!operand.valid) return operand;
	if (opText == "!") {
		immutable flag = creek.emit_state.emitToU1(state, operand.doirName, operand.typeId);
		immutable inverted = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", flag);
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable asInt = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_int"), "creek.ops.bool_to_int", inverted);
		return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
	}
	immutable opKind = creek.types.typeOf(*state.types, operand.typeId).kind;
	if (opKind == creek.types.TypeKind.typeParam) {
		if (opText == "+") return operand;
		immutable polyDoir = creek.emit_state.emitTypeName(state, operand.typeId);
		const polyOp = opText == "~" ? "creek.ops.poly_bit_not" : "creek.ops.poly_neg";
		immutable polyOut = creek.emit_state.emitUnaryCall(state, polyDoir, polyOp, operand.doirName);
		return creek.emit_state.EmittedValue(polyOut, operand.typeId, false, false, polyOut != doir.core.strings.refused);
	}
	if (creek.types.isComplexKind(opKind)) {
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
	immutable promotedType = creek.types.isIntegerKind(creek.types.typeOf(*state.types, operand.typeId).kind)
		? creek.types.integerPromote(*state.types, operand.typeId)
		: operand.typeId;
	immutable promoted = creek.emit_state.emitConvert(state, operand.doirName, operand.typeId, promotedType);
	if (opText == "+") return creek.emit_state.EmittedValue(promoted, promotedType, false, false, promoted != doir.core.strings.refused);
	immutable doirType = creek.types.ensureDoirType(*state.types, promotedType, state.typesBlock, *state.strings);
	const callee = opText == "~"
		? "std.bitwise_not"
		: (creek.types.isFloatKind(creek.types.typeOf(*state.types, promotedType).kind) ? "std.float.negate" : "std.integer.negate");
	immutable outcome = creek.emit_state.emitUnaryCall(state, doirType, callee, promoted);
	return creek.emit_state.EmittedValue(outcome, promotedType, false, false, outcome != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, sizeof and alignof comptime lowering
private creek.emit_state.EmittedValue emitSizeofOrAlignof(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, bool isAlignof, size_t depth) @trusted {
	creek.types.TypeId targetType = creek.types.invalidType;
	foreach (child; children) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == state.grammar.rules.typeName) {
			targetType = creek.emit_types.resolveTypeName(state, child, depth);
			break;
		}
	}
	if (targetType == creek.types.invalidType && children.length > 0) {
		const ident = creek.emit_types.extractIdentifierText(state, children[$ - 1]);
		const sym = creek.emit_state.lookupSymbol(state, ident);
		if (sym !is null && !isAlignof && sym.isVla && sym.vlaSizeName != doir.core.strings.unnamed) {
			immutable sizeTypeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
			return creek.emit_state.EmittedValue(sym.vlaSizeName, sizeTypeId, false, false, true);
		}
		targetType = creek.emit_types.inferExpressionType(state, children[$ - 1], depth + 1);
	}
	if (targetType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "cannot determine type for sizeof/alignof");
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
					const opText = creek.emit_types.cstTrimmedText(state, innerChildren[0]);
					immutable leftVal = toRvalue(state, emitIdentifierRef(state, typeNode));
					immutable rightVal = emitRvalue(state, innerChildren[1], depth);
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
	immutable operand = emitRvalue(state, operandNode, depth);
	if (!operand.valid) return operand;
	if (creek.types.typeOf(*state.types, targetType).kind == creek.types.TypeKind.void_)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, targetType, false, true, true);
	immutable converted = creek.emit_state.emitConvert(state, operand.doirName, operand.typeId, targetType);
	return creek.emit_state.EmittedValue(converted, targetType, false, false, converted != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, Pratt binary operator dispatch
private creek.emit_state.EmittedValue emitBinary(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId leftNode, ecrs.registry.EntityId rightNode, size_t depth) {
	if (rule == state.grammar.rules.opLogAnd || rule == state.grammar.rules.opLogOr)
		return emitShortCircuitLogical(state, rule == state.grammar.rules.opLogAnd, leftNode, rightNode, depth);
	immutable leftVal = emitRvalue(state, leftNode, depth);
	if (!leftVal.valid) return leftVal;
	immutable rightVal = emitRvalue(state, rightNode, depth);
	if (!rightVal.valid) return rightVal;
	return emitBinaryValues(state, rule, leftVal, rightVal);
}

private creek.emit_state.EmittedValue emitBinaryValues(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	const rules = &state.grammar.rules;
	immutable leftKind = creek.types.typeOf(*state.types, leftVal.typeId).kind;
	immutable rightKind = creek.types.typeOf(*state.types, rightVal.typeId).kind;

	if (leftKind == creek.types.TypeKind.pointer || rightKind == creek.types.TypeKind.pointer) {
		if (rule == rules.opAdd || rule == rules.opSub)
			return emitPointerArithmetic(state, rule == rules.opAdd, leftVal, rightVal);
	}
	if (rule == rules.opEq || rule == rules.opNe || rule == rules.opLt || rule == rules.opLe || rule == rules.opGt || rule == rules.opGe)
		return emitComparison(state, rule, leftVal, rightVal);
	if (leftKind == creek.types.TypeKind.typeParam || rightKind == creek.types.TypeKind.typeParam)
		return emitPolyBinary(state, rule, leftVal, rightVal);

	immutable commonType = creek.types.usualArithmeticType(*state.types, leftVal.typeId, rightVal.typeId);
	immutable leftConverted = creek.emit_state.emitConvert(state, leftVal.doirName, leftVal.typeId, commonType);
	immutable rightConverted = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, commonType);
	immutable doirType = creek.types.ensureDoirType(*state.types, commonType, state.typesBlock, *state.strings);
	immutable commonKind = creek.types.typeOf(*state.types, commonType).kind;
	if (creek.types.isComplexKind(commonKind)) {
		const(char)[] complexOp;
		if (rule == rules.opAdd) complexOp = "add";
		else if (rule == rules.opSub) complexOp = "sub";
		else if (rule == rules.opMul) complexOp = "mul";
		else if (rule == rules.opDiv) complexOp = "div";
		else return creek.emit_state.EmittedValue.init;
		immutable outcome = creek.emit_state.emitBinaryCall(state, doirType, creek.emit_state.complexOpName(commonKind, complexOp), leftConverted, rightConverted);
		return creek.emit_state.EmittedValue(outcome, commonType, false, false, outcome != doir.core.strings.refused);
	}
	immutable isFloat = creek.types.isFloatKind(commonKind);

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
	if (!isAdd && leftIsPtr && rightIsPtr) {
		immutable diffType = creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
		immutable diffDoir = doir.core.strings.intern(*state.strings, "creek.types.c_ptrdiff");
		immutable rightConverted = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, leftVal.typeId);
		immutable diff = creek.emit_state.emitBinaryCall(state, diffDoir, "std.pointers.difference", leftVal.doirName, rightConverted);
		return creek.emit_state.EmittedValue(diff, diffType, false, false, diff != doir.core.strings.refused);
	}
	immutable ptrVal = leftIsPtr ? leftVal : rightVal;
	immutable intVal = leftIsPtr ? rightVal : leftVal;
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	auto offset = creek.emit_state.emitConvert(state, intVal.doirName, intVal.typeId, u64Id);
	if (!isAdd) offset = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_ulong"), "std.integer.negate", offset);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrVal.typeId, state.typesBlock, *state.strings);
	immutable shifted = creek.emit_state.emitBinaryCall(state, ptrDoir, "std.pointers.element_pointer", ptrVal.doirName, offset);
	return creek.emit_state.EmittedValue(shifted, ptrVal.typeId, false, false, shifted != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitComparison(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, const creek.emit_state.EmittedValue leftVal, const creek.emit_state.EmittedValue rightVal) {
	const rules = &state.grammar.rules;
	immutable leftKind = creek.types.typeOf(*state.types, leftVal.typeId).kind;
	immutable rightKind = creek.types.typeOf(*state.types, rightVal.typeId).kind;
	if (leftKind == creek.types.TypeKind.typeParam || rightKind == creek.types.TypeKind.typeParam) {
		immutable polyType = leftKind == creek.types.TypeKind.typeParam ? leftVal.typeId : rightVal.typeId;
		immutable leftConv = creek.emit_state.emitConvert(state, leftVal.doirName, leftVal.typeId, polyType);
		immutable rightConv = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, polyType);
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
	immutable leftIsPtr = leftKind == creek.types.TypeKind.pointer;
	immutable rightIsPtr = rightKind == creek.types.TypeKind.pointer;
	creek.types.TypeId commonType = leftIsPtr ? leftVal.typeId : (rightIsPtr ? rightVal.typeId : creek.types.usualArithmeticType(*state.types, leftVal.typeId, rightVal.typeId));
	immutable leftConverted = creek.emit_state.emitConvert(state, leftVal.doirName, leftVal.typeId, commonType);
	immutable rightConverted = creek.emit_state.emitConvert(state, rightVal.doirName, rightVal.typeId, commonType);
	immutable commonKind = creek.types.typeOf(*state.types, commonType).kind;
	if (creek.types.isComplexKind(commonKind))
		return emitComplexComparison(state, rule == rules.opEq, commonType, leftConverted, rightConverted);
	immutable isFloat = creek.types.isFloatKind(commonKind);

	const(char)[] callee;
	if (rule == rules.opEq) callee = isFloat ? "std.float.is_equal" : "std.integer.is_equal";
	else if (rule == rules.opNe) callee = isFloat ? "std.float.is_not_equal" : "std.integer.is_not_equal";
	else if (rule == rules.opLt) callee = isFloat ? "std.float.is_less" : "std.integer.is_less";
	else if (rule == rules.opLe) callee = isFloat ? "std.float.is_less_equal" : "std.integer.is_less_equal";
	else if (rule == rules.opGt) callee = isFloat ? "std.float.is_greater" : "std.integer.is_greater";
	else callee = isFloat ? "std.float.is_greater_equal" : "std.integer.is_greater_equal";

	immutable flag = creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), callee, leftConverted, rightConverted);
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	const widenOp = state.emitPureComptime ? "std.numbers.widen" : "creek.ops.bool_to_int";
	immutable asInt = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_int"), widenOp, flag);
	return creek.emit_state.EmittedValue(asInt, intId, false, false, asInt != doir.core.strings.refused);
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
	immutable leftFlag = creek.emit_state.emitToU1(state, leftVal.doirName, leftVal.typeId);
	immutable shortVal = creek.emit_state.emitRuntimeInteger(state, intId, isAnd ? 0UL : 1UL, creek.emit_state.SignKind.positive);
	cast(void) creek.emit_state.emitBinaryCall(state, intDoir, "std.pointers.store", slot, shortVal);

	immutable jumpCond = isAnd
		? creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", leftFlag)
		: leftFlag;
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", jumpCond, endLabel);

	immutable rightVal = emitRvalue(state, rightNode, depth);
	if (!rightVal.valid) return creek.emit_state.EmittedValue.init;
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
	immutable condVal = emitRvalue(state, condNode, depth);
	if (!condVal.valid) return creek.emit_state.EmittedValue.init;
	immutable condFlag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	immutable notCond = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", condFlag);
	immutable elseLabel = creek.emit_state.freshName(state, "_tern_else_");
	immutable endLabel = creek.emit_state.freshName(state, "_tern_end_");

	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable resPtrId = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.long_));
	immutable i64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_long");
	immutable resPtrDoir = creek.types.ensureDoirType(*state.types, resPtrId, state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, resPtrDoir, "std.stack.allocate", i64Doir);

	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", notCond, elseLabel);
	immutable thenVal = emitRvalue(state, thenNode, depth);
	if (!thenVal.valid) return creek.emit_state.EmittedValue.init;
	immutable resultType = thenVal.isVoid ? intId : thenVal.typeId;
	if (!thenVal.isVoid) {
		immutable packedThen = creek.emit_state.emitConvert(state, thenVal.doirName, thenVal.typeId, creek.types.builtinType(*state.types, creek.types.TypeKind.long_));
		cast(void) creek.emit_state.emitBinaryCall(state, i64Doir, "std.pointers.store", slot, packedThen);
	}
	cast(void) creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to", endLabel);

	immutable labelType = doir.core.strings.intern(*state.strings, "std.label");
	immutable placeLabel = doir.core.strings.intern(*state.strings, "std.place_label");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) doir.core.builders.pushCall(state.activeBlock, elseLabel, labelType, placeLabel, emptyArgs[]);
	immutable elseVal = emitRvalue(state, elseNode, depth);
	if (!elseVal.valid) return creek.emit_state.EmittedValue.init;
	if (!elseVal.isVoid) {
		immutable alignedElse = creek.emit_state.emitConvert(state, elseVal.doirName, elseVal.typeId, resultType);
		immutable packedElse = creek.emit_state.emitConvert(state, alignedElse, resultType, creek.types.builtinType(*state.types, creek.types.TypeKind.long_));
		cast(void) creek.emit_state.emitBinaryCall(state, i64Doir, "std.pointers.store", slot, packedElse);
	}
	cast(void) doir.core.builders.pushCall(state.activeBlock, endLabel, labelType, placeLabel, emptyArgs[]);
	if (thenVal.isVoid) return creek.emit_state.EmittedValue(doir.core.strings.unnamed, thenVal.typeId, false, true, true);
	immutable rawLoaded = creek.emit_state.emitUnaryCall(state, i64Doir, "std.pointers.load", slot);
	immutable finalVal = creek.emit_state.emitConvert(state, rawLoaded, creek.types.builtinType(*state.types, creek.types.TypeKind.long_), resultType);
	return creek.emit_state.EmittedValue(finalVal, resultType, false, false, finalVal != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, plain and compound assignments
private creek.emit_state.EmittedValue emitAssignment(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lhsNode, ecrs.registry.EntityId opNode, ecrs.registry.EntityId rhsNode, size_t depth) {
	immutable leftTarget = emitExpression(state, lhsNode, depth);
	if (!leftTarget.valid || !leftTarget.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "assignment left-hand side is not an lvalue");
		return creek.emit_state.EmittedValue.init;
	}
	immutable rightSource = emitRvalue(state, rhsNode, depth);
	if (!rightSource.valid) return rightSource;
	const opText = creek.emit_types.cstTrimmedText(state, opNode);
	if (leftTarget.isAtomic && opText != "=" && creek.types.isIntegerKind(creek.types.typeOf(*state.types, leftTarget.typeId).kind)) {
		const fetchOp = atomicCompoundFetchOp(opText);
		if (fetchOp.length > 0) {
			immutable rhsConv = creek.emit_state.emitConvert(state, rightSource.doirName, rightSource.typeId, leftTarget.typeId);
			immutable destDoir = creek.types.ensureDoirType(*state.types, leftTarget.typeId, state.typesBlock, *state.strings);
			immutable orderId = doir.core.strings.intern(*state.strings, "std.atomics.sequentially_consistent");
			immutable oldVal = creek.emit_state.emitTernaryCall(state, destDoir, fetchOp, leftTarget.doirName, rhsConv, orderId);
			return emitBinaryValues(state, compoundOpRule(state.grammar.rules, opText), creek.emit_state.EmittedValue(oldVal, leftTarget.typeId, false, false, oldVal != doir.core.strings.refused), creek.emit_state.EmittedValue(rhsConv, leftTarget.typeId, false, false, true));
		}
	}
	creek.emit_state.EmittedValue valueToStore = rightSource;
	if (opText != "=") {
		immutable currentVal = toRvalue(state, leftTarget);
		immutable binRule = compoundOpRule(state.grammar.rules, opText);
		valueToStore = emitBinaryValues(state, binRule, currentVal, rightSource);
		if (!valueToStore.valid) return valueToStore;
	}
	if (leftTarget.isBitfield) return emitBitfieldStore(state, leftTarget, valueToStore);
	immutable converted = creek.emit_state.emitConvert(state, valueToStore.doirName, valueToStore.typeId, leftTarget.typeId);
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

private creek.types.PointerQualifiers lvalueQualifiers(const creek.emit_state.EmittedValue value) @safe {
	ubyte bits = 0;
	if (value.isVolatile) bits |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
	if (value.isAtomic) bits |= cast(ubyte) creek.types.PointerQualifiers.atomic_;
	return cast(creek.types.PointerQualifiers) bits;
}

private creek.emit_state.EmittedValue emitBitfieldLoad(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue target) {
	immutable storageType = target.bitfieldStorageType;
	immutable storageBits = creek.types.scalarBits(creek.types.typeOf(*state.types, storageType).kind);
	immutable storageDoir = creek.types.ensureDoirType(*state.types, storageType, state.typesBlock, *state.strings);
	immutable rawWord = creek.emit_state.emitUnaryCall(state, storageDoir, "std.pointers.load", target.doirName);
	if (creek.types.isSignedKind(creek.types.typeOf(*state.types, target.typeId).kind)) {
		immutable signedStorage = creek.types.builtinType(*state.types, storageBits == 64 ? creek.types.TypeKind.long_ : creek.types.TypeKind.int_);
		immutable signedDoir = creek.types.ensureDoirType(*state.types, signedStorage, state.typesBlock, *state.strings);
		auto word = creek.emit_state.emitUnaryCall(state, signedDoir, "std.reinterpret_bits", rawWord);
		immutable leftShift = storageBits - (target.bitOffset + target.bitWidth);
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
		return creek.emit_state.EmittedValue(converted, target.typeId, false, false, converted != doir.core.strings.refused);
	}
	doir.core.strings.StringId word = rawWord;
	if (target.bitOffset > 0) {
		immutable shiftR = creek.emit_state.emitRuntimeInteger(state, storageType, cast(ulong) target.bitOffset, creek.emit_state.SignKind.positive);
		word = creek.emit_state.emitBinaryCall(state, storageDoir, "std.shift_right", word, shiftR);
	}
	if (target.bitWidth < storageBits) {
		immutable ulong mask = (1UL << target.bitWidth) - 1UL;
		immutable maskConst = creek.emit_state.emitRuntimeInteger(state, storageType, mask, creek.emit_state.SignKind.positive);
		word = creek.emit_state.emitBinaryCall(state, storageDoir, "std.bitwise_and", word, maskConst);
	}
	immutable converted = creek.emit_state.emitConvert(state, word, storageType, target.typeId);
	return creek.emit_state.EmittedValue(converted, target.typeId, false, false, converted != doir.core.strings.refused);
}

private creek.emit_state.EmittedValue emitComplexComparison(ref creek.emit_state.EmitState state, bool isEqual, creek.types.TypeId complexType, doir.core.strings.StringId leftName, doir.core.strings.StringId rightName) {
	immutable kind = creek.types.typeOf(*state.types, complexType).kind;
	immutable elemType = creek.types.complexElementType(*state.types, complexType);
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.numbers.u1");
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

private bool isBuiltinCallName(const(char)[] name) @safe {
	return name == "__builtin_va_start" || name == "__builtin_va_end" || name == "__builtin_va_copy"
		|| name == "__builtin_va_arg" || name == "__builtin_complex"
		|| name == "creal" || name == "cimag" || name == "crealf" || name == "cimagf"
		|| name == "creall" || name == "cimagl"
		|| name == "creek::loop_size" || name == "::creek::loop_size"
		|| name == "creek::free_loop_result" || name == "::creek::free_loop_result"
		|| name == "creek::expect" || name == "::creek::expect"
		|| name == "creek::expect_equal" || name == "::creek::expect_equal"
		|| fp.string.startsWith(name, "__creek_atomic_");
}

// bounded: `creek.emit_state.maxEmitDepth`, compiler builtin calls (`va_*`, `_Complex`, `<stdatomic.h>`, `creek::loop_*`, `creek::expect*`)
private creek.emit_state.EmittedValue emitBuiltinCall(ref creek.emit_state.EmitState state, const(char)[] name, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	if (name == "creek::expect" || name == "::creek::expect" || name == "creek::expect_equal" || name == "::creek::expect_equal")
		return creek.emit_interop.emitCreekExpectCall(state, name, suffixNode, depth);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectCallArguments(state, suffixNode, argNodes);
	const arguments = fp.dynarray.slice(argNodes);
	if (name == "creek::loop_size" || name == "::creek::loop_size" || name == "creek::free_loop_result" || name == "::creek::free_loop_result")
		return emitLoopResultBuiltin(state, name, arguments, depth);
	if (fp.string.startsWith(name, "__builtin_va_"))
		return emitVariadicBuiltin(state, name, arguments, depth);
	if (name == "__builtin_complex" || fp.string.startsWith(name, "creal") || fp.string.startsWith(name, "cimag"))
		return emitComplexBuiltin(state, name, arguments, depth);
	return emitAtomicBuiltin(state, name, arguments, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, `creek::loop_size` and `creek::free_loop_result`
private creek.emit_state.EmittedValue emitLoopResultBuiltin(ref creek.emit_state.EmitState state, const(char)[] name, const(ecrs.registry.EntityId)[] arguments, size_t depth) {
	if (arguments.length != 1) {
		cast(void) creek.emit_state.failEmit(state, "`creek::loop_size` / `creek::free_loop_result` expects exactly one pointer argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable ptrVal = emitRvalue(state, arguments[0], depth);
	if (!ptrVal.valid) return creek.emit_state.EmittedValue.init;
	if (creek.types.typeOf(*state.types, ptrVal.typeId).kind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "`creek::loop_size` / `creek::free_loop_result` requires a pointer from a value-collecting loop");
		return creek.emit_state.EmittedValue.init;
	}
	if (fp.string.endsWith(name, "loop_size")) {
		immutable sizeTypeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable sizeDoir = doir.core.strings.intern(*state.strings, "std.pointer_sized");
		immutable countName = creek.emit_state.emitUnaryCall(state, sizeDoir, "std.loop_size", ptrVal.doirName);
		return creek.emit_state.EmittedValue(countName, sizeTypeId, false, false, countName != doir.core.strings.refused);
	}
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable callee = doir.core.strings.intern(*state.strings, "std.free_loop_result");
	immutable doir.core.strings.StringId[1] callArgs = [ptrVal.doirName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, callee, callArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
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
	immutable extracted = creek.emit_state.emitBinaryCall(state, targetDoir, "std.variadic.arg", apVal.doirName, targetDoir);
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
		immutable desConv = creek.emit_state.emitConvert(state, desVal.doirName, desVal.typeId, elemType);
		immutable succOrd = atomicOrderName(state, arguments[3], depth);
		immutable failOrd = atomicOrderName(state, arguments[4], depth);
		immutable flagName = creek.emit_state.freshName(state, "_cas_");
		immutable u1Doir = doir.core.strings.intern(*state.strings, "std.numbers.u1");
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
	immutable argConv = creek.emit_state.emitConvert(state, argVal.doirName, argVal.typeId, elemType);
	immutable orderId = atomicOrderName(state, arguments[2], depth);
	const doirOp = atomicBuiltinDoirOp(name);
	immutable outcome = creek.emit_state.emitTernaryCall(state, elemDoir, doirOp, ptrVal.doirName, argConv, orderId);
	if (name == "__creek_atomic_store")
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, outcome != doir.core.strings.refused);
	return creek.emit_state.EmittedValue(outcome, elemType, false, false, outcome != doir.core.strings.refused);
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
