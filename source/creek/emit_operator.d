/// Creek C++ operator overloading and `[[creek::lvalue]]` dispatch (`CK-Operator`).
module creek.emit_operator;

static import creek.driver;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_overload;
static import creek.emit_slice;
static import creek.emit_state;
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


// --- public types ------------------------------------------------------------

/// Result status returned by `tryEmit*Operator` dispatch helpers (`CK-Operator`, `CK-OpDot`).
enum OperatorOutcome : ubyte {
	notApplicable, /// No user-defined operator applies; caller falls back to built-in C semantics.
	matched, /// User-defined operator matched and emitted into `resultOut`.
	failed, /// Operator matched or failed semantic validation and recorded an error in `state`.
}

/// Prefix vs postfix position for `++` and `--` operator dispatch.
enum IncDecPosition : ubyte {
	prefix, /// `++x` / `--x` (1-parameter `operator++(self)`).
	postfix, /// `x++` / `x--` (2-parameter `operator++(self, int)` with dummy `0`).
}

/// Context controlling conversion operator dispatch (user-defined `operator TargetType` is explicit-cast only).
enum ConversionContext : ubyte {
	implicit_, /// Implicit conversion (assignment, init, argument, return); never invokes user-defined `operator TargetType`.
	explicitCast, /// Explicit cast `(TargetType)x`; invokes `operator TargetType`.
	contextualBool, /// Contextual truthiness (`if (x)`, `while (x)`, `!x`, `x ? a : b`); never invokes implicit user-defined conversion.
}


// --- operator name canonicalization ------------------------------------------

/// Returns true when `name` is a canonical Creek operator symbol name (`operator+`, `operator[]`, `operator@conv`, etc.).
///
/// Params:
///   name = Candidate symbol identifier.
///
/// Returns: True when `name` encodes an overloaded operator.
///
/// Examples:
/// ---
/// assert(isOperatorName("operator+"));
/// assert(isOperatorName("operator@conv"));
/// assert(!isOperatorName("operator"));
/// assert(!isOperatorName("add"));
/// ---
bool isOperatorName(const(char)[] name) @safe {
	return fp.string.startsWith(name, "operator") && name.length > 8;
}

private struct OpLeafEntry {
	string symbol;
	string leaf;
}

private immutable OpLeafEntry[41] opLeafTable = [
	OpLeafEntry("+", "_ck_op_pl"), OpLeafEntry("-", "_ck_op_mi"), OpLeafEntry("*", "_ck_op_ml"),
	OpLeafEntry("/", "_ck_op_dv"), OpLeafEntry("%", "_ck_op_rm"), OpLeafEntry("^", "_ck_op_eo"),
	OpLeafEntry("&", "_ck_op_an"), OpLeafEntry("|", "_ck_op_or"), OpLeafEntry("~", "_ck_op_co"),
	OpLeafEntry("!", "_ck_op_nt"), OpLeafEntry("=", "_ck_op_aS"), OpLeafEntry("<", "_ck_op_lt"),
	OpLeafEntry(">", "_ck_op_gt"), OpLeafEntry("+=", "_ck_op_pL"), OpLeafEntry("-=", "_ck_op_mI"),
	OpLeafEntry("*=", "_ck_op_mL"), OpLeafEntry("/=", "_ck_op_dV"), OpLeafEntry("%=", "_ck_op_rM"),
	OpLeafEntry("^=", "_ck_op_eO"), OpLeafEntry("&=", "_ck_op_aN"), OpLeafEntry("|=", "_ck_op_oR"),
	OpLeafEntry("<<", "_ck_op_ls"), OpLeafEntry(">>", "_ck_op_rs"), OpLeafEntry("<<=", "_ck_op_lS"),
	OpLeafEntry(">>=", "_ck_op_rS"), OpLeafEntry("==", "_ck_op_eq"), OpLeafEntry("!=", "_ck_op_ne"),
	OpLeafEntry("<=", "_ck_op_le"), OpLeafEntry(">=", "_ck_op_ge"), OpLeafEntry("<=>", "_ck_op_ss"),
	OpLeafEntry("++", "_ck_op_pp"), OpLeafEntry("--", "_ck_op_mm"), OpLeafEntry("->", "_ck_op_pt"),
	OpLeafEntry("()", "_ck_op_cl"), OpLeafEntry("[]", "_ck_op_ix"), OpLeafEntry("[]=", "_ck_op_ix_eq"),
	OpLeafEntry("@conv", "_ck_op_conv"), OpLeafEntry("for", "_ck_op_for"), OpLeafEntry("next", "_ck_op_next"),
	OpLeafEntry("error", "_ck_op_error"), OpLeafEntry("or", "_ck_op_oR_kw"),
];

/// Returns a valid DOIR identifier leaf for a canonical Creek operator name (`CK-Operator`).
///
/// Params:
///   opName = Canonical operator name (`operator+`, `operator[]`, `operator.`, `operator@conv`, ...).
///
/// Returns: Sanitized DOIR identifier stem containing only ASCII letters and underscores.
///
/// Examples:
/// ---
/// assert(sanitizeDoirOperatorLeaf("operator+") == "_ck_op_pl");
/// assert(sanitizeDoirOperatorLeaf("operator[]=") == "_ck_op_ix_eq");
/// assert(sanitizeDoirOperatorLeaf("operator@conv") == "_ck_op_conv");
/// ---
const(char)[] sanitizeDoirOperatorLeaf(const(char)[] opName) @safe {
	if (!isOperatorName(opName)) return opName;
	const symbol = opName[8 .. $];
	foreach (entry; opLeafTable)
		if (entry.symbol == symbol) return entry.leaf;
	return "_ck_op_other";
}

/// Extracts the canonical Creek operator name (preserving any `Scope::` prefix) from an `operator_declarator_name` CST node.
///
/// Params:
///   state = Emitter state.
///   node = `operator_declarator_name` CST entity.
///   outName = Destination string receiving e.g. `"operator+"` or `"Vec2::operator[]"`.
///
/// Returns: True on success, or false on allocation refusal or malformed CST.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// static import fp.string;
/// creek.emit_state.EmitState state;
/// fp.string.String name;
/// assert(!extractOperatorDeclaratorName(state, ecrs.registry.invalidEntity, name));
/// ---
bool extractOperatorDeclaratorName(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.string.String outName) @trusted {
	if (node == ecrs.registry.invalidEntity || state.store is null || state.grammar is null)
		return false;
	const rules = &state.grammar.rules;
	immutable prefixNode = creek.emit_types.findDirectChild(state, node, rules.operatorScopePrefix);
	immutable opFnNode = creek.emit_types.findDirectChild(state, node, rules.operatorFunctionId);
	if (opFnNode == ecrs.registry.invalidEntity) return false;

	fp.string.free(outName);
	if (prefixNode != ecrs.registry.invalidEntity) {
		const rawPrefix = creek.emit_types.cstTrimmedText(state, prefixNode);
		if (!appendTrimmedScopePrefix(rawPrefix, outName)) return false;
	}
	return appendOperatorFunctionId(state, opFnNode, outName);
}

/// Extracts the canonical Creek operator name (such as `"operatornext"` or `"operatorfor"`) from an `operator_function_id` CST node.
package bool extractOperatorFunctionIdName(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId opFnNode, ref fp.string.String outName) @trusted {
	fp.string.free(outName);
	return appendOperatorFunctionId(state, opFnNode, outName);
}

private bool appendOperatorFunctionId(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId opFnNode, ref fp.string.String outName) @trusted {
	if (opFnNode == ecrs.registry.invalidEntity || state.store is null || state.grammar is null) return false;
	immutable symNode = creek.emit_types.findDirectChild(state, opFnNode, state.grammar.rules.operatorSymbol);
	if (symNode == ecrs.registry.invalidEntity) return false;
	if (!fp.string.concatenate(outName, "operator")) {
		fp.string.free(outName);
		return false;
	}
	const rawSym = creek.emit_types.normalizeOperatorToken(creek.emit_types.cstTrimmedText(state, symNode));
	foreach (byteChar; rawSym) {
		if (byteChar == ' ' || byteChar == '\t' || byteChar == '\n' || byteChar == '\r') continue;
		immutable char[1] one = [byteChar];
		if (!fp.string.concatenate(outName, one[])) {
			fp.string.free(outName);
			return false;
		}
	}
	return fp.string.size(outName) > 8;
}


// --- unary, binary, and assignment operator dispatch -------------------------

// bounded: `creek.emit_state.maxEmitDepth`, unary operator overload dispatch
/// Attempts to dispatch unary `opSym` (`+`, `-`, `~`, `!`, `*`, `++`, `--`) on `operand` to a user-defined Creek operator (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   opSym = Operator token (`"+"`, `"-"`, `"~"`, `"!"`, `"*"`, `"++"`, `"--"`).
///   operand = Emitted operand value (lvalue preserved when addressable).
///   pos = `IncDecPosition.prefix` or `IncDecPosition.postfix` (for `++`/`--`).
///   depth = Recursion depth counter.
///   resultOut = Receives the emitted result on `OperatorOutcome.matched`.
///
/// Returns: `OperatorOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue operand;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitUnaryOperator(state, "-", operand, IncDecPosition.prefix, 0, result) == OperatorOutcome.notApplicable);
/// ---
OperatorOutcome tryEmitUnaryOperator(ref creek.emit_state.EmitState state, const(char)[] opSym, const creek.emit_state.EmittedValue operand, IncDecPosition pos, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (!isCreekOverloadableType(state, operand.typeId)) return OperatorOutcome.notApplicable;
	fp.string.String opName;
	scope(exit) fp.string.free(opName);
	if (!fp.string.append(opName, "operator", opSym)) return OperatorOutcome.failed;

	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, fp.string.slice(opName), operand.typeId, creek.types.invalidType, candidates);
	if (fp.dynarray.size(candidates) == 0) return OperatorOutcome.notApplicable;

	if (pos == IncDecPosition.postfix) {
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable creek.types.TypeId[1] dummyTypes = [intId];
		immutable bool[1] dummyStrs = [false];
		size_t winnerIdx = 0;
		immutable sel = selectBestCandidate(state, fp.dynarray.slice(candidates), &operand, creek.emit_ns.MemberAccessKind.dot, dummyTypes[], dummyStrs[], false, creek.types.invalidType, ConversionContext.implicit_, winnerIdx);
		if (sel != SelectResult.found) return sel == SelectResult.none ? OperatorOutcome.notApplicable : OperatorOutcome.failed;
		immutable zeroLit = creek.emit_state.emitRuntimeInteger(state, intId, 0UL, creek.emit_state.SignKind.positive);
		if (zeroLit == doir.core.strings.refused) return OperatorOutcome.failed;
		immutable creek.emit_state.EmittedValue[1] extraVals = [creek.emit_state.EmittedValue(zeroLit, intId, false, false, true)];
		return invokeOperatorCandidate(state, candidates[winnerIdx].sym, &operand, creek.emit_ns.MemberAccessKind.dot, extraVals[], null, null, false, depth + 1, resultOut);
	}
	size_t winnerIdx = 0;
	immutable sel = selectBestCandidate(state, fp.dynarray.slice(candidates), &operand, creek.emit_ns.MemberAccessKind.dot, null, null, false, creek.types.invalidType, ConversionContext.implicit_, winnerIdx);
	if (sel != SelectResult.found) return sel == SelectResult.none ? OperatorOutcome.notApplicable : OperatorOutcome.failed;
	return invokeOperatorCandidate(state, candidates[winnerIdx].sym, &operand, creek.emit_ns.MemberAccessKind.dot, null, null, null, false, depth + 1, resultOut);
}

// bounded: `creek.emit_state.maxEmitDepth`, binary operator overload dispatch
/// Attempts to dispatch binary `opSym` (`+`, `-`, ..., `<=>`, `&&`, `||`, `,`) on `(left, right)` to a user-defined Creek operator (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   opSym = Operator token (`"+"`, `"=="`, `"<=>"`, `","`, ...).
///   left = Emitted left-hand operand (lvalue preserved when addressable).
///   right = Emitted right-hand operand.
///   depth = Recursion depth counter.
///   resultOut = Receives the emitted result on `OperatorOutcome.matched`.
///
/// Returns: `OperatorOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue left;
/// creek.emit_state.EmittedValue right;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitBinaryOperator(state, "+", left, right, 0, result) == OperatorOutcome.notApplicable);
/// ---
OperatorOutcome tryEmitBinaryOperator(ref creek.emit_state.EmitState state, const(char)[] opSym, const creek.emit_state.EmittedValue left, const creek.emit_state.EmittedValue right, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (!isCreekOverloadableType(state, left.typeId) && !isCreekOverloadableType(state, right.typeId))
		return OperatorOutcome.notApplicable;
	fp.string.String opName;
	scope(exit) fp.string.free(opName);
	if (!fp.string.append(opName, "operator", opSym)) return OperatorOutcome.failed;

	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, fp.string.slice(opName), left.typeId, right.typeId, candidates);
	if (fp.dynarray.size(candidates) == 0) return OperatorOutcome.notApplicable;

	immutable creek.types.TypeId[1] rhsTypes = [creek.emit_types.decayType(*state.types, right.typeId)];
	immutable bool[1] rhsStrs = [false];
	immutable bool[1] rhsNoMutRef = [!right.isLvalue || right.isConst];
	size_t winnerIdx = 0;
	immutable sel = selectBestCandidate(state, fp.dynarray.slice(candidates), &left, creek.emit_ns.MemberAccessKind.dot, rhsTypes[], rhsStrs[], false, creek.types.invalidType, ConversionContext.implicit_, winnerIdx, rhsNoMutRef[]);
	if (sel != SelectResult.found) return sel == SelectResult.none ? OperatorOutcome.notApplicable : OperatorOutcome.failed;

	immutable creek.emit_state.EmittedValue[1] extraVals = [right];
	return invokeOperatorCandidate(state, candidates[winnerIdx].sym, &left, creek.emit_ns.MemberAccessKind.dot, extraVals[], null, null, false, depth + 1, resultOut);
}

// --- call `()`, subscript `[]` / `[]=`, and `->` chaining --------------------

// bounded: `creek.emit_state.maxEmitDepth`, call operator `obj(args...)` dispatch
/// Attempts to dispatch `callee(args...)` on a `struct`/`union` value via `operator()` (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   callee = Emitted struct/union receiver.
///   callSuffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///   resultOut = Receives the emitted result on `OperatorOutcome.matched`.
///
/// Returns: `OperatorOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue callee;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitCallOperator(state, callee, ecrs.registry.invalidEntity, 0, result) == OperatorOutcome.notApplicable);
/// ---
OperatorOutcome tryEmitCallOperator(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue callee, ecrs.registry.EntityId callSuffixNode, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (!isCreekOverloadableType(state, callee.typeId) || callSuffixNode == ecrs.registry.invalidEntity)
		return OperatorOutcome.notApplicable;
	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, "operator()", callee.typeId, creek.types.invalidType, candidates);
	if (fp.dynarray.size(candidates) == 0) return OperatorOutcome.notApplicable;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectCallArgNodes(state, callSuffixNode, argNodes, 0);
	return dispatchOperatorWithArgNodes(state, fp.dynarray.slice(candidates), &callee, creek.emit_ns.MemberAccessKind.dot, fp.dynarray.slice(argNodes), null, false, depth + 1, resultOut);
}

// bounded: `creek.emit_state.maxEmitDepth`, single and multi-index subscript `obj[i, j]` dispatch
/// Attempts to dispatch `base[idx...]` on a `struct`/`union` value via `operator[]` (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   base = Emitted struct/union receiver.
///   subscriptSuffixNode = `[...]` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///   resultOut = Receives the emitted result (as addressable lvalue when `[[creek::lvalue]]`) on `OperatorOutcome.matched`.
///
/// Returns: `OperatorOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue base;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitSubscriptOperator(state, base, ecrs.registry.invalidEntity, 0, result) == OperatorOutcome.notApplicable);
/// ---
OperatorOutcome tryEmitSubscriptOperator(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, ecrs.registry.EntityId subscriptSuffixNode, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (!isCreekOverloadableType(state, base.typeId) || subscriptSuffixNode == ecrs.registry.invalidEntity)
		return OperatorOutcome.notApplicable;
	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, "operator[]", base.typeId, creek.types.invalidType, candidates);
	if (fp.dynarray.size(candidates) == 0) return OperatorOutcome.notApplicable;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) indexNodes;
	scope(exit) fp.dynarray.free(indexNodes);
	collectSubscriptIndexNodes(state, subscriptSuffixNode, indexNodes);
	return dispatchOperatorWithArgNodes(state, fp.dynarray.slice(candidates), &base, creek.emit_ns.MemberAccessKind.dot, fp.dynarray.slice(indexNodes), null, false, depth + 1, resultOut);
}

// bounded: `creek.emit_state.maxEmitDepth`, computed subscript write `obj[i, j] = rhs` via `operator[]=`
/// Attempts to dispatch `lhsNode = rhsNode` as a computed subscript write `operator[]=(base, idx..., rhs)` (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   lhsNode = Left-hand assignment CST entity.
///   rhsNode = Right-hand assignment CST entity.
///   depth = Recursion depth counter.
///   resultOut = Receives the emitted result on `OperatorOutcome.matched`.
///
/// Returns: `OperatorOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitSubscriptAssignOperator(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, 0, result) == OperatorOutcome.notApplicable);
/// ---
OperatorOutcome tryEmitSubscriptAssignOperator(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lhsNode, ecrs.registry.EntityId rhsNode, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek || lhsNode == ecrs.registry.invalidEntity)
		return OperatorOutcome.notApplicable;
	immutable postfixNode = unwrapToPostfix(state, lhsNode, 0);
	if (postfixNode == ecrs.registry.invalidEntity) return OperatorOutcome.notApplicable;
	const children = parse.cst.childrenOf(*state.store, postfixNode);
	if (children.length < 2) return OperatorOutcome.notApplicable;
	const lastText = creek.emit_types.cstTrimmedText(state, children[$ - 1]);
	if (lastText.length == 0 || lastText[0] != '[') return OperatorOutcome.notApplicable;

	immutable baseType = inferPostfixPrefixType(state, children[0 .. $ - 1], depth + 1);
	if (!isCreekOverloadableType(state, baseType)) return OperatorOutcome.notApplicable;
	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, "operator[]=", baseType, creek.types.invalidType, candidates);
	if (fp.dynarray.size(candidates) == 0) return OperatorOutcome.notApplicable;

	immutable baseVal = emitPostfixPrefixValue(state, children[0 .. $ - 1], depth + 1);
	if (!baseVal.valid) return OperatorOutcome.failed;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) allArgs;
	scope(exit) fp.dynarray.free(allArgs);
	collectSubscriptIndexNodes(state, children[$ - 1], allArgs);
	if (!fp.dynarray.pushBack(allArgs, rhsNode)) return OperatorOutcome.failed;
	return dispatchOperatorWithArgNodes(state, fp.dynarray.slice(candidates), &baseVal, creek.emit_ns.MemberAccessKind.dot, fp.dynarray.slice(allArgs), null, false, depth + 1, resultOut);
}

// bounded: `32`, chaining `operator->` until a raw pointer is reached
/// Repeatedly invokes `operator->` on a `struct`/`union` receiver until a raw pointer value is obtained (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   receiver = Starting value before `->`.
///   depth = Recursion depth counter.
///   ptrOut = Receives the final raw pointer `EmittedValue` on `OperatorOutcome.matched`.
///
/// Returns: `OperatorOutcome.matched` when at least one `operator->` hop ran, `notApplicable` when `receiver` is not a record or has no `operator->`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue recv;
/// creek.emit_state.EmittedValue ptr;
/// assert(tryChainArrowOperator(state, recv, 0, ptr) == OperatorOutcome.notApplicable);
/// ---
OperatorOutcome tryChainArrowOperator(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, size_t depth, ref creek.emit_state.EmittedValue ptrOut) @trusted {
	if (!isCreekRecordType(state, receiver.typeId)) return OperatorOutcome.notApplicable;
	creek.emit_state.EmittedValue current = receiver;
	foreach (hop; 0 .. maxArrowChain) {
		creek.emit_state.EmittedValue nextVal;
		immutable outcome = tryEmitUnaryOperator(state, "->", current, IncDecPosition.prefix, depth + 1, nextVal);
		if (outcome == OperatorOutcome.failed) return OperatorOutcome.failed;
		if (outcome == OperatorOutcome.notApplicable) {
			if (hop == 0) return OperatorOutcome.notApplicable;
			cast(void) creek.emit_state.failEmit(state, "chained `operator->` did not yield a pointer");
			return OperatorOutcome.failed;
		}
		if (creek.types.typeOf(*state.types, nextVal.typeId).kind == creek.types.TypeKind.pointer) {
			ptrOut = nextVal;
			return OperatorOutcome.matched;
		}
		if (!isCreekRecordType(state, nextVal.typeId)) {
			cast(void) creek.emit_state.failEmit(state, "`operator->` must return a pointer or a struct defining `operator->`");
			return OperatorOutcome.failed;
		}
		current = nextVal;
	}
	cast(void) creek.emit_state.failEmit(state, "`operator->` chaining limit exceeded");
	return OperatorOutcome.failed;
}


// --- conversion operators (`operator TargetType` + `[[creek::explicit]]`) ----

// bounded: `creek.emit_state.maxEmitDepth`, user-defined conversion operator dispatch
/// Attempts to convert `value` to `targetType` via a declared `operator TargetType` conversion operator (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   value = Source `EmittedValue` (lvalue preserved when addressable).
///   targetType = Desired destination `TypeId`.
///   convContext = Conversion context (`implicit_`, `explicitCast`, or `contextualBool`).
///   depth = Recursion depth counter.
///   resultOut = Receives the converted `EmittedValue` on `OperatorOutcome.matched`.
///
/// Returns: `OperatorOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue inputValue;
/// creek.emit_state.EmittedValue converted;
/// assert(tryEmitConversion(state, inputValue, creek.types.invalidType, ConversionContext.implicit_, 0, converted) == OperatorOutcome.notApplicable);
/// ---
OperatorOutcome tryEmitConversion(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue value, creek.types.TypeId targetType, ConversionContext convContext, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (convContext != ConversionContext.explicitCast || !isCreekRecordType(state, value.typeId) || targetType == creek.types.invalidType || value.typeId == targetType)
		return OperatorOutcome.notApplicable;
	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, "operator@conv", value.typeId, creek.types.invalidType, candidates);
	if (fp.dynarray.size(candidates) == 0) return OperatorOutcome.notApplicable;

	size_t winnerIdx = 0;
	immutable sel = selectBestCandidate(state, fp.dynarray.slice(candidates), &value, creek.emit_ns.MemberAccessKind.dot, null, null, false, targetType, convContext, winnerIdx);
	if (sel != SelectResult.found) return sel == SelectResult.none ? OperatorOutcome.notApplicable : OperatorOutcome.failed;
	return invokeOperatorCandidate(state, candidates[winnerIdx].sym, &value, creek.emit_ns.MemberAccessKind.dot, null, null, null, false, depth + 1, resultOut);
}

/// User-defined conversion operators are explicit-cast only in Creek (`CK-Operator`).
package bool hasImplicitConversionOperator(ref creek.emit_state.EmitState state, creek.types.TypeId fromType, creek.types.TypeId targetType) @safe {
	cast(void) state;
	cast(void) fromType;
	cast(void) targetType;
	return false;
}


// --- expression type inference for operators (`auto`, `typeof`) --------------

/// Infers the result `TypeId` of a unary operator overload (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   opSym = Operator symbol (`"+"`, `"-"`, `"~"`, `"!"`, `"*"`, `"++"`, `"--"`).
///   operandType = Inferred operand type.
///   pos = Prefix or postfix position for `++`/`--`.
///   depth = Recursion depth counter.
///
/// Returns: Inferred return `TypeId`, or `creek.types.invalidType` if no user-defined operator applies.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(inferUnaryOperatorType(state, "-", creek.types.invalidType, IncDecPosition.prefix, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferUnaryOperatorType(ref creek.emit_state.EmitState state, const(char)[] opSym, creek.types.TypeId operandType, IncDecPosition pos, size_t depth) @trusted {
	if (!isCreekOverloadableType(state, operandType)) return creek.types.invalidType;
	fp.string.String opName;
	scope(exit) fp.string.free(opName);
	if (!fp.string.append(opName, "operator", opSym)) return creek.types.invalidType;
	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, fp.string.slice(opName), operandType, creek.types.invalidType, candidates);
	if (fp.dynarray.size(candidates) == 0) return creek.types.invalidType;

	auto synthRecv = creek.emit_state.EmittedValue(doir.core.strings.unnamed, operandType, true, false, true);
	size_t winnerIdx = 0;
	if (pos == IncDecPosition.postfix) {
		immutable creek.types.TypeId[1] dummyTypes = [creek.types.builtinType(*state.types, creek.types.TypeKind.int_)];
		immutable bool[1] dummyStrs = [false];
		if (selectBestCandidate(state, fp.dynarray.slice(candidates), &synthRecv, creek.emit_ns.MemberAccessKind.dot, dummyTypes[], dummyStrs[], false, creek.types.invalidType, ConversionContext.implicit_, winnerIdx) != SelectResult.found)
			return creek.types.invalidType;
		return inferCandidateReturnType(state, candidates[winnerIdx].sym, operandType, creek.emit_ns.MemberAccessKind.dot, dummyTypes[], null, null, false, depth + 1);
	}
	if (selectBestCandidate(state, fp.dynarray.slice(candidates), &synthRecv, creek.emit_ns.MemberAccessKind.dot, null, null, false, creek.types.invalidType, ConversionContext.implicit_, winnerIdx) != SelectResult.found)
		return creek.types.invalidType;
	return inferCandidateReturnType(state, candidates[winnerIdx].sym, operandType, creek.emit_ns.MemberAccessKind.dot, null, null, null, false, depth + 1);
}

/// Infers the result `TypeId` of a binary operator overload (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   opSym = Binary operator token.
///   leftType = Inferred left operand type.
///   rightType = Inferred right operand type.
///   depth = Recursion depth counter.
///
/// Returns: Inferred return `TypeId`, or `creek.types.invalidType` if no user-defined operator applies.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(inferBinaryOperatorType(state, "+", creek.types.invalidType, creek.types.invalidType, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferBinaryOperatorType(ref creek.emit_state.EmitState state, const(char)[] opSym, creek.types.TypeId leftType, creek.types.TypeId rightType, size_t depth) @trusted {
	if (!isCreekOverloadableType(state, leftType) && !isCreekOverloadableType(state, rightType))
		return creek.types.invalidType;
	fp.string.String opName;
	scope(exit) fp.string.free(opName);
	if (!fp.string.append(opName, "operator", opSym)) return creek.types.invalidType;
	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, fp.string.slice(opName), leftType, rightType, candidates);
	if (fp.dynarray.size(candidates) == 0) return creek.types.invalidType;

	auto synthLeft = creek.emit_state.EmittedValue(doir.core.strings.unnamed, leftType, true, false, true);
	immutable creek.types.TypeId[1] rhsTypes = [creek.emit_types.decayType(*state.types, rightType)];
	immutable bool[1] rhsStrs = [false];
	size_t winnerIdx = 0;
	if (selectBestCandidate(state, fp.dynarray.slice(candidates), &synthLeft, creek.emit_ns.MemberAccessKind.dot, rhsTypes[], rhsStrs[], false, creek.types.invalidType, ConversionContext.implicit_, winnerIdx) != SelectResult.found)
		return creek.types.invalidType;
	return inferCandidateReturnType(state, candidates[winnerIdx].sym, leftType, creek.emit_ns.MemberAccessKind.dot, rhsTypes[], null, null, false, depth + 1);
}

/// Infers the result `TypeId` of `callee(args...)` via `operator()` (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   calleeType = Inferred struct/union receiver type.
///   callSuffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Inferred return `TypeId`, or `creek.types.invalidType` if none matches.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(inferCallOperatorType(state, creek.types.invalidType, ecrs.registry.invalidEntity, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferCallOperatorType(ref creek.emit_state.EmitState state, creek.types.TypeId calleeType, ecrs.registry.EntityId callSuffixNode, size_t depth) @trusted {
	if (!isCreekOverloadableType(state, calleeType) || callSuffixNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, "operator()", calleeType, creek.types.invalidType, candidates);
	if (fp.dynarray.size(candidates) == 0) return creek.types.invalidType;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectCallArgNodes(state, callSuffixNode, argNodes, 0);
	return inferOperatorWithArgNodes(state, fp.dynarray.slice(candidates), calleeType, creek.emit_ns.MemberAccessKind.dot, fp.dynarray.slice(argNodes), null, false, depth + 1);
}

/// Infers the result `TypeId` of `base[idx...]` via `operator[]` (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   baseType = Inferred struct/union receiver type.
///   subscriptSuffixNode = `[...]` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Inferred return `TypeId` (unwrapping `[[creek::lvalue]]` pointers), or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(inferSubscriptOperatorType(state, creek.types.invalidType, ecrs.registry.invalidEntity, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferSubscriptOperatorType(ref creek.emit_state.EmitState state, creek.types.TypeId baseType, ecrs.registry.EntityId subscriptSuffixNode, size_t depth) @trusted {
	if (!isCreekOverloadableType(state, baseType) || subscriptSuffixNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!CandidateRef candidates;
	scope(exit) fp.dynarray.free(candidates);
	collectOperatorCandidates(state, "operator[]", baseType, creek.types.invalidType, candidates);
	if (fp.dynarray.size(candidates) == 0) return creek.types.invalidType;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) idxNodes;
	scope(exit) fp.dynarray.free(idxNodes);
	collectSubscriptIndexNodes(state, subscriptSuffixNode, idxNodes);
	return inferOperatorWithArgNodes(state, fp.dynarray.slice(candidates), baseType, creek.emit_ns.MemberAccessKind.dot, fp.dynarray.slice(idxNodes), null, false, depth + 1);
}

/// Infers the raw pointer `TypeId` yielded by chaining `operator->` on `receiverType` (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   receiverType = Starting record `TypeId`.
///   depth = Recursion depth counter.
///
/// Returns: Final raw pointer `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(inferArrowTargetType(state, creek.types.invalidType, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferArrowTargetType(ref creek.emit_state.EmitState state, creek.types.TypeId receiverType, size_t depth) @trusted {
	if (!isCreekRecordType(state, receiverType)) return creek.types.invalidType;
	creek.types.TypeId current = receiverType;
	foreach (hop; 0 .. maxArrowChain) {
		immutable nextType = inferUnaryOperatorType(state, "->", current, IncDecPosition.prefix, depth + 1);
		if (nextType == creek.types.invalidType) return creek.types.invalidType;
		if (creek.types.typeOf(*state.types, nextType).kind == creek.types.TypeKind.pointer) return nextType;
		if (!isCreekRecordType(state, nextType)) return creek.types.invalidType;
		current = nextType;
	}
	return creek.types.invalidType;
}


// --- internal helpers: constants & type checks -------------------------------

private enum size_t maxArrowChain = 32;

private struct CandidateRef {
	creek.emit_state.SymbolEntry* sym = null;
}

private alias MatchTier = creek.emit_overload.MatchTier;

private enum SelectResult : ubyte {
	none,
	found,
	failed,
}

private struct OpCandidateScore {
	size_t candidateIndex = 0;
	fp.dynarray.DynamicArray!MatchTier ranks;
	bool isGeneric = false;
	bool isVariadic = false;
	bool viable = false;
}

private bool isCreekRecordType(ref const creek.emit_state.EmitState state, creek.types.TypeId typeId) {
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek || state.types is null || typeId == creek.types.invalidType)
		return false;
	return creek.types.typeOf(*state.types, typeId).kind == creek.types.TypeKind.record;
}

private bool isCreekOverloadableType(ref const creek.emit_state.EmitState state, creek.types.TypeId typeId) {
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek || state.types is null || typeId == creek.types.invalidType)
		return false;
	const info = &creek.types.typeOf(*state.types, typeId);
	return info.kind == creek.types.TypeKind.record || info.isEnumTag;
}

private bool appendTrimmedScopePrefix(const(char)[] rawPrefix, ref fp.string.String outName) {
	size_t start = 0;
	while (start < rawPrefix.length && (rawPrefix[start] == ' ' || rawPrefix[start] == '\t' || rawPrefix[start] == '\n' || rawPrefix[start] == '\r'))
		++start;
	size_t end = rawPrefix.length;
	while (end > start && (rawPrefix[end - 1] == ' ' || rawPrefix[end - 1] == '\t' || rawPrefix[end - 1] == '\n' || rawPrefix[end - 1] == '\r'))
		--end;
	return fp.string.concatenate(outName, rawPrefix[start .. end]);
}


// --- internal helpers: candidate discovery (type-ns + ADL + lexical) ---------

private void appendSymbolCandidates(ref creek.emit_state.EmitState state, creek.emit_state.SymbolEntry* sym, ref fp.dynarray.DynamicArray!CandidateRef output) {
	if (sym is null) return;
	if (sym.kind == creek.emit_state.SymbolKind.overloadSet) {
		if (sym.overloadSetIndex >= fp.dynarray.size(state.overloadSets)) return;
		auto members = &state.overloadSets[sym.overloadSetIndex].members;
		foreach (index; 0 .. fp.dynarray.size(*members))
			pushUniqueCandidate(&(*members)[index], output);
		return;
	}
	if (sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.templateFunction)
		pushUniqueCandidate(sym, output);
}

private void pushUniqueCandidate(creek.emit_state.SymbolEntry* sym, ref fp.dynarray.DynamicArray!CandidateRef output) {
	foreach (existing; fp.dynarray.slice(output)) {
		if (existing.sym is sym) return;
		if (existing.sym.ownerNamespace == sym.ownerNamespace && existing.sym.typeId == sym.typeId
			&& existing.sym.templateNode == sym.templateNode
			&& fp.string.slice(existing.sym.rootDoirName) == fp.string.slice(sym.rootDoirName)
			&& fp.string.slice(existing.sym.doirName) == fp.string.slice(sym.doirName))
			return;
	}
	cast(void) fp.dynarray.pushBack(output, CandidateRef(sym));
}

private void collectFromNamespace(ref creek.emit_state.EmitState state, size_t nsIdx, const(char)[] opName, ref fp.dynarray.DynamicArray!CandidateRef output) {
	if (nsIdx == 0) {
		if (fp.dynarray.size(state.scopes) == 0) return;
		auto rootFrame = &state.scopes[0];
		foreach (index, ref item; fp.dynarray.slice(rootFrame.symbols))
			if (fp.string.slice(item.name) == opName)
				appendSymbolCandidates(state, &rootFrame.symbols[index], output);
		return;
	}
	if (nsIdx >= fp.dynarray.size(state.namespaces)) return;
	auto nsPtr = &state.namespaces[nsIdx];
	foreach (index, ref item; fp.dynarray.slice(nsPtr.symbols))
		if (fp.string.slice(item.name) == opName)
			appendSymbolCandidates(state, &nsPtr.symbols[index], output);
}

private void collectForOperandType(ref creek.emit_state.EmitState state, creek.types.TypeId opType, const(char)[] opName, ref fp.dynarray.DynamicArray!CandidateRef output) {
	if (opType == creek.types.invalidType) return;
	const info = &creek.types.typeOf(*state.types, opType);
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, opType);
	if (typeNs != 0)
		collectFromNamespace(state, typeNs, opName, output);
	if (info.kind == creek.types.TypeKind.record || info.isEnumTag)
		collectFromNamespace(state, info.ownerNamespace, opName, output);
}

private void collectOperatorCandidates(ref creek.emit_state.EmitState state, const(char)[] opName, creek.types.TypeId leftType, creek.types.TypeId rightType, ref fp.dynarray.DynamicArray!CandidateRef output) {
	collectForOperandType(state, leftType, opName, output);
	if (rightType != creek.types.invalidType && rightType != leftType)
		collectForOperandType(state, rightType, opName, output);

	immutable scopeCount = fp.dynarray.size(state.scopes);
	for (size_t index = scopeCount; index > 0; --index) {
		auto frame = &state.scopes[index - 1];
		foreach (symbolIndex, ref item; fp.dynarray.slice(frame.symbols))
			if (fp.string.slice(item.name) == opName)
				appendSymbolCandidates(state, &frame.symbols[symbolIndex], output);
	}
	size_t nsCursor = state.currentNamespace;
	while (nsCursor < fp.dynarray.size(state.namespaces)) {
		collectFromNamespace(state, nsCursor, opName, output);
		if (nsCursor == 0) break;
		nsCursor = state.namespaces[nsCursor].parentIndex;
	}
}


// --- internal helpers: candidate ranking & invocation ------------------------

private SelectResult selectBestCandidate(ref creek.emit_state.EmitState state, const(CandidateRef)[] candidates, const(creek.emit_state.EmittedValue)* arg0, creek.emit_ns.MemberAccessKind accessKind, const(creek.types.TypeId)[] extraTypes, const(bool)[] extraStrs, bool hasSyntheticStr, creek.types.TypeId convTarget, ConversionContext convCtx, ref size_t winnerOut, const(bool)[] extraNoMutRef = null) {
	fp.dynarray.DynamicArray!OpCandidateScore scores;
	scope(exit) {
		foreach (ref sc; fp.dynarray.slice(scores)) fp.dynarray.free(sc.ranks);
		fp.dynarray.free(scores);
	}
	foreach (index, cand; candidates) {
		auto sc = scoreOneCandidate(state, index, *cand.sym, arg0, accessKind, extraTypes, extraStrs, extraNoMutRef, hasSyntheticStr, convTarget, convCtx);
		if (!sc.viable) {
			fp.dynarray.free(sc.ranks);
			continue;
		}
		if (!fp.dynarray.pushBack(scores, sc)) {
			fp.dynarray.free(sc.ranks);
			cast(void) creek.emit_state.failEmit(state, "out of memory ranking operator candidates");
			return SelectResult.failed;
		}
	}
	const viable = fp.dynarray.slice(scores);
	if (viable.length == 0) return SelectResult.none;
	size_t bestIdx = 0;
	foreach (index; 1 .. viable.length) {
		if (isStrictlyBetterScore(viable[index], viable[bestIdx]))
			bestIdx = index;
	}
	foreach (index; 0 .. viable.length) {
		if (index == bestIdx) continue;
		if (!isStrictlyBetterScore(viable[bestIdx], viable[index])) {
			cast(void) creek.emit_state.failEmit(state, "ambiguous overloaded operator call");
			return SelectResult.failed;
		}
	}
	winnerOut = viable[bestIdx].candidateIndex;
	return SelectResult.found;
}

private OpCandidateScore scoreOneCandidate(ref creek.emit_state.EmitState state, size_t candIndex, ref const creek.emit_state.SymbolEntry sym, const(creek.emit_state.EmittedValue)* arg0, creek.emit_ns.MemberAccessKind accessKind, const(creek.types.TypeId)[] extraTypes, const(bool)[] extraStrs, const(bool)[] extraNoMutRef, bool hasSyntheticStr, creek.types.TypeId convTarget, ConversionContext convCtx) {
	OpCandidateScore score;
	score.candidateIndex = candIndex;
	if (sym.typeId == creek.types.invalidType || creek.types.typeOf(*state.types, sym.typeId).kind != creek.types.TypeKind.function_)
		return score;
	immutable fnType = sym.typeId;
	if (convTarget != creek.types.invalidType) {
		if (convCtx != ConversionContext.explicitCast) return score;
		immutable retType = creek.types.typeOf(*state.types, fnType).inner;
		if (retType != convTarget)
			return score;
	}
	score.isVariadic = creek.types.typeOf(*state.types, fnType).variadic == creek.types.VariadicKind.variadic;
	score.isGeneric = sym.kind == creek.emit_state.SymbolKind.templateFunction || creek.types.isParameterizedFunction(*state.types, fnType);

	fp.dynarray.DynamicArray!(creek.types.TypeId) expected;
	scope(exit) fp.dynarray.free(expected);
	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnType).parameters);
	foreach (index; 0 .. paramCount) {
		immutable stage = index < fp.dynarray.size(creek.types.typeOf(*state.types, fnType).paramStages)
			? creek.types.typeOf(*state.types, fnType).paramStages[index]
			: creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType) continue;
		if (!fp.dynarray.pushBack(expected, creek.types.typeOf(*state.types, fnType).parameters[index])) return score;
	}
	immutable fixedExpected = fp.dynarray.size(expected);
	immutable totalArgs = (arg0 !is null ? 1 : 0) + (hasSyntheticStr ? 1 : 0) + extraTypes.length;
	if (totalArgs < fixedExpected || (!score.isVariadic && totalArgs > fixedExpected)) return score;

	size_t cursor = 0;
	if (arg0 !is null) {
		immutable tier0 = scoreArg0(state, *arg0, accessKind, expected[cursor++]);
		if (tier0 == MatchTier.incompatible || !fp.dynarray.pushBack(score.ranks, tier0)) return score;
	}
	if (hasSyntheticStr) {
		if (cursor >= fixedExpected || creek.types.typeOf(*state.types, expected[cursor]).kind != creek.types.TypeKind.comptimeString)
			return score;
		++cursor;
		if (!fp.dynarray.pushBack(score.ranks, MatchTier.exact)) return score;
	}
	foreach (index; 0 .. extraTypes.length) {
		MatchTier tier = MatchTier.generic_;
		if (cursor < fixedExpected) {
			immutable noMutRef = index < extraNoMutRef.length ? extraNoMutRef[index] : false;
			tier = creek.emit_overload.scoreOneArgument(*state.types, extraTypes[index], expected[cursor++], creek.emit_overload.ScoreArgFlags(extraStrs[index], false, noMutRef));
		}
		if (tier == MatchTier.incompatible || !fp.dynarray.pushBack(score.ranks, tier)) return score;
	}
	score.viable = true;
	return score;
}

private MatchTier scoreArg0(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue arg0, creek.emit_ns.MemberAccessKind accessKind, creek.types.TypeId paramType) {
	if (creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.typeParam)
		return MatchTier.generic_;
	if (accessKind == creek.emit_ns.MemberAccessKind.arrow)
		return creek.emit_overload.scoreOneArgument(*state.types, arg0.typeId, paramType);
	immutable wantsPtr = creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.pointer;
	immutable argIsPtr = creek.types.typeOf(*state.types, arg0.typeId).kind == creek.types.TypeKind.pointer;
	if (wantsPtr && !argIsPtr) {
		immutable isMutableLambdaTemp = !arg0.isLvalue && !arg0.isConst
			&& creek.types.typeOf(*state.types, arg0.typeId).specialRecord == creek.types.SpecialRecordKind.lambdaClosure;
		immutable paramConst = (cast(ubyte) creek.types.typeOf(*state.types, paramType).pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if ((arg0.isConst || (!arg0.isLvalue && !isMutableLambdaTemp)) && !paramConst) return MatchTier.incompatible;
		ubyte recvQuals = 0;
		if (arg0.isConst || (!arg0.isLvalue && !isMutableLambdaTemp)) recvQuals |= cast(ubyte) creek.types.PointerQualifiers.const_;
		if (arg0.isVolatile) recvQuals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
		immutable synthPtr = creek.types.makePointer(*state.types, arg0.typeId, cast(creek.types.PointerQualifiers) recvQuals);
		return creek.emit_overload.scoreOneArgument(*state.types, synthPtr, paramType);
	}
	return creek.emit_overload.scoreOneArgument(*state.types, arg0.typeId, paramType);
}

private bool isStrictlyBetterScore(ref const OpCandidateScore first, ref const OpCandidateScore second) {
	return creek.emit_overload.isStrictlyBetterRankSequence(creek.emit_overload.RankSeqSpec(fp.dynarray.slice(first.ranks), first.isGeneric, first.isVariadic), creek.emit_overload.RankSeqSpec(fp.dynarray.slice(second.ranks), second.isGeneric, second.isVariadic));
}

private bool prepareFirstOperatorArg(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue arg0, creek.types.TypeId fnType, bool isArrow, ref creek.emit_state.EmittedValue firstArgOut) {
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	size_t firstRtIdx = fp.pointer.notFound;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.runtime_) { firstRtIdx = index; break; }
	}
	if (firstRtIdx == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "operator function takes no runtime parameters");
	immutable param0 = fnInfo.parameters[firstRtIdx];
	immutable wantsPtr = creek.types.typeOf(*state.types, param0).kind == creek.types.TypeKind.pointer;
	immutable argIsPtr = creek.types.typeOf(*state.types, arg0.typeId).kind == creek.types.TypeKind.pointer;
	if (!isArrow && wantsPtr && !argIsPtr) {
		immutable paramConst = (cast(ubyte) creek.types.typeOf(*state.types, param0).pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (arg0.isLvalue) {
			if (arg0.isConst && !paramConst)
				return creek.emit_state.failEmit(state, "cannot pass constant object to mutable pointer operator parameter");
			ubyte quals = 0;
			if (arg0.isConst) quals |= cast(ubyte) creek.types.PointerQualifiers.const_;
			if (arg0.isVolatile) quals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
			firstArgOut = creek.emit_state.EmittedValue(arg0.doirName, creek.types.makePointer(*state.types, arg0.typeId, cast(creek.types.PointerQualifiers) quals), false, false, true);
			return true;
		}
		immutable isMutableLambdaTemp = !arg0.isConst
			&& creek.types.typeOf(*state.types, arg0.typeId).specialRecord == creek.types.SpecialRecordKind.lambdaClosure;
		if (!paramConst && !isMutableLambdaTemp)
			return creek.emit_state.failEmit(state, "cannot pass rvalue temporary to mutable pointer operator parameter");
		immutable recDoir = creek.types.ensureDoirType(*state.types, arg0.typeId, state.typesBlock, *state.strings);
		immutable ptrQuals = paramConst ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none;
		immutable ptrType = creek.types.makePointer(*state.types, arg0.typeId, ptrQuals);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
		immutable slot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", recDoir);
		if (slot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", slot, arg0.doirName) == doir.core.strings.refused)
			return false;
		firstArgOut = creek.emit_state.EmittedValue(slot, ptrType, false, false, true);
		return true;
	}
	firstArgOut = creek.emit_expr.toRvalue(state, arg0);
	return firstArgOut.valid;
}

private creek.emit_state.EmittedValue applyLvalueReturnAttr(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym, const creek.emit_state.EmittedValue rawResult) {
	if (!rawResult.valid || rawResult.typeId == creek.types.invalidType)
		return rawResult;
	const retInfo = &creek.types.typeOf(*state.types, rawResult.typeId);
	if (retInfo.kind != creek.types.TypeKind.pointer) return rawResult;
	if (!sym.isLvalueReturn && retInfo.refKind != creek.types.RefKind.lvalueRef)
		return rawResult;
	immutable quals = cast(ubyte) retInfo.pointerQuals;
	auto lval = creek.emit_state.EmittedValue(
		rawResult.doirName, retInfo.inner, true, false, true,
		(quals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0,
		(quals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0);
	lval.isConst = (quals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	return lval;
}

private OperatorOutcome invokeOperatorCandidate(ref creek.emit_state.EmitState state, creek.emit_state.SymbolEntry* winner, const(creek.emit_state.EmittedValue)* arg0, creek.emit_ns.MemberAccessKind accessKind, const(creek.emit_state.EmittedValue)[] extraVals, const(ecrs.registry.EntityId)[] extraNodes, const(char)[] syntheticStr, bool hasSyntheticStr, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	creek.emit_state.EmittedValue firstArg;
	if (arg0 !is null && !prepareFirstOperatorArg(state, *arg0, winner.typeId, accessKind == creek.emit_ns.MemberAccessKind.arrow, firstArg))
		return OperatorOutcome.failed;

	if (winner.kind == creek.emit_state.SymbolKind.templateFunction) {
		fp.dynarray.DynamicArray!(creek.emit_state.EmittedValue) preVals;
		scope(exit) fp.dynarray.free(preVals);
		if (arg0 !is null && !fp.dynarray.pushBack(preVals, firstArg)) return OperatorOutcome.failed;
		foreach (extraVal; extraVals)
			if (!fp.dynarray.pushBack(preVals, extraVal)) return OperatorOutcome.failed;
		creek.emit_comptime.TemplateExtraArgs extra;
		extra.preEmitted = fp.dynarray.slice(preVals);
		extra.syntheticComptimeString = syntheticStr;
		extra.hasSyntheticString = hasSyntheticStr;
		immutable raw = creek.emit_comptime.emitTemplateFunctionCallWithArgs(state, *winner, extra, extraNodes, depth + 1);
		resultOut = applyLvalueReturnAttr(state, *winner, raw);
		return resultOut.valid ? OperatorOutcome.matched : OperatorOutcome.failed;
	}
	winner.wasReferenced = true;
	if (!winner.isDefined && !winner.doirMaterialized) {
		if (!creek.emit_state.materializeExternSymbol(state, *winner)) return OperatorOutcome.failed;
	}
	const calleeName = fp.string.size(winner.rootDoirName) > 0 ? fp.string.slice(winner.rootDoirName) : fp.string.slice(winner.doirName);
	immutable calleeId = doir.core.strings.intern(*state.strings, calleeName);
	immutable fnType = winner.typeId;
	if (creek.types.typeOf(*state.types, fnType).fnStage == creek.types.FunctionStage.alwaysComptime && !state.inComptimeExpr)
		return emitAlwaysComptimeOperatorCall(state, *winner, calleeId, fnType, arg0, extraNodes, depth + 1, resultOut);
	immutable fixedCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnType).parameters);
	immutable isVariadic = creek.types.typeOf(*state.types, fnType).variadic == creek.types.VariadicKind.variadic;

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	size_t paramIdx = 0;
	if (arg0 !is null) {
		immutable target0 = paramIdx < fixedCount ? creek.types.typeOf(*state.types, fnType).parameters[paramIdx++] : firstArg.typeId;
		immutable conv0 = creek.emit_state.emitConvertValue(state, firstArg, target0);
		if (conv0 == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv0)) return OperatorOutcome.failed;
	}
	immutable dtorMark = fp.dynarray.size(state.pendingCallDtors);
	scope(exit) creek.emit_cxx.discardPendingNonTrivialDtors(state, dtorMark);
	foreach (extraVal; extraVals) {
		immutable target = paramIdx < fixedCount ? creek.types.typeOf(*state.types, fnType).parameters[paramIdx++] : (isVariadic ? creek.types.defaultArgumentPromotion(*state.types, extraVal.typeId) : extraVal.typeId);
		immutable conv = creek.emit_lambda.convertArgPreservingFnRef(state, extraVal, target, ecrs.registry.invalidEntity, creek.emit_lambda.ArgConvertContext.callArg);
		if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv)) return OperatorOutcome.failed;
	}
	foreach (node; extraNodes) {
		immutable rawArg = creek.emit_expr.emitExpression(state, node, depth + 1);
		if (!rawArg.valid) return OperatorOutcome.failed;
		immutable conv = paramIdx < fixedCount
			? creek.emit_lambda.convertArgPreservingFnRef(state, rawArg, creek.types.typeOf(*state.types, fnType).parameters[paramIdx++], node, creek.emit_lambda.ArgConvertContext.callArg)
			: creek.emit_lambda.convertVariadicCallArg(state, rawArg, creek.types.typeOf(*state.types, fnType).variadic);
		if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv)) return OperatorOutcome.failed;
	}
	immutable retType = creek.types.typeOf(*state.types, fnType).inner;
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_op_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return OperatorOutcome.failed;
	if (!creek.emit_cxx.flushPendingNonTrivialDtors(state, dtorMark))
		return OperatorOutcome.failed;
	resultOut = applyLvalueReturnAttr(state, *winner, creek.emit_state.EmittedValue(resName, retType, false, isVoid, true));
	return OperatorOutcome.matched;
}

private OperatorOutcome emitAlwaysComptimeOperatorCall(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry winner, doir.core.strings.StringId calleeId, creek.types.TypeId fnType, const(creek.emit_state.EmittedValue)* arg0, const(ecrs.registry.EntityId)[] extraNodes, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	immutable fixedCount = fp.dynarray.size(fnInfo.parameters);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	size_t paramIdx = 0;
	if (arg0 !is null) {
		const recvInfo = &creek.types.typeOf(*state.types, arg0.typeId);
		if (recvInfo.specialRecord != creek.types.SpecialRecordKind.lambdaClosure || !recvInfo.lambdaCaptureless) {
			cast(void) creek.emit_state.failEmit(state, "calling a `constexpr` capturing lambda from runtime code requires a `constexpr` context");
			return OperatorOutcome.failed;
		}
		immutable target0 = fnInfo.parameters[paramIdx++];
		immutable target0Doir = creek.emit_state.emitTypeName(state, target0);
		immutable nullEnv = creek.emit_state.freshName(state, "_ctenv_");
		immutable doir.core.strings.StringId[0] noArgs;
		if (doir.core.builders.pushCall(state.activeBlock, nullEnv, target0Doir, doir.core.strings.intern(*state.strings, "std.pointers.null"), noArgs[]) == ecrs.registry.invalidEntity)
			return OperatorOutcome.failed;
		if (!fp.dynarray.pushBack(callArgs, nullEnv)) return OperatorOutcome.failed;
	}
	foreach (node; extraNodes) {
		immutable target = paramIdx < fixedCount ? fnInfo.parameters[paramIdx++] : creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		auto folded = creek.emit_types.evaluateComptimeOrFold(state, node, target, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind == creek.emit_types.ConstantKind.invalid) {
			cast(void) creek.emit_state.failEmit(state, "argument to `constexpr` lambda must be known at compile time");
			return OperatorOutcome.failed;
		}
		immutable savedPure = state.emitPureComptime;
		state.emitPureComptime = true;
		doir.core.strings.StringId argId = doir.core.strings.refused;
		if (folded.kind == creek.emit_types.ConstantKind.floating) {
			argId = creek.emit_state.emitRuntimeFloat(state, target, folded.floatValue, folded.rawFloatText);
		} else {
			immutable isNeg = creek.types.isSignedKind(creek.types.typeOf(*state.types, target).kind) && !folded.isUnsigned && folded.signedValue < 0;
			immutable mag = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
			argId = creek.emit_state.emitRuntimeInteger(state, target, mag, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
		}
		state.emitPureComptime = savedPure;
		if (argId == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, argId)) return OperatorOutcome.failed;
	}
	immutable retType = fnInfo.inner;
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	immutable compRes = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ct_op_");
	if (doir.core.builders.pushCall(state.activeBlock, compRes, retDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return OperatorOutcome.failed;
	if (isVoid || state.emitPureComptime) {
		resultOut = applyLvalueReturnAttr(state, winner, creek.emit_state.EmittedValue(compRes, retType, false, isVoid, true));
		return OperatorOutcome.matched;
	}
	immutable rtRes = creek.emit_state.emitUnaryCall(state, retDoir, "std.comptime_to_runtime", compRes);
	if (rtRes == doir.core.strings.refused) return OperatorOutcome.failed;
	resultOut = applyLvalueReturnAttr(state, winner, creek.emit_state.EmittedValue(rtRes, retType, false, false, true));
	return OperatorOutcome.matched;
}

private OperatorOutcome dispatchOperatorWithArgNodes(ref creek.emit_state.EmitState state, CandidateRef[] candidates, const(creek.emit_state.EmittedValue)* arg0, creek.emit_ns.MemberAccessKind accessKind, const(ecrs.registry.EntityId)[] argNodes, const(char)[] syntheticStr, bool hasSyntheticStr, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	fp.dynarray.DynamicArray!(creek.types.TypeId) argTypes;
	scope(exit) fp.dynarray.free(argTypes);
	fp.dynarray.DynamicArray!bool argStrs;
	scope(exit) fp.dynarray.free(argStrs);
	foreach (node; argNodes) {
		const raw = creek.emit_types.cstTrimmedText(state, node);
		immutable isStr = raw.length >= 2 && raw[0] == '"' && raw[$ - 1] == '"';
		immutable inferred = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, node, depth + 1));
		if (!fp.dynarray.pushBack(argTypes, inferred) || !fp.dynarray.pushBack(argStrs, isStr))
			return OperatorOutcome.failed;
	}
	size_t winnerIdx = 0;
	immutable sel = selectBestCandidate(state, candidates, arg0, accessKind, fp.dynarray.slice(argTypes), fp.dynarray.slice(argStrs), hasSyntheticStr, creek.types.invalidType, ConversionContext.implicit_, winnerIdx);
	if (sel != SelectResult.found) return sel == SelectResult.none ? OperatorOutcome.notApplicable : OperatorOutcome.failed;
	return invokeOperatorCandidate(state, candidates[winnerIdx].sym, arg0, accessKind, null, argNodes, syntheticStr, hasSyntheticStr, depth + 1, resultOut);
}

private creek.types.TypeId inferOperatorWithArgNodes(ref creek.emit_state.EmitState state, CandidateRef[] candidates, creek.types.TypeId receiverType, creek.emit_ns.MemberAccessKind accessKind, const(ecrs.registry.EntityId)[] argNodes, const(char)[] syntheticStr, bool hasSyntheticStr, size_t depth) @trusted {
	fp.dynarray.DynamicArray!(creek.types.TypeId) argTypes;
	scope(exit) fp.dynarray.free(argTypes);
	fp.dynarray.DynamicArray!bool argStrs;
	scope(exit) fp.dynarray.free(argStrs);
	foreach (node; argNodes) {
		const raw = creek.emit_types.cstTrimmedText(state, node);
		immutable isStr = raw.length >= 2 && raw[0] == '"' && raw[$ - 1] == '"';
		immutable inferred = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, node, depth + 1));
		if (!fp.dynarray.pushBack(argTypes, inferred) || !fp.dynarray.pushBack(argStrs, isStr))
			return creek.types.invalidType;
	}
	auto synthRecv = creek.emit_state.EmittedValue(doir.core.strings.unnamed, receiverType, true, false, true);
	size_t winnerIdx = 0;
	if (selectBestCandidate(state, candidates, &synthRecv, accessKind, fp.dynarray.slice(argTypes), fp.dynarray.slice(argStrs), hasSyntheticStr, creek.types.invalidType, ConversionContext.implicit_, winnerIdx) != SelectResult.found)
		return creek.types.invalidType;
	return inferCandidateReturnType(state, candidates[winnerIdx].sym, receiverType, accessKind, null, argNodes, syntheticStr, hasSyntheticStr, depth + 1);
}

private creek.types.TypeId inferCandidateReturnType(ref creek.emit_state.EmitState state, creek.emit_state.SymbolEntry* winner, creek.types.TypeId receiverType, creek.emit_ns.MemberAccessKind accessKind, const(creek.types.TypeId)[] extraPreTypes, const(ecrs.registry.EntityId)[] extraNodes, const(char)[] syntheticStr, bool hasSyntheticStr, size_t depth) @trusted {
	creek.types.TypeId retType = creek.types.invalidType;
	if (winner.kind == creek.emit_state.SymbolKind.templateFunction) {
		fp.dynarray.DynamicArray!(creek.types.TypeId) preTypes;
		scope(exit) fp.dynarray.free(preTypes);
		creek.types.TypeId recvArgType = receiverType;
		const fnInfo = &creek.types.typeOf(*state.types, winner.typeId);
		if (accessKind == creek.emit_ns.MemberAccessKind.dot && fp.dynarray.size(fnInfo.parameters) > 0) {
			immutable p0 = fnInfo.parameters[0];
			if (creek.types.typeOf(*state.types, p0).kind == creek.types.TypeKind.pointer
				&& creek.types.typeOf(*state.types, receiverType).kind != creek.types.TypeKind.pointer)
				recvArgType = creek.types.makePointer(*state.types, receiverType, creek.types.typeOf(*state.types, p0).pointerQuals);
		}
		if (!fp.dynarray.pushBack(preTypes, recvArgType)) return creek.types.invalidType;
		foreach (ty; extraPreTypes)
			if (!fp.dynarray.pushBack(preTypes, ty)) return creek.types.invalidType;
		creek.emit_comptime.TemplateExtraArgs extra;
		extra.preTypes = fp.dynarray.slice(preTypes);
		extra.syntheticComptimeString = syntheticStr;
		extra.hasSyntheticString = hasSyntheticStr;
		retType = creek.emit_comptime.inferTemplateFunctionCallWithTypes(state, *winner, extra, extraNodes, depth + 1);
	} else {
		retType = creek.types.typeOf(*state.types, winner.typeId).inner;
	}
	if (retType != creek.types.invalidType && winner.isLvalueReturn && creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.pointer)
		return creek.types.typeOf(*state.types, retType).inner;
	return retType;
}


// --- internal helpers: CST inspection for call, subscript, and prefix chains -

// bounded: `16`, collecting `argument_expression` children inside a call `postfix_suffix`
private void collectCallArgNodes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.argumentExpression)
			cast(void) fp.dynarray.pushBack(output, child);
		else if (rule != rules.expression && rule != rules.assignmentExpression)
			collectCallArgNodes(state, child, output, depth + 1);
	}
}

private void collectSubscriptIndexNodes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId subscriptSuffixNode, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output) @trusted {
	immutable exprNode = creek.emit_types.findDirectChild(state, subscriptSuffixNode, state.grammar.rules.expression);
	if (exprNode == ecrs.registry.invalidEntity) return;
	const exprChildren = parse.cst.childrenOf(*state.store, exprNode);
	if (exprChildren.length > 1) {
		foreach (child; exprChildren)
			cast(void) fp.dynarray.pushBack(output, child);
		return;
	}
	cast(void) fp.dynarray.pushBack(output, exprNode);
}

// bounded: `32`, unwrapping single-child expression wrappers to find a `postfix_expression`
private ecrs.registry.EntityId unwrapToPostfix(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return ecrs.registry.invalidEntity;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == state.grammar.rules.postfixExpression) return node;
	const children = parse.cst.childrenOf(*state.store, node);
	if (children.length == 1) return unwrapToPostfix(state, children[0], depth + 1);
	return ecrs.registry.invalidEntity;
}

private creek.types.TypeId inferPostfixPrefixType(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] prefixChildren, size_t depth) @trusted {
	if (prefixChildren.length == 0) return creek.types.invalidType;
	if (prefixChildren.length == 1) return creek.emit_types.inferExpressionType(state, prefixChildren[0], depth);
	return creek.emit_types.inferPostfixType(state, prefixChildren, depth);
}

private creek.emit_state.EmittedValue emitPostfixPrefixValue(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] prefixChildren, size_t depth) @trusted {
	if (prefixChildren.length == 0) return creek.emit_state.EmittedValue.init;
	if (prefixChildren.length == 1) return creek.emit_expr.emitExpression(state, prefixChildren[0], depth);
	return creek.emit_expr.emitPostfix(state, prefixChildren, depth);
}


// --- Law 7 error-propagation protocol (`operator error` + `operator or`) -----

/// Error probe return shape of a user-defined `operator error` protocol (`CK-ErrorProtocol`).
package enum ErrorProbeKind : ubyte {
	none = 0, /// Type does not implement `operator error`.
	bool_, /// `bool operator error(const Self *)` (no error payload).
	optionPayload, /// `creek::Option(E) operator error(const Self *)` (carries error payload `E`).
}

/// Discovered `operator error` + `operator or` protocol hooks on a Creek record type (`CK-ErrorProtocol`).
package struct ErrorProtocolInfo {
	ErrorProbeKind probeKind = ErrorProbeKind.none; /// Discovered `operator error` probe return shape.
	creek.emit_state.SymbolEntry* probeFn = null; /// Matched `operator error(const Self *)` / `(Self *)` probe; borrowed.
	creek.emit_state.SymbolEntry* unwrapConstFn = null; /// Optional `operator or(const Self *)` unwrapper; borrowed.
	creek.emit_state.SymbolEntry* unwrapMutFn = null; /// Optional `operator or(Self *)` mutable unwrapper; borrowed.
	creek.types.TypeId probeReturnType = creek.types.invalidType; /// Return type of `probeFn` (`bool` or `creek::Option(E)`).
	creek.types.TypeId errorPayloadType = creek.types.invalidType; /// Payload type `E` when `optionPayload`, else `invalidType`.
	creek.types.TypeId okValueType = creek.types.invalidType; /// Unwrapped success type (`void` when no `operator or` is defined).
}

private enum ReceiverMatch : ubyte {
	none = 0,
	mutablePtr,
	constOrValue,
}

private ReceiverMatch matchReceiverParam(ref const creek.types.TypeTable types, creek.types.TypeId paramType, creek.types.TypeId recordType) {
	if (paramType == recordType) return ReceiverMatch.constOrValue;
	const info = &creek.types.typeOf(types, paramType);
	if (info.kind != creek.types.TypeKind.pointer || info.inner != recordType) return ReceiverMatch.none;
	immutable isConst = (cast(ubyte) info.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	return isConst ? ReceiverMatch.constOrValue : ReceiverMatch.mutablePtr;
}

private creek.types.TypeId unwrapReturnTypeOf(ref const creek.types.TypeTable types, ref const creek.emit_state.SymbolEntry sym) {
	immutable retType = creek.types.typeOf(types, sym.typeId).inner;
	if (retType != creek.types.invalidType && sym.isLvalueReturn
		&& creek.types.typeOf(types, retType).kind == creek.types.TypeKind.pointer)
		return creek.types.typeOf(types, retType).inner;
	return retType;
}

/// Discovers `operator error` and optional `operator or` protocol hooks on `recordType` (`CK-ErrorProtocol`).
package ErrorProtocolInfo classifyErrorProtocol(ref creek.emit_state.EmitState state, creek.types.TypeId recordType) {
	ErrorProtocolInfo info;
	if (recordType == creek.types.invalidType || state.types is null) return info;
	if (creek.types.typeOf(*state.types, recordType).kind != creek.types.TypeKind.record) return info;

	fp.dynarray.DynamicArray!CandidateRef errCands;
	scope(exit) fp.dynarray.free(errCands);
	collectOperatorCandidates(state, "operatorerror", recordType, creek.types.invalidType, errCands);
	foreach (cand; fp.dynarray.slice(errCands)) {
		if (cand.sym is null || cand.sym.typeId == creek.types.invalidType) continue;
		const fnInfo = &creek.types.typeOf(*state.types, cand.sym.typeId);
		if (fnInfo.kind != creek.types.TypeKind.function_ || fp.dynarray.size(fnInfo.parameters) != 1) continue;
		immutable recvMatch = matchReceiverParam(*state.types, fnInfo.parameters[0], recordType);
		if (recvMatch == ReceiverMatch.none) continue;
		immutable isConstRecv = recvMatch == ReceiverMatch.constOrValue;
		immutable retType = fnInfo.inner;
		if (retType == creek.types.invalidType) continue;
		immutable retKind = creek.types.typeOf(*state.types, retType).kind;
		if (retKind == creek.types.TypeKind.bool_) {
			if (info.probeFn is null || isConstRecv) {
				info.probeKind = ErrorProbeKind.bool_;
				info.probeFn = cand.sym;
				info.probeReturnType = retType;
				info.errorPayloadType = creek.types.invalidType;
			}
			continue;
		}
		immutable optShape = creek.emit_slice.classifyTryWrapper(*state.types, retType);
		if (optShape.kind == creek.emit_slice.TryWrapperKind.option_) {
			const valVar = &creek.types.typeOf(*state.types, retType).variants[optShape.okIdx];
			immutable errPay = (valVar.hasPayload && !valVar.isVoidPayload)
				? valVar.payloadType
				: creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
			if (info.probeFn is null || isConstRecv) {
				info.probeKind = ErrorProbeKind.optionPayload;
				info.probeFn = cand.sym;
				info.probeReturnType = retType;
				info.errorPayloadType = errPay;
			}
		}
	}
	if (info.probeKind == ErrorProbeKind.none) return info;

	fp.dynarray.DynamicArray!CandidateRef orCands;
	scope(exit) fp.dynarray.free(orCands);
	collectOperatorCandidates(state, "operatoror", recordType, creek.types.invalidType, orCands);
	foreach (cand; fp.dynarray.slice(orCands)) {
		if (cand.sym is null || cand.sym.typeId == creek.types.invalidType) continue;
		const fnInfo = &creek.types.typeOf(*state.types, cand.sym.typeId);
		if (fnInfo.kind != creek.types.TypeKind.function_ || fp.dynarray.size(fnInfo.parameters) != 1) continue;
		immutable recvMatch = matchReceiverParam(*state.types, fnInfo.parameters[0], recordType);
		if (recvMatch == ReceiverMatch.none) continue;
		if (recvMatch == ReceiverMatch.constOrValue) info.unwrapConstFn = cand.sym;
		else info.unwrapMutFn = cand.sym;
	}
	auto repUnwrap = info.unwrapConstFn !is null ? info.unwrapConstFn : info.unwrapMutFn;
	info.okValueType = repUnwrap !is null
		? unwrapReturnTypeOf(*state.types, *repUnwrap)
		: creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	return info;
}

/// Invokes `proto.probeFn` (`operator error`) on `receiver`, returning `bool` or `creek::Option(E)`.
package creek.emit_state.EmittedValue emitErrorProtocolProbe(ref creek.emit_state.EmitState state, ref const ErrorProtocolInfo proto, const creek.emit_state.EmittedValue receiver, size_t depth) @trusted {
	creek.emit_state.EmittedValue result;
	if (proto.probeFn is null) return result;
	immutable outcome = invokeOperatorCandidate(state, cast(creek.emit_state.SymbolEntry*) proto.probeFn, &receiver, creek.emit_ns.MemberAccessKind.dot, null, null, null, false, depth, result);
	return outcome == OperatorOutcome.matched ? result : creek.emit_state.EmittedValue.init;
}

/// Invokes `operator or` on `receiver` (preserving `[[creek::lvalue]]` when defined), or yields `void` when omitted.
package creek.emit_state.EmittedValue emitErrorProtocolUnwrap(ref creek.emit_state.EmitState state, ref const ErrorProtocolInfo proto, const creek.emit_state.EmittedValue receiver, size_t depth) @trusted {
	auto chosen = (!receiver.isConst && receiver.isLvalue && proto.unwrapMutFn !is null)
		? proto.unwrapMutFn
		: (proto.unwrapConstFn !is null ? proto.unwrapConstFn : proto.unwrapMutFn);
	if (chosen is null)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	creek.emit_state.EmittedValue result;
	immutable outcome = invokeOperatorCandidate(state, cast(creek.emit_state.SymbolEntry*) chosen, &receiver, creek.emit_ns.MemberAccessKind.dot, null, null, null, false, depth, result);
	return outcome == OperatorOutcome.matched ? result : creek.emit_state.EmittedValue.init;
}

/// Invokes a constructor-form `targetType operator error([errVal])` for bare `or return` propagation (`CK-ErrorProtocol`).
package creek.emit_state.EmittedValue emitErrorProtocolFromError(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, const(creek.emit_state.EmittedValue)* errVal, size_t depth) @trusted {
	creek.emit_state.EmittedValue result;
	if (targetType == creek.types.invalidType) return result;
	fp.dynarray.DynamicArray!CandidateRef cands;
	scope(exit) fp.dynarray.free(cands);
	collectOperatorCandidates(state, "operatorerror", targetType, errVal !is null ? errVal.typeId : creek.types.invalidType, cands);
	creek.emit_state.SymbolEntry* exactWinner = null;
	creek.emit_state.SymbolEntry* convWinner = null;
	immutable wantParams = errVal is null ? 0 : 1;
	foreach (cand; fp.dynarray.slice(cands)) {
		if (cand.sym is null || cand.sym.typeId == creek.types.invalidType) continue;
		const fnInfo = &creek.types.typeOf(*state.types, cand.sym.typeId);
		if (fnInfo.kind != creek.types.TypeKind.function_ || fnInfo.inner != targetType) continue;
		if (fp.dynarray.size(fnInfo.parameters) != wantParams) continue;
		if (wantParams == 0) {
			exactWinner = cand.sym;
			break;
		}
		immutable paramType = fnInfo.parameters[0];
		if (paramType == errVal.typeId) {
			exactWinner = cand.sym;
			break;
		}
		immutable pk = creek.types.typeOf(*state.types, paramType).kind;
		immutable ek = creek.types.typeOf(*state.types, errVal.typeId).kind;
		if ((creek.types.isIntegerKind(pk) || creek.types.isFloatKind(pk))
			&& (creek.types.isIntegerKind(ek) || creek.types.isFloatKind(ek)))
			convWinner = cand.sym;
	}
	auto chosen = exactWinner !is null ? exactWinner : convWinner;
	if (chosen is null) return result;
	creek.emit_state.EmittedValue[1] extraBuf;
	const(creek.emit_state.EmittedValue)[] extraSlice = null;
	if (errVal !is null) {
		extraBuf[0] = *errVal;
		extraSlice = extraBuf[0 .. 1];
	}
	immutable outcome = invokeOperatorCandidate(state, chosen, null, creek.emit_ns.MemberAccessKind.dot, extraSlice, null, null, false, depth, result);
	return outcome == OperatorOutcome.matched ? result : creek.emit_state.EmittedValue.init;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Operator name recognition and DOIR identifier sanitization cover standard C++ and Creek operators.
	assert(isOperatorName("operator+"), "operator+ should be recognized");
	assert(isOperatorName("operator[]"), "operator[] should be recognized");
	assert(isOperatorName("operator[]="), "operator[]= should be recognized");
	assert(isOperatorName("operator<=>"), "operator<=> should be recognized");
	assert(isOperatorName("operator@conv"), "operator@conv should be recognized");
	assert(!isOperatorName("operator"), "bare operator should not match");
	assert(!isOperatorName("op"), "plain identifier should not match");
	assert(sanitizeDoirOperatorLeaf("operator+") == "_ck_op_pl", "operator+ leaf mismatch");
	assert(sanitizeDoirOperatorLeaf("operator<=>") == "_ck_op_ss", "operator<=> leaf mismatch");
	assert(sanitizeDoirOperatorLeaf("operator[]=") == "_ck_op_ix_eq", "operator[]= leaf mismatch");
	assert(sanitizeDoirOperatorLeaf("operator@conv") == "_ck_op_conv", "operator@conv leaf mismatch");
}
