/// CST-to-C23 type specifier, declarator, literal, and constant-expression resolution over `libparse` ECRS CSTs (`creek.spec.md` §3–4).
module creek.emit_types;

static import creek.comptime_eval;
static import creek.driver;
static import creek.emit_attr;
static import creek.emit_compiles;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_error;
static import creek.emit_expr;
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
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;
static import fp.string.numbers;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Category of a Phase-2 member deferred until after record layout completion (`CK-TypeNamespace`).
enum DeferredMemberKind : ubyte {
	functionDef, /// Free function definition (`{ ... }` or `=> expr;`).
	conversionDecl, /// Conversion operator declaration or definition (`operator TargetType(...)`, `CK-Operator`).
	declaration, /// Function prototype, `static`, or `extern` member declaration.
	memberProto, /// Plain `specifier_qualifier_list member_declarator_list ';'` function prototype.
	unittestDecl, /// Embedded `unittest` block inside a type body.
	languageBlk, /// Embedded `language "..." { ... }` block inside a type body.
	staticAssert, /// `static_assert(...)` evaluated once `sizeof(Self)` is complete.
}

/// One Phase-2 CST member queued during Phase-1 layout collection of a Creek `struct`/`union` (`CK-TypeNamespace`).
struct DeferredTypeMember {
	ecrs.registry.EntityId node = ecrs.registry.invalidEntity; /// CST node to lower in Phase 2.
	DeferredMemberKind kind = DeferredMemberKind.declaration; /// Phase-2 dispatch category.
}

/// Hint indicating whether an outer declaration carries attributes targeting an `enum` definition.
enum EnumAttrHint : ubyte {
	plain, /// No outer declaration attributes targeting this `enum`.
	attributed, /// Outer declaration attributes target this `enum`; give it a distinct DOIR type copy.
}

/// Result of resolving a `declaration_specifiers` or `specifier_qualifier_list` CST node.
struct DeclSpecResult {
	creek.types.TypeId baseType = creek.types.invalidType; /// Resolved base C23 type.
	size_t alignBytes = 0; /// Explicit minimum byte alignment from `alignas(...)`, or `0` for natural alignment.
	bool isTypedef = false; /// True if `typedef` appeared in the specifiers.
	bool isExtern = false; /// True if `extern` appeared in the specifiers.
	bool isStatic = false; /// True if `static` appeared in the specifiers.
	bool isRegister = false; /// True if `register` appeared in the specifiers (enables pure DOIR SSA binding for `register const`).
	bool isExport = false; /// True if `export` / `_Export` appeared in the specifiers (`CK-Export`).
	bool isInline = false; /// True if `inline` appeared in the specifiers.
	bool isNoreturn = false; /// True if `_Noreturn` appeared in the specifiers.
	bool isConst = false; /// True if `const` appeared in the specifiers.
	bool isVolatile = false; /// True if `volatile` appeared in the specifiers.
	bool isAtomic = false; /// True if `_Atomic` appeared in the specifiers.
	bool isThreadLocal = false; /// True if `thread_local` / `_Thread_local` appeared in the specifiers.
	bool isConstexpr = false; /// True if `constexpr` appeared in the specifiers.
	bool isComptime = false; /// True if `constexpr` appeared in Creek mode.
	bool isAuto = false; /// True if C23 `auto` appeared in the specifiers.
	ubyte autoSliceDepth = 0; /// Count of `[]` slice suffixes attached to `auto` (`auto[]`, `const auto[]`).
	bool[4] autoSliceConst = [false, false, false, false]; /// Per-layer element constness for `auto[]` suffixes.
	bool hasTypeSpec = false; /// True if an explicit type specifier (scalar, typedef, record, enum, or `typeof`) appeared.
	bool ok = false; /// True when specifiers resolved cleanly.
	doir.core.strings.StringId[8] typeofVlaDims = [doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed]; /// Inherited runtime VLA dimensions when `typeof(vla)` resolves a local VLA.
	creek.types.TypeId typeofVlaElemType = creek.types.invalidType; /// Leaf element type when `typeof(vla)` resolves a local VLA.
	doir.core.strings.StringId typeofVlaSizeName = doir.core.strings.unnamed; /// Inherited byte-size SSA binding when `typeof(vla)` resolves a local VLA.
	ubyte typeofVlaDimCount = 0; /// Non-zero when `typeof(...)` resolved a runtime VLA (`1..8`).
}

/// One array dimension parsed from a declarator (`staticCount > 0` for fixed dims, `runtimeExpr != invalidEntity` for VLA dims).
struct ArrayDimSpec {
	size_t staticCount = 0; /// Compile-time element count (`0` when runtime or incomplete).
	ecrs.registry.EntityId runtimeExpr = ecrs.registry.invalidEntity; /// Runtime length expression CST entity for VLA dims.
}

/// Controls whether explicit `[0]` array declarators are accepted (GNU zero-length arrays inside `struct`/`union` records).
enum ZeroArrayPolicy : ubyte {
	forbid, /// Reject `[0]` array declarators per strict ISO C23.
	allowInRecord, /// Accept GNU zero-length `[0]` arrays inside `struct`/`union` member declarations.
}

/// Result of resolving a `declarator` or `abstract_declarator` CST node.
/// Release with `scope(exit) freeDeclarator(result)`.
struct DeclaratorResult {
	fp.string.String name; /// Declared identifier (empty for abstract declarators); owned.
	creek.types.TypeId fullType = creek.types.invalidType; /// Complete C23 type including pointers, arrays, and function signatures.
	fp.dynarray.DynamicArray!(fp.string.String) parameterNames; /// Parameter identifiers for function declarators; owned.
	fp.dynarray.DynamicArray!(creek.types.ParamStage) paramStages; /// Per-parameter comptime/deduced stages; owned.
	fp.dynarray.DynamicArray!bool paramIsConst; /// Per-parameter top-level immutability inside the function body (`CK-AlwaysConstant`); owned.
	fp.dynarray.DynamicArray!(creek.types.PointerQualifiers) paramQuals; /// Per-parameter `volatile`/`_Atomic` qualifiers; owned.
	fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo) paramDefaults; /// Per-parameter default initializers (`F-Default`); owned.
	ecrs.registry.EntityId vlaLengthExpr = ecrs.registry.invalidEntity; /// Outermost runtime array-length expression CST entity for 1D VLAs.
	ArrayDimSpec[8] vlaDims; /// Outermost-to-innermost VLA dimensions when `vlaDimCount > 0`.
	creek.types.TypeId vlaLeafType = creek.types.invalidType; /// Leaf element type below `vlaDims[0 .. vlaDimCount]`.
	ubyte vlaDimCount = 0; /// Count of active VLA dimensions (`0` for non-VLA declarators).
	creek.types.PointerQualifiers topQuals = creek.types.PointerQualifiers.none; /// Top-level `volatile`/`_Atomic` qualifiers on the declared object.
	bool isExplicitZeroArray = false; /// True when the outermost declarator used GNU explicit `[0]`.
	bool ok = false; /// True when declarator resolved cleanly.
}

/// Converts `volatile` and `_Atomic` flags on `spec` into a `PointerQualifiers` bitmask.
///
/// Params:
///   spec = Resolved declaration specifiers.
///
/// Returns: Combined `PointerQualifiers` flags.
///
/// Examples:
/// ---
/// static import creek.types;
/// DeclSpecResult spec;
/// spec.isVolatile = true;
/// assert(specQualifiers(spec) == creek.types.PointerQualifiers.volatile_);
/// ---
creek.types.PointerQualifiers specQualifiers(ref const DeclSpecResult spec) @safe {
	ubyte bits = 0;
	if (spec.isVolatile) bits |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
	if (spec.isAtomic) bits |= cast(ubyte) creek.types.PointerQualifiers.atomic_;
	if (spec.isConst) bits |= cast(ubyte) creek.types.PointerQualifiers.const_;
	return cast(creek.types.PointerQualifiers) bits;
}

/// Computes whether a binding with outermost declarator qualifiers `topQuals` is `const`.
///
/// Params:
///   state = Emitter state.
///   topQuals = Outermost declarator qualifiers.
///
/// Returns: True when the binding is `const`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(isConstBinding(state, creek.types.PointerQualifiers.const_));
/// assert(!isConstBinding(state, creek.types.PointerQualifiers.none));
/// ---
bool isConstBinding(ref const creek.emit_state.EmitState state, creek.types.PointerQualifiers topQuals) {
	return (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
}

/// Maps outermost declarator qualifiers on a struct/union member to its `FieldMutability`.
///
/// Params:
///   topQuals = Outermost declarator qualifiers on the member field.
///
/// Returns: `FieldMutability.constant_` or `FieldMutability.inherited`.
///
/// Examples:
/// ---
/// static import creek.types;
/// assert(fieldMutabilityOf(creek.types.PointerQualifiers.none) == creek.types.FieldMutability.inherited);
/// assert(fieldMutabilityOf(creek.types.PointerQualifiers.const_) == creek.types.FieldMutability.constant_);
/// ---
creek.types.FieldMutability fieldMutabilityOf(creek.types.PointerQualifiers topQuals) @safe {
	if ((cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0)
		return creek.types.FieldMutability.constant_;
	return creek.types.FieldMutability.inherited;
}

/// Kind of constant value produced by `evaluateConstantExpr`.
enum ConstantKind : ubyte {
	invalid, /// Expression is not a compile-time constant.
	integer, /// 64-bit signed or unsigned integer constant.
	floating, /// IEEE-754 double constant.
	stringBytes, /// Decoded C string literal constant.
	nullPointer, /// Constant null pointer (`(void *)0` or `nullptr`).
}

/// Compile-time value folded directly from a `libparse` CST expression (used for enums, array bounds, and Tier 1 macro promotion).
/// Release with `scope(exit) freeConstantValue(val)`.
struct ConstantValue {
	long signedValue = 0; /// Integer bit pattern (unsigned when `isUnsigned` is true).
	double floatValue = 0.0; /// Floating value when `kind == ConstantKind.floating`.
	const(char)[] rawFloatText; /// Stripped floating literal digits slice (borrowed for `f80` precision).
	const(char)[] rawIntDigits; /// Stripped integer literal digits slice (borrowed for wide `wb` literals > 64 bits).
	fp.string.String textValue; /// Decoded string bytes when `kind == ConstantKind.stringBytes`; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical C23 type of this constant.
	ConstantKind kind = ConstantKind.invalid; /// Constant category.
	uint intRadix = 10; /// Radix (`2`, `8`, `10`, `16`) of `rawIntDigits`.
	bool isUnsigned = false; /// True for unsigned integer constants.
	bool isImaginary = false; /// True for imaginary floating-point literals such as `1.0iF`.
	bool isWideIntLiteral = false; /// True when the literal exceeded 64 bits (`wb`/`uwb`).
	bool isWideNegated = false; /// True when unary `-` was applied to a wide `_BitInt` literal.
}


// --- lifecycle ---------------------------------------------------------------

/// Releases owned strings inside `result`.
///
/// Params:
///   result = Declarator resolution result to release.
///
/// Examples:
/// ---
/// DeclaratorResult result;
/// freeDeclarator(result);
/// assert(!result.ok);
/// ---
void freeDeclarator(ref DeclaratorResult result) {
	fp.string.free(result.name);
	foreach (ref item; fp.dynarray.slice(result.parameterNames))
		fp.string.free(item);
	fp.dynarray.free(result.parameterNames);
	fp.dynarray.free(result.paramStages);
	fp.dynarray.free(result.paramIsConst);
	fp.dynarray.free(result.paramQuals);
	fp.dynarray.free(result.paramDefaults);
	result = DeclaratorResult.init;
}

/// Releases owned string bytes inside `value`.
///
/// Params:
///   value = Constant evaluation result to release.
///
/// Examples:
/// ---
/// ConstantValue value;
/// freeConstantValue(value);
/// assert(value.kind == ConstantKind.invalid);
/// ---
void freeConstantValue(ref ConstantValue value) {
	fp.string.free(value.textValue);
	value = ConstantValue.init;
}


// --- CST text and node helpers -----------------------------------------------

/// Returns the trimmed UTF-8 slice covered by `node` inside `state`'s active CST document.
///
/// Params:
///   state = Emitter state holding `store` and `cstRoot`.
///   node = CST entity id.
///
/// Returns: Trimmed borrowed slice from `DocumentSource`.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "42", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// assert(cstTrimmedText(state, parsed.root) == "42");
/// ---
const(char)[] cstTrimmedText(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const raw = parse.cst.textOf(*state.store, state.cstRoot, node);
	size_t start = 0;
	while (start < raw.length && isSpaceByte(raw[start])) ++start;
	size_t end = raw.length;
	while (end > start && isSpaceByte(raw[end - 1])) --end;
	return raw[start .. end];
}

/// Finds the first direct child of `parent` whose CST rule equals `ruleId`, or `invalidEntity`.
///
/// Params:
///   state = Emitter state.
///   parent = Parent CST node entity.
///   ruleId = Target `parse.grammar.RuleId`.
///
/// Returns: Matching child entity id, or `ecrs.registry.invalidEntity`.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "42", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// assert(findDirectChild(state, parsed.root, grammar.rules.expression) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId findDirectChild(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId parent, parse.grammar.RuleId ruleId) @trusted {
	foreach (child; parse.cst.childrenOf(*state.store, parent))
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == ruleId) return child;
	return ecrs.registry.invalidEntity;
}

/// Returns canonical symbolic operator spelling for `opText`.
package const(char)[] normalizeOperatorToken(const(char)[] opText) @safe {
	if (opText == "_Error") return "error";
	if (opText == "_Or") return "or";
	return opText;
}

/// Returns the direct `Identifier` or Creek-keyword `RawIdentifier` child of a `.member` / `->member` postfix suffix.
package ecrs.registry.EntityId findMemberIdent(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId suffix) @trusted {
	immutable ident = findDirectChild(state, suffix, state.grammar.rules.identifier);
	return ident != ecrs.registry.invalidEntity ? ident : findDirectChild(state, suffix, state.grammar.rules.rawIdentifier);
}

/// Returns the trimmed identifier text of an `Identifier` or `qualified_identifier` CST node.
///
/// Params:
///   state = Emitter state.
///   node = `Identifier` or `qualified_identifier` CST node.
///
/// Returns: Trimmed identifier text.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "foo", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// assert(extractIdentifierText(state, parsed.root) == "foo");
/// ---
const(char)[] extractIdentifierText(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const raw = cstTrimmedText(state, node);
	size_t end = 0;
	size_t parenDepth = 0;
	while (end < raw.length) {
		if (raw[end] == '(') ++parenDepth;
		else if (raw[end] == ')' && parenDepth > 0) --parenDepth;
		else if (parenDepth == 0 && isSpaceByte(raw[end])) break;
		++end;
	}
	return raw[0 .. end];
}


// --- declaration specifiers & declarators ------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, nested struct/enum/function-type specifiers
/// Resolves a `declaration_specifiers` or `specifier_qualifier_list` CST node into its base C23 type and storage classes.
///
/// Params:
///   state = Emitter state.
///   specNode = CST node for `declaration_specifiers` or `specifier_qualifier_list`.
///   depth = Recursion depth counter.
///   enumAttrHint = Whether an enclosing attribute-bearing tag-only declaration targets an `enum`.
///
/// Returns: `DeclSpecResult` with `ok == true` on success.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "unsigned long", creek.syntax.grammar.GrammarEntry.standaloneTypeName);
/// state.cstRoot = parsed.root;
/// immutable tn = findDirectChild(state, parsed.root, grammar.rules.typeName);
/// assert(resolveTypeName(state, tn) == creek.types.builtinType(types, creek.types.TypeKind.ulong_));
/// ---
DeclSpecResult resolveDeclSpecifiers(ref creek.emit_state.EmitState state, ecrs.registry.EntityId specNode, size_t depth = 0, EnumAttrHint enumAttrHint = EnumAttrHint.plain) @trusted {
	DeclSpecResult result;
	if (depth >= creek.emit_state.maxEmitDepth) return result;

	immutable savedExport = state.inExportedScope;
	if (specNode != ecrs.registry.invalidEntity && specHasExportKeyword(state, specNode, 0))
		state.inExportedScope = true;
	scope(exit) state.inExportedScope = savedExport;

	ScalarSpecAccumulator accum;
	if (!collectSpecifiers(state, specNode, result, accum, depth + 1, enumAttrHint)) return result;
	if (result.isExport && result.isStatic) {
		cast(void) creek.emit_state.failEmit(state, "cannot combine `export` and `static` on the same declaration");
		return DeclSpecResult.init;
	}

	if (accum.explicitType != creek.types.invalidType) {
		result.baseType = creek.emit_attr.applyTypeUseAttributes(state, specNode, accum.explicitType, depth + 1, creek.emit_attr.TypeUseAttrMode.specOnly);
		result.hasTypeSpec = true;
		result.ok = result.baseType != creek.types.invalidType;
		if (result.ok && !applyTypeBrackets(state, specNode, result, depth + 1)) result.ok = false;
		return result;
	}
	result.hasTypeSpec = hasAnyScalarSpec(accum);
	result.baseType = finalizeScalarSpec(state, accum);
	if (result.baseType != creek.types.invalidType)
		result.baseType = creek.emit_attr.applyTypeUseAttributes(state, specNode, result.baseType, depth + 1, creek.emit_attr.TypeUseAttrMode.specOnly);
	result.ok = result.baseType != creek.types.invalidType;
	if (result.ok && (result.hasTypeSpec || result.isAuto) && !applyTypeBrackets(state, specNode, result, depth + 1))
		result.ok = false;
	return result;
}

/// Applies trailing `[]` slice and `[N]` fixed-array `type_brackets` suffixes to `result`.
package bool applyTypeBrackets(ref creek.emit_state.EmitState state, ecrs.registry.EntityId specNode, ref DeclSpecResult result, size_t depth) @trusted {
	if (specNode == ecrs.registry.invalidEntity || state.grammar is null) return true;
	const rules = &state.grammar.rules;
	fp.dynarray.DynamicArray!size_t pendingDims;
	scope(exit) fp.dynarray.free(pendingDims);
	foreach (child; parse.cst.childrenOf(*state.store, specNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.pointer) break;
		ecrs.registry.EntityId bracketNode = ecrs.registry.invalidEntity;
		if (childRule == rules.typeBrackets) {
			const kids = parse.cst.childrenOf(*state.store, child);
			if (kids.length > 0) bracketNode = kids[0];
		} else if (childRule == rules.sliceTypeBrackets || childRule == rules.arrayTypeBrackets) {
			bracketNode = child;
		}
		if (bracketNode == ecrs.registry.invalidEntity) continue;
		immutable bRule = parse.cst.syntaxNodeOf(*state.store, bracketNode).ruleId;
		if (bRule == rules.arrayTypeBrackets) {
			if (!collectOneArrayTypeBracket(state, bracketNode, pendingDims, result, depth))
				return false;
		} else if (bRule == rules.sliceTypeBrackets) {
			if (!flushPendingArrayDims(state, pendingDims, result)) return false;
			applyOneSliceTypeBracket(state, bracketNode, result);
		}
	}
	return flushPendingArrayDims(state, pendingDims, result);
}

private bool collectOneArrayTypeBracket(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bracketNode, ref fp.dynarray.DynamicArray!size_t pendingDims, ref DeclSpecResult result, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable exprNode = findDirectChild(state, bracketNode, rules.assignmentExpression);
	auto evaluated = evaluateConstantExpr(state, exprNode, depth + 1);
	scope(exit) freeConstantValue(evaluated);
	if (evaluated.kind != ConstantKind.integer || evaluated.signedValue <= 0)
		return creek.emit_state.failEmit(state, "prefix array type `T[N]` requires a positive compile-time constant length");
	if (!fp.dynarray.pushBack(pendingDims, cast(size_t) evaluated.signedValue))
		return creek.emit_state.failEmit(state, "out of memory recording prefix array dimension");
	foreach (sub; parse.cst.childrenOf(*state.store, bracketNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, sub).ruleId == rules.typeQualifier) {
			const qWord = extractIdentifierText(state, sub);
			if (qWord == "const" || qWord == "__const" || qWord == "__const__")
				result.isConst = true;
		}
	}
	return true;
}

private bool flushPendingArrayDims(ref creek.emit_state.EmitState state, ref fp.dynarray.DynamicArray!size_t pendingDims, ref DeclSpecResult result) {
	immutable dimCount = fp.dynarray.size(pendingDims);
	if (dimCount == 0) return true;
	if (result.isAuto && !result.hasTypeSpec)
		return creek.emit_state.failEmit(state, "prefix array brackets `[N]` cannot be applied directly to `auto`; use `constexpr type T` with `T[N]`");
	immutable elemMut = result.isConst ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
	for (size_t index = dimCount; index-- > 0; ) {
		result.baseType = creek.types.makeArray(*state.types, result.baseType, pendingDims[index], elemMut);
		if (result.baseType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "out of memory building prefix array type");
	}
	fp.dynarray.clear(pendingDims);
	return true;
}

private void applyOneSliceTypeBracket(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bracketNode, ref DeclSpecResult result) @trusted {
	const rules = &state.grammar.rules;
	if (result.hasTypeSpec && result.isComptime && creek.types.typeOf(*state.types, result.baseType).kind == creek.types.TypeKind.char_) {
		result.baseType = creek.types.makeComptimeString(*state.types);
		return;
	}
	immutable elemConst = result.isConst;
	if (result.isAuto && !result.hasTypeSpec) {
		if (result.autoSliceDepth < result.autoSliceConst.length)
			result.autoSliceConst[result.autoSliceDepth++] = elemConst;
	} else {
		immutable elemMut = elemConst ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
		result.baseType = creek.types.makeSlice(*state.types, result.baseType, elemMut);
	}
	result.isConst = false;
	foreach (sub; parse.cst.childrenOf(*state.store, bracketNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, sub).ruleId == rules.typeQualifier) {
			const qWord = extractIdentifierText(state, sub);
			if (qWord == "const" || qWord == "__const" || qWord == "__const__")
				result.isConst = true;
		}
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning declaration specifiers for `export` / `_Export`
private bool specHasExportKeyword(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.storageClassSpecifier) {
		const word = extractIdentifierText(state, node);
		return word == "export" || word == "_Export";
	}
	if (rule == rules.structOrUnionSpecifier || rule == rules.enumSpecifier || rule == rules.enumStructSpecifier || rule == rules.typeofSpecifier)
		return false;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (specHasExportKeyword(state, child, depth + 1)) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, nested pointer/array/function declarators
/// Resolves a `declarator` or `abstract_declarator` CST node around `baseType`.
///
/// Params:
///   state = Emitter state.
///   declNode = `declarator` or `abstract_declarator` CST entity.
///   baseType = Underlying type from `resolveDeclSpecifiers`.
///   depth = Recursion depth counter.
///   baseQuals = Pointee or object `volatile`/`_Atomic` qualifiers from `declaration_specifiers`.
///   zeroPolicy = Whether explicit `[0]` array declarators are permitted (inside `struct`/`union` members).
///
/// Returns: Owned `DeclaratorResult`; release with `freeDeclarator`.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "const char *", creek.syntax.grammar.GrammarEntry.standaloneTypeName);
/// state.cstRoot = parsed.root;
/// immutable tn = findDirectChild(state, parsed.root, grammar.rules.typeName);
/// immutable ptr = resolveTypeName(state, tn);
/// assert(creek.types.typeOf(types, ptr).kind == creek.types.TypeKind.pointer);
/// ---
DeclaratorResult resolveDeclarator(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, creek.types.TypeId baseType, size_t depth = 0, creek.types.PointerQualifiers baseQuals = creek.types.PointerQualifiers.none, ZeroArrayPolicy zeroPolicy = ZeroArrayPolicy.forbid) @trusted {
	DeclaratorResult result;
	if (depth >= creek.emit_state.maxEmitDepth || baseType == creek.types.invalidType) return result;

	creek.types.TypeId current = baseType;
	auto pendingQuals = baseQuals;
	if (!applyPointerAndBracketChildren(state, declNode, current, pendingQuals, depth + 1, BracketScanMode.allChildren))
		return result;
	ecrs.registry.EntityId directNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, declNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == state.grammar.rules.directDeclarator || rule == state.grammar.rules.directAbstractDeclarator)
			directNode = child;
	}
	if (directNode == ecrs.registry.invalidEntity) {
		result.fullType = current;
		result.topQuals = pendingQuals;
		result.ok = true;
		return result;
	}
	return resolveDirectDeclarator(state, directNode, current, depth + 1, pendingQuals, zeroPolicy);
}

/// Controls whether `applyPointerAndBracketChildren` processes `type_brackets` appearing before the first `pointer` child.
package enum BracketScanMode : ubyte {
	allChildren,
	afterFirstPointer,
}

/// Applies `pointer` and `type_brackets` (`[]`, `[N]`) children of `containerNode` in exact source order, updating `current` and `pendingQuals`.
package bool applyPointerAndBracketChildren(ref creek.emit_state.EmitState state, ecrs.registry.EntityId containerNode, ref creek.types.TypeId current, ref creek.types.PointerQualifiers pendingQuals, size_t depth, BracketScanMode scanMode = BracketScanMode.allChildren) @trusted {
	const rules = &state.grammar.rules;
	fp.dynarray.DynamicArray!size_t pendingDims;
	scope(exit) fp.dynarray.free(pendingDims);
	bool seenPointer = scanMode == BracketScanMode.allChildren;
	foreach (child; parse.cst.childrenOf(*state.store, containerNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.pointer) {
			if (!flushPointerArrayDims(state, pendingDims, current, pendingQuals)) return false;
			current = applyPointerStars(state, child, current, pendingQuals);
			if (current == creek.types.invalidType) return false;
			seenPointer = true;
			continue;
		}
		if (!seenPointer) continue;
		ecrs.registry.EntityId bracketNode = ecrs.registry.invalidEntity;
		if (rule == rules.typeBrackets) {
			const kids = parse.cst.childrenOf(*state.store, child);
			if (kids.length > 0) bracketNode = kids[0];
		} else if (rule == rules.sliceTypeBrackets || rule == rules.arrayTypeBrackets) {
			bracketNode = child;
		}
		if (bracketNode == ecrs.registry.invalidEntity) continue;
		immutable bRule = parse.cst.syntaxNodeOf(*state.store, bracketNode).ruleId;
		if (bRule == rules.arrayTypeBrackets) {
			DeclSpecResult brSpec;
			brSpec.baseType = current;
			brSpec.hasTypeSpec = true;
			brSpec.isConst = (cast(ubyte) pendingQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
			if (!collectOneArrayTypeBracket(state, bracketNode, pendingDims, brSpec, depth)) return false;
			if (brSpec.isConst) pendingQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) pendingQuals | cast(ubyte) creek.types.PointerQualifiers.const_);
		} else if (bRule == rules.sliceTypeBrackets) {
			if (!flushPointerArrayDims(state, pendingDims, current, pendingQuals)) return false;
			DeclSpecResult brSpec;
			brSpec.baseType = current;
			brSpec.hasTypeSpec = true;
			brSpec.isConst = (cast(ubyte) pendingQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
			applyOneSliceTypeBracket(state, bracketNode, brSpec);
			current = brSpec.baseType;
			pendingQuals = brSpec.isConst ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none;
		}
	}
	return flushPointerArrayDims(state, pendingDims, current, pendingQuals);
}

private bool flushPointerArrayDims(ref creek.emit_state.EmitState state, ref fp.dynarray.DynamicArray!size_t pendingDims, ref creek.types.TypeId current, creek.types.PointerQualifiers pendingQuals) {
	immutable dimCount = fp.dynarray.size(pendingDims);
	if (dimCount == 0) return true;
	immutable elemMut = (cast(ubyte) pendingQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0
		? creek.types.ArrayElementMutability.constant_
		: creek.types.ArrayElementMutability.mutable_;
	for (size_t index = dimCount; index-- > 0; ) {
		current = creek.types.makeArray(*state.types, current, pendingDims[index], elemMut);
		if (current == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "out of memory building pointer-array type");
	}
	fp.dynarray.clear(pendingDims);
	return true;
}

/// Resolves a Creek conversion operator's `conversion_type_name` and `function_declarator_suffix` into a `DeclaratorResult` named `"operator@conv"` (`CK-Operator`).
///
/// Params:
///   state = Emitter state.
///   convTypeNode = `conversion_type_name` CST entity (`specifier_qualifier_list pointer?`).
///   fnSuffixNode = `function_declarator_suffix` CST entity (`(params)`).
///   depth = Recursion depth counter.
///
/// Returns: Resolved `DeclaratorResult` (caller frees with `freeDeclarator`).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// auto resolved = resolveConversionDeclarator(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity);
/// assert(!resolved.ok);
/// ---
DeclaratorResult resolveConversionDeclarator(ref creek.emit_state.EmitState state, ecrs.registry.EntityId convTypeNode, ecrs.registry.EntityId fnSuffixNode, size_t depth = 0) @trusted {
	DeclaratorResult result;
	if (convTypeNode == ecrs.registry.invalidEntity || fnSuffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return result;
	const rules = &state.grammar.rules;
	immutable convSpecNode = findDirectChild(state, convTypeNode, rules.conversionSpecifierQualifierList);
	immutable specNode = convSpecNode != ecrs.registry.invalidEntity
		? convSpecNode
		: findDirectChild(state, convTypeNode, rules.specifierQualifierList);
	if (specNode == ecrs.registry.invalidEntity) return result;
	immutable spec = resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!spec.ok) return result;
	creek.types.TypeId retType = spec.baseType;
	auto pendingQuals = specQualifiers(spec);
	if (!applyPointerAndBracketChildren(state, convTypeNode, retType, pendingQuals, depth + 1, BracketScanMode.allChildren))
		return result;
	immutable fnType = applyFunctionSuffix(state, fnSuffixNode, retType, &result.parameterNames, &result.paramStages, &result.paramIsConst, &result.paramQuals, &result.paramDefaults, depth + 1);
	if (fnType == creek.types.invalidType) {
		freeDeclarator(result);
		return result;
	}
	const nameCopy = fp.string.clone("operator@conv");
	if (nameCopy.isNull) {
		freeDeclarator(result);
		return result;
	}
	result.name = cast(fp.string.String) nameCopy.get;
	result.fullType = fnType;
	result.topQuals = pendingQuals;
	result.ok = true;
	return result;
}

/// Summary of value-yielding and jump statements directly targeting one loop or block (`CK-LoopCollect`, `CK-LoopBreak`, `CK-LoopMix`).
struct ControlBodyAnalysis {
	creek.types.TypeId tailType = creek.types.invalidType; /// Type of trailing yield expression (`invalidType` if none or void).
	creek.types.TypeId continueType = creek.types.invalidType; /// Unified type of `continue [label:] expr;` targeting this loop.
	creek.types.TypeId breakType = creek.types.invalidType; /// Unified type of `break [label:] expr;` targeting this loop or block.
	ecrs.registry.EntityId tailNode = ecrs.registry.invalidEntity; /// CST node producing the block's trailing value, if any.
	bool hasTailValue = false; /// True when the body ends with a non-void trailing expression.
	bool hasValueContinue = false; /// True when at least one `continue [label:] expr;` targets this loop.
	bool hasBareContinue = false; /// True when at least one bare `continue [label:];` targets this loop.
	bool hasValueBreak = false; /// True when at least one `break [label:] expr;` targets this loop or block.
	bool hasBareBreak = false; /// True when at least one bare `break [label:];` targets this loop or block.
}

/// Unifies two branch, `break`, or `continue` result types under C23/Creek expression conversion rules (`CK-If`, `CK-LoopBreak`).
/// Treats `invalidType` as a diverging branch that adopts the other branch's type.
///
/// Params:
///   types = Session type table.
///   first = First branch type (or `invalidType` when diverging).
///   second = Second branch type (or `invalidType` when diverging).
///
/// Returns: Unified canonical `TypeId`, or `creek.types.invalidType` when incompatible.
///
/// Examples:
/// ---
/// static import creek.types;
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable dblId = creek.types.builtinType(types, creek.types.TypeKind.double_);
/// assert(unifyBranchTypes(types, intId, dblId) == dblId);
/// assert(unifyBranchTypes(types, creek.types.invalidType, intId) == intId);
/// ---
creek.types.TypeId unifyBranchTypes(ref creek.types.TypeTable types, creek.types.TypeId first, creek.types.TypeId second) {
	if (first == creek.types.invalidType) return second;
	if (second == creek.types.invalidType) return first;
	if (first == second) return first;
	immutable decayedFirst = decayType(types, first);
	immutable decayedSecond = decayType(types, second);
	if (decayedFirst == decayedSecond) return decayedFirst;
	immutable firstKind = creek.types.typeOf(types, decayedFirst).kind;
	immutable secondKind = creek.types.typeOf(types, decayedSecond).kind;
	if (firstKind == creek.types.TypeKind.void_ || secondKind == creek.types.TypeKind.void_)
		return creek.types.invalidType;
	if (firstKind == creek.types.TypeKind.typeParam) return decayedFirst;
	if (secondKind == creek.types.TypeKind.typeParam) return decayedSecond;
	if (firstKind == creek.types.TypeKind.nullptrT && secondKind == creek.types.TypeKind.pointer) return decayedSecond;
	if (secondKind == creek.types.TypeKind.nullptrT && firstKind == creek.types.TypeKind.pointer) return decayedFirst;
	if (firstKind == creek.types.TypeKind.pointer && secondKind == creek.types.TypeKind.pointer) {
		immutable mergedQuals = cast(creek.types.PointerQualifiers) (
			cast(ubyte) creek.types.typeOf(types, decayedFirst).pointerQuals
			| cast(ubyte) creek.types.typeOf(types, decayedSecond).pointerQuals
		);
		if (creek.types.typeOf(types, creek.types.typeOf(types, decayedFirst).inner).kind == creek.types.TypeKind.void_)
			return creek.types.makePointer(types, creek.types.typeOf(types, decayedSecond).inner, mergedQuals);
		if (creek.types.typeOf(types, creek.types.typeOf(types, decayedSecond).inner).kind == creek.types.TypeKind.void_)
			return creek.types.makePointer(types, creek.types.typeOf(types, decayedFirst).inner, mergedQuals);
		return creek.types.typeOf(types, decayedFirst).inner == creek.types.typeOf(types, decayedSecond).inner
			? creek.types.makePointer(types, creek.types.typeOf(types, decayedFirst).inner, mergedQuals)
			: creek.types.makePointer(types, creek.types.builtinType(types, creek.types.TypeKind.void_), mergedQuals);
	}
	if ((creek.types.isIntegerKind(firstKind) || creek.types.isFloatKind(firstKind) || creek.types.isComplexKind(firstKind))
		&& (creek.types.isIntegerKind(secondKind) || creek.types.isFloatKind(secondKind) || creek.types.isComplexKind(secondKind)))
		return creek.types.usualArithmeticType(types, decayedFirst, decayedSecond);
	return creek.types.invalidType;
}

/// Semantic resolution result for a `break` or `continue` statement (`CK-LoopBreak`, `CK-Block`).
struct JumpParts {
	const(char)[] label; /// Target loop/block label identifier, or empty when unlabeled.
	ecrs.registry.EntityId exprNode = ecrs.registry.invalidEntity; /// Optional yielded expression CST node.
	ecrs.registry.EntityId exprCstRoot = ecrs.registry.invalidEntity; /// Alternate CST root when `exprNode` was re-parsed for exact C precedence.
	bool ambiguous = false; /// True when the leading identifier names both an active label and a value symbol in scope.
}

/// Returns true when trimmed CST text `raw` starts with `constexpr` or `if constexpr`.
///
/// Params:
///   raw = Trimmed CST text slice.
///
/// Returns: True for prefix `constexpr ...` headers.
///
/// Examples:
/// ---
/// assert(isConstexprIfText("constexpr if (1) 2"));
/// assert(!isConstexprIfText("if constexpr (1) 2"));
/// assert(!isConstexprIfText("if (1) 2"));
/// ---
bool isConstexprIfText(const(char)[] raw) @safe {
	return fp.string.startsWith(raw, "constexpr")
		&& (raw.length == 9 || !isWordCont(raw[9]));
}

/// Semantically resolves the optional target label and expression of a `break` or `continue` `jump_statement` CST node.
/// Uses active labels (`extraLabel` and `state.loopStack`) to disambiguate `break label expr` vs `break x - 1` without colons.
///
/// Params:
///   state = Emitter state.
///   jumpNode = `jump_statement` CST entity.
///   extraLabel = Optional outer label currently under static analysis (not yet pushed on `state.loopStack`).
///
/// Returns: Resolved `JumpParts`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// const parts = resolveJumpLabelAndExpr(state, ecrs.registry.invalidEntity, null);
/// assert(parts.label.length == 0);
/// ---
JumpParts resolveJumpLabelAndExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId jumpNode, const(char)[] extraLabel = null) @trusted {
	JumpParts result;
	if (jumpNode == ecrs.registry.invalidEntity) return result;
	const rules = &state.grammar.rules;
	immutable payloadDirect = findDirectChild(state, jumpNode, rules.jumpPayload);
	immutable payload = payloadDirect != ecrs.registry.invalidEntity
		? payloadDirect
		: findDirectChild(state, jumpNode, rules.orJumpPayload);
	if (payload == ecrs.registry.invalidEntity) {
		immutable directIdent = findDirectChild(state, jumpNode, rules.identifier);
		if (directIdent != ecrs.registry.invalidEntity) {
			result.label = extractIdentifierText(state, directIdent);
			return result;
		}
		result.exprNode = findDirectChild(state, jumpNode, rules.expression);
		if (result.exprNode == ecrs.registry.invalidEntity)
			result.exprNode = findDirectChild(state, jumpNode, rules.assignmentExpression);
		return result;
	}
	const children = parse.cst.childrenOf(*state.store, payload);
	if (children.length == 2 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == rules.identifier) {
		const candidate = extractIdentifierText(state, children[0]);
		if (isActiveJumpLabel(state, candidate, extraLabel)) {
			if (isValueSymbolInScope(state, candidate)) {
				result.ambiguous = true;
				result.label = candidate;
				return result;
			}
			result.label = candidate;
			result.exprNode = children[1];
			return result;
		}
		const payloadText = cstTrimmedText(state, payload);
		immutable reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, payloadText, creek.syntax.grammar.GrammarEntry.standaloneExpression);
		if (reparsed.ok) {
			result.exprNode = reparsed.root;
			result.exprCstRoot = reparsed.root;
			return result;
		}
		result.label = candidate;
		result.exprNode = children[1];
		return result;
	}
	if (children.length >= 1) {
		const payloadText = cstTrimmedText(state, payload);
		if (isPlainIdentifier(payloadText) && isActiveJumpLabel(state, payloadText, extraLabel)) {
			if (isValueSymbolInScope(state, payloadText)) {
				result.ambiguous = true;
				result.label = payloadText;
				return result;
			}
			result.label = payloadText;
			return result;
		}
		result.exprNode = children[0];
	}
	return result;
}

private bool isActiveJumpLabel(ref const creek.emit_state.EmitState state, const(char)[] name, const(char)[] extraLabel) @safe {
	if (name.length == 0) return false;
	if (extraLabel.length > 0 && name == extraLabel) return true;
	foreach (ref frame; fp.dynarray.slice(state.loopStack)) {
		if (fp.string.slice(frame.labelName) == name) return true;
	}
	return false;
}

private bool isValueSymbolInScope(ref creek.emit_state.EmitState state, const(char)[] name) {
	const symbol = creek.emit_state.lookupSymbol(state, name);
	if (symbol is null) return false;
	return symbol.kind != creek.emit_state.SymbolKind.typeParam
		&& symbol.kind != creek.emit_state.SymbolKind.typeConstructor;
}

private bool isPlainIdentifier(const(char)[] text) @safe {
	if (text.length == 0 || !isWordStart(text[0])) return false;
	foreach (byteChar; text[1 .. $]) {
		if (!isWordCont(byteChar)) return false;
	}
	return true;
}

/// Extracts the leading label identifier from a `labeled_expression` CST node (`label: { ... }` or `label: for (...)`).
///
/// Params:
///   state = Emitter state.
///   labeledNode = `labeled_expression` CST entity.
///
/// Returns: Label identifier slice, or empty slice if `labeledNode` is invalid.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(extractLabeledExprName(state, ecrs.registry.invalidEntity).length == 0);
/// ---
const(char)[] extractLabeledExprName(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId labeledNode) @trusted {
	if (labeledNode == ecrs.registry.invalidEntity) return null;
	const raw = cstTrimmedText(state, labeledNode);
	size_t end = 0;
	while (end < raw.length && raw[end] != ':' && !isSpaceByte(raw[end])) ++end;
	return raw[0 .. end];
}

// bounded: 6 wrapper layers, unwrapping `statement -> unlabeled_statement -> primary_block_statement -> block_expression`
/// Unwraps wrapper statement CST nodes (`statement`, `unlabeled_statement`) to the inner control node.
///
/// Params:
///   state = Emitter state.
///   node = Statement CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Innermost unwrapped CST entity.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(unwrapControlStatement(state, ecrs.registry.invalidEntity) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId unwrapControlStatement(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 6) return node;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.blockExpression || rule == rules.switchExpression || rule == rules.selectionStatement || rule == rules.iterationStatement || rule == rules.jumpStatement || rule == rules.deferStatement || rule == rules.expressionStatement)
		return node;
	if (rule == rules.statement || rule == rules.unlabeledStatement) {
		foreach (kid; parse.cst.childrenOf(*state.store, node)) {
			immutable kidRule = parse.cst.syntaxNodeOf(*state.store, kid).ruleId;
			if (kidRule != rules.attributeSpecifier && kidRule != rules.attributeSpecifierSeq)
				return unwrapControlStatement(state, kid, depth + 1);
		}
	}
	const kids = parse.cst.childrenOf(*state.store, node);
	if (kids.length == 1) return unwrapControlStatement(state, kids[0], depth + 1);
	return node;
}

/// Target construct kind for `analyzeControlBody`.
enum ControlAnalysisMode : ubyte {
	loopBody, /// Analyzing a `for`, `while`, or `do ... while` loop body.
	blockBody, /// Analyzing a labeled or freestanding expression block body.
	constexprBlock, /// Analyzing explicit `return` statements inside a `constexpr { ... }` block expression.
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning loop/block body for trailing yield and targeting `break`/`continue`
/// Inspects a loop or block body without emitting DOIR IR to detect trailing yields and `break`/`continue` jumps targeting it (`CK-LoopCollect`, `CK-LoopBreak`, `CK-LoopMix`).
///
/// Params:
///   state = Emitter state (scoped temporarily for local declarations inside `bodyNode`).
///   bodyNode = `block_expression` or `statement` CST entity.
///   labelName = Optional Creek label on this loop or block (empty when unlabeled).
///   mode = Whether `bodyNode` belongs to a loop or a breakable block.
///   depth = Recursion depth counter.
///
/// Returns: Populated `ControlBodyAnalysis`.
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
/// auto info = analyzeControlBody(state, ecrs.registry.invalidEntity, null, ControlAnalysisMode.loopBody);
/// assert(!info.hasTailValue);
/// ---
ControlBodyAnalysis analyzeControlBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId bodyNode, const(char)[] labelName, ControlAnalysisMode mode, size_t depth = 0) @trusted {
	ControlBodyAnalysis analysis;
	if (depth >= creek.emit_state.maxEmitDepth || bodyNode == ecrs.registry.invalidEntity) return analysis;
	if (!creek.emit_state.pushScope(state)) return analysis;
	scope(exit) creek.emit_state.popScope(state);

	const rules = &state.grammar.rules;
	immutable actualBody = unwrapControlStatement(state, bodyNode);
	if (actualBody != ecrs.registry.invalidEntity && parse.cst.syntaxNodeOf(*state.store, actualBody).ruleId == rules.blockExpression) {
		analysis.tailNode = ecrs.registry.invalidEntity;
		foreach (child; parse.cst.childrenOf(*state.store, actualBody)) {
			immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (rule == rules.blockItem) {
				registerSpeculativeDecl(state, child, depth + 1);
				if (child != analysis.tailNode)
					scanControlJumps(state, child, labelName, mode, analysis, depth + 1);
			}
		}
		if (analysis.tailNode != ecrs.registry.invalidEntity) {
			scanControlJumps(state, analysis.tailNode, labelName, mode, analysis, depth + 1);
			immutable inferred = inferExpressionType(state, analysis.tailNode, depth + 1);
			if (inferred != creek.types.invalidType && creek.types.typeOf(*state.types, inferred).kind != creek.types.TypeKind.void_) {
				analysis.tailType = decayType(*state.types, inferred);
				analysis.hasTailValue = true;
			}
		}
		return analysis;
	}
	scanControlJumps(state, bodyNode, labelName, mode, analysis, depth + 1);
	return analysis;
}

// bounded: `creek.emit_state.maxEmitDepth`, nested type names
/// Resolves a `type_name` CST node into its canonical C23 `TypeId`.
///
/// Params:
///   state = Emitter state.
///   typeNameNode = CST entity for `type_name`.
///   depth = Recursion depth counter.
///
/// Returns: Canonical `TypeId`, or `creek.types.invalidType` if unresolved.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int", creek.syntax.grammar.GrammarEntry.standaloneTypeName);
/// state.cstRoot = parsed.root;
/// immutable tn = findDirectChild(state, parsed.root, grammar.rules.typeName);
/// assert(resolveTypeName(state, tn) == creek.types.builtinType(types, creek.types.TypeKind.int_));
/// ---
creek.types.TypeId resolveTypeName(ref creek.emit_state.EmitState state, ecrs.registry.EntityId typeNameNode, size_t depth = 0) @trusted {
	immutable resolved = resolveTypeNameWithVla(state, typeNameNode, depth);
	return resolved.ok ? resolved.typeId : creek.types.invalidType;
}

/// Resolved type-name information including optional runtime VLA dimensions (`sizeof(int[n][m])`, `typeof(vla)`).
package struct ResolvedTypeName {
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical static type (or element type when VLA).
	ArrayDimSpec[8] vlaDims; /// Runtime/outer VLA dimensions when `vlaDimCount > 0`.
	creek.types.TypeId vlaLeafType = creek.types.invalidType; /// Element type below `vlaDims`.
	doir.core.strings.StringId typeofVlaSizeName = doir.core.strings.unnamed; /// Precomputed runtime byte size when resolved from `typeof(vla)`.
	ubyte vlaDimCount = 0; /// Non-zero when the type name has runtime VLA dimensions.
	bool ok = false; /// True when type resolution succeeded.
}

// bounded: `creek.emit_state.maxEmitDepth`, type-name resolution preserving VLA dimension expressions
/// Resolves a `type_name` CST node while retaining any runtime VLA dimensions or `typeof(vla)` size metadata.
package ResolvedTypeName resolveTypeNameWithVla(ref creek.emit_state.EmitState state, ecrs.registry.EntityId typeNameNode, size_t depth = 0) @trusted {
	ResolvedTypeName output;
	if (depth >= creek.emit_state.maxEmitDepth || typeNameNode == ecrs.registry.invalidEntity)
		return output;
	immutable specNode = findDirectChild(state, typeNameNode, state.grammar.rules.specifierQualifierList);
	if (specNode == ecrs.registry.invalidEntity) return output;
	immutable spec = resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!spec.ok) return output;
	immutable absNode = findDirectChild(state, typeNameNode, state.grammar.rules.abstractDeclarator);
	if (absNode == ecrs.registry.invalidEntity) {
		output.typeId = spec.baseType;
		output.typeofVlaSizeName = spec.typeofVlaSizeName;
		output.ok = true;
		return output;
	}
	auto declaration = resolveDeclarator(state, absNode, spec.baseType, depth + 1, specQualifiers(spec));
	scope(exit) freeDeclarator(declaration);
	if (!declaration.ok) return output;
	output.typeId = declaration.fullType;
	output.vlaDims = declaration.vlaDims;
	output.vlaLeafType = declaration.vlaLeafType;
	output.vlaDimCount = declaration.vlaDimCount;
	output.ok = true;
	return output;
}

// bounded: `creek.emit_state.maxEmitDepth`, searching postfix specifier nodes
/// Extracts a GNU `__asm__("...")` linker symbol rename from an `init_declarator` or `function_definition`, if present.
///
/// Params:
///   state = Emitter state.
///   parentNode = `init_declarator` or `function_definition` CST entity.
///   output = String buffer populated with the decoded symbol name when found.
///   depth = Current recursion depth.
///
/// Returns: True if a GNU asm symbol label was found and decoded into `output`.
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
/// static import fp.string;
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "extern int f(void) __asm__(\"__isoc23_f\");");
/// state.cstRoot = parsed.root;
/// fp.string.String sym;
/// scope(exit) fp.string.free(sym);
/// assert(extractAsmRename(state, parsed.root, sym));
/// assert(fp.string.slice(sym) == "__isoc23_f");
/// ---
bool extractAsmRename(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId parentNode, ref fp.string.String output, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	foreach (child; parse.cst.childrenOf(*state.store, parentNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == state.grammar.rules.gnuAsmLabel)
			return decodeAdjacentStrings(state, child, output);
		if (rule != state.grammar.rules.blockExpression && extractAsmRename(state, child, output, depth + 1))
			return true;
	}
	return false;
}


// --- literals & constant folding ---------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, descending single-wrapper expression nodes
/// Decodes one or more adjacent `string_literal` CST children under `parent` into `output`.
///
/// Params:
///   state = Emitter state.
///   parent = CST entity whose direct `string_literal` children (or self) are decoded.
///   output = Output buffer receiving decoded UTF-8 bytes (without quotes).
///   depth = Current recursion depth.
///
/// Returns: True when at least one string literal decoded cleanly.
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
/// static import fp.string;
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "\"hi\\n\" \"ok\"", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// fp.string.String text;
/// scope(exit) fp.string.free(text);
/// assert(decodeAdjacentStrings(state, parsed.root, text));
/// assert(fp.string.slice(text) == "hi\nok");
/// ---
bool decodeAdjacentStrings(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId parent, ref fp.string.String output, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	immutable parentRule = parse.cst.syntaxNodeOf(*state.store, parent).ruleId;
	if (parentRule == state.grammar.rules.stringLiteral || parentRule == state.grammar.rules.languageName)
		return decodeSingleQuotedString(cstTrimmedText(state, parent), output);
	bool found = false;
	foreach (child; parse.cst.childrenOf(*state.store, parent)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == state.grammar.rules.stringLiteral || rule == state.grammar.rules.languageName) {
			if (!decodeSingleQuotedString(cstTrimmedText(state, child), output)) return false;
			found = true;
		} else if (!found && decodeAdjacentStrings(state, child, output, depth + 1)) {
			found = true;
		}
	}
	return found;
}

/// Parses a C23 integer literal token (hex/bin/oct/dec with `'` separators and `U`/`L`/`LL` suffixes).
///
/// Params:
///   state = Emitter state (for selecting the canonical C23 `TypeId`).
///   text = Raw integer literal slice.
///
/// Returns: `ConstantValue` of kind `ConstantKind.integer` on success.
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
/// auto literal = parseIntegerLiteral(state, "0x1'0UL");
/// assert(literal.kind == ConstantKind.integer);
/// assert(literal.signedValue == 16);
/// assert(literal.isUnsigned);
/// ---
ConstantValue parseIntegerLiteral(ref creek.emit_state.EmitState state, const(char)[] text) {
	ConstantValue result;
	if (text.length == 0) return result;
	size_t cursor = 0;
	uint radix = 10;
	if (text[0] == '0' && text.length > 1) {
		if (text[1] == 'x' || text[1] == 'X') {
			radix = 16;
			cursor = 2;
		} else if (text[1] == 'b' || text[1] == 'B') {
			radix = 2;
			cursor = 2;
		} else if (text[1] >= '0' && text[1] <= '7') {
			radix = 8;
		}
	}
	immutable digitStart = cursor;
	ulong accumulator = 0;
	bool overflowed64 = false;
	while (cursor < text.length) {
		immutable byteChar = text[cursor];
		if (byteChar == '\'') {
			++cursor;
			continue;
		}
		uint digit = 255;
		if (byteChar >= '0' && byteChar <= '9') digit = cast(uint) (byteChar - '0');
		else if (byteChar >= 'a' && byteChar <= 'f') digit = cast(uint) (10 + byteChar - 'a');
		else if (byteChar >= 'A' && byteChar <= 'F') digit = cast(uint) (10 + byteChar - 'A');
		if (digit >= radix) break;
		if (accumulator > (ulong.max - digit) / radix) overflowed64 = true;
		accumulator = accumulator * radix + digit;
		++cursor;
	}
	const rawDigits = text[digitStart .. cursor];
	bool hasUnsigned = false;
	bool hasBitInt = false;
	uint longCount = 0;
	while (cursor < text.length) {
		immutable suffix = text[cursor++];
		if (suffix == 'u' || suffix == 'U') hasUnsigned = true;
		else if (suffix == 'l' || suffix == 'L') ++longCount;
		else if (suffix == 'w' || suffix == 'W') hasBitInt = true;
	}
	result.signedValue = cast(long) accumulator;
	result.rawIntDigits = rawDigits;
	result.intRadix = radix;
	result.isWideIntLiteral = overflowed64;
	result.isUnsigned = hasUnsigned || (!hasBitInt && radix != 10 && accumulator > cast(ulong) long.max);
	result.kind = ConstantKind.integer;
	if (hasBitInt) {
		immutable width = computeBitIntLiteralWidth(rawDigits, radix, accumulator, overflowed64, hasUnsigned);
		if (width == 0 || width > 4096) return ConstantValue.init;
		immutable sign = hasUnsigned ? creek.types.BitIntSignedness.unsigned_ : creek.types.BitIntSignedness.signed_;
		result.typeId = creek.types.makeBitInt(*state.types, width, sign);
		return result;
	}
	result.typeId = chooseIntegerLiteralType(*state.types, accumulator, hasUnsigned, longCount, radix == 10);
	return result;
}

/// Parses a C23 character literal token (such as `'A'`, `'\n'`, `'\x41'`) into a `ConstantValue`.
///
/// Params:
///   state = Emitter state.
///   text = Raw character literal slice.
///
/// Returns: `ConstantValue` of kind `ConstantKind.integer` (`int` type).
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
/// auto literal = parseCharLiteral(state, "'\\n'");
/// assert(literal.kind == ConstantKind.integer);
/// assert(literal.signedValue == 10);
/// ---
ConstantValue parseCharLiteral(ref const creek.emit_state.EmitState state, const(char)[] text) {
	ConstantValue result;
	size_t cursor = 0;
	while (cursor < text.length && text[cursor] != '\'') ++cursor;
	if (cursor + 1 >= text.length) return result;
	const prefix = text[0 .. cursor];
	++cursor;
	uint codepoint = 0;
	if (text[cursor] == '\\' && cursor + 1 < text.length) {
		++cursor;
		codepoint = decodeEscapeCodepoint(text, cursor);
	} else {
		codepoint = decodeUtf8Char(text, cursor);
	}
	result.kind = ConstantKind.integer;
	result.signedValue = cast(long) codepoint;
	if (prefix == "u8") {
		result.isUnsigned = true;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.uchar);
	} else if (prefix == "u") {
		result.isUnsigned = true;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ushort_);
	} else if (prefix == "U") {
		result.isUnsigned = true;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.uint_);
	} else {
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	}
	return result;
}

/// Parses a C23 decimal floating-point literal into a `ConstantValue`.
///
/// Params:
///   state = Emitter state.
///   text = Raw floating literal slice.
///
/// Returns: `ConstantValue` of kind `ConstantKind.floating`.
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
/// auto literal = parseFloatLiteral(state, "2.5f");
/// assert(literal.kind == ConstantKind.floating);
/// assert(literal.floatValue == 2.5);
/// ---
ConstantValue parseFloatLiteral(ref const creek.emit_state.EmitState state, const(char)[] text) {
	ConstantValue result;
	if (text.length == 0) return result;
	immutable c23Suffix = stripC23FloatSuffix(text);
	bool isFloat32 = c23Suffix.isFloat32;
	bool isLongDouble = c23Suffix.isLongDouble;
	bool isImaginary = false;
	size_t end = c23Suffix.end;
	while (end > 0) {
		immutable tail = text[end - 1];
		if (tail == 'f' || tail == 'F') {
			isFloat32 = true;
			--end;
		} else if (tail == 'l' || tail == 'L') {
			isLongDouble = true;
			--end;
		} else if (tail == 'i' || tail == 'I' || tail == 'j' || tail == 'J') {
			isImaginary = true;
			--end;
		} else if (tail == 'd' || tail == 'D') {
			--end;
		} else {
			break;
		}
	}
	const digits = text[0 .. end];
	const parsed = fp.string.numbers.parseFloat(digits);
	if (parsed.isNull) return result;
	result.kind = ConstantKind.floating;
	result.floatValue = parsed.get.value;
	result.rawFloatText = digits;
	result.isImaginary = isImaginary;
	immutable kind = c23Suffix.isFloat16
		? creek.types.TypeKind.float16_
		: (isLongDouble ? creek.types.TypeKind.ldouble : (isFloat32 ? creek.types.TypeKind.float_ : creek.types.TypeKind.double_));
	result.typeId = creek.types.builtinType(*state.types, kind);
	return result;
}

private struct FloatSuffixParse {
	size_t end = 0;
	bool isFloat16 = false;
	bool isFloat32 = false;
	bool isLongDouble = false;
}

private FloatSuffixParse stripC23FloatSuffix(const(char)[] text) @safe {
	FloatSuffixParse result;
	result.end = text.length;
	if (result.end >= 4 && (text[result.end - 4] == 'f' || text[result.end - 4] == 'F')) {
		const tail3 = text[result.end - 3 .. result.end];
		if (tail3 == "64x" || tail3 == "64X" || tail3 == "128") {
			result.isLongDouble = true;
			result.end -= 4;
			return result;
		}
		if (tail3 == "32x" || tail3 == "32X") {
			result.end -= 4;
			return result;
		}
	}
	if (result.end >= 3 && (text[result.end - 3] == 'f' || text[result.end - 3] == 'F')) {
		const tail2 = text[result.end - 2 .. result.end];
		if (tail2 == "16") {
			result.isFloat16 = true;
			result.end -= 3;
		} else if (tail2 == "32") {
			result.isFloat32 = true;
			result.end -= 3;
		} else if (tail2 == "64") {
			result.end -= 3;
		}
	}
	return result;
}

// bounded: `creek.emit_state.maxEmitDepth`, CST expression folding
/// Evaluates a pure compile-time constant expression CST node (used for enum values, array sizes, and Tier 1 macro promotion).
/// Returns `ConstantKind.invalid` if the expression depends on runtime state.
///
/// Params:
///   state = Emitter state.
///   node = Expression CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Owned `ConstantValue`; release with `freeConstantValue`.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "(-1)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// auto folded = evaluateConstantExpr(state, parsed.root);
/// scope(exit) freeConstantValue(folded);
/// assert(folded.kind == ConstantKind.integer);
/// assert(folded.signedValue == -1);
/// ---
ConstantValue evaluateConstantExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	ConstantValue result;
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return result;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const rules = &state.grammar.rules;
	const children = parse.cst.childrenOf(*state.store, node);

	result = evalConstantLeaf(state, rule, node, children);
	if (result.kind != ConstantKind.invalid) return result;
	if (rule == rules.compilesExpression) return creek.emit_compiles.evaluateCompilesConstant(state, node, depth + 1);
	if (rule == rules.switchExpression) return creek.emit_switch.evalConstantSwitch(state, node, depth + 1);
	if (rule == rules.genericSelection) {
		immutable selected = selectGenericAssociation(state, node, depth + 1);
		return selected != ecrs.registry.invalidEntity ? evaluateConstantExpr(state, selected, depth + 1) : result;
	}
	if (rule == rules.conditionalExpression && children.length == 3) {
		auto cond = evaluateConstantExpr(state, children[0], depth + 1);
		scope(exit) freeConstantValue(cond);
		return cond.kind == ConstantKind.integer ? evaluateConstantExpr(state, cond.signedValue != 0 ? children[1] : children[2], depth + 1) : result;
	}
	if (rule == rules.orExpression && children.length > 1)
		return creek.emit_error.evalOrConstant(state, children, depth + 1);
	if (rule == rules.castExpression && children.length == 2) return evalConstantCast(state, children[0], children[1], depth + 1);
	if (rule == rules.unaryExpression) return evalConstantUnary(state, node, children, depth + 1);
	if (rule == rules.postfixExpression && children.length >= 2) {
		result = evalConstantPostfix(state, children, depth + 1);
		if (result.kind != ConstantKind.invalid) return result;
	}
	if (isPrattBinaryRule(*rules, rule) && children.length == 2) return evalConstantBinary(state, rule, children[0], children[1], depth + 1);
	if (children.length == 1) result = evaluateConstantExpr(state, children[0], depth + 1);
	if (result.kind == ConstantKind.invalid && depth <= 1 && canRunDoirComptimeFallback(state, rule, node))
		return creek.comptime_eval.evaluateComptimeNode(state, node, creek.types.invalidType, depth + 1);
	return result;
}

private ConstantValue evalConstantLeaf(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children) @trusted {
	ConstantValue result;
	const rules = &state.grammar.rules;
	if (rule == rules.integerConstant) return parseIntegerLiteral(state, cstTrimmedText(state, node));
	if (rule == rules.characterConstant) return parseCharLiteral(state, cstTrimmedText(state, node));
	if (rule == rules.floatingConstant) return parseFloatLiteral(state, cstTrimmedText(state, node));
	if (rule == rules.predefinedConstant) return evalPredefinedConstant(state, cstTrimmedText(state, node));
	if (rule == rules.stringLiteral || rule == rules.stringLiterals || (rule == rules.primaryExpression && children.length > 1 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == rules.stringLiteral)) {
		if (!decodeAdjacentStrings(state, node, result.textValue)) return ConstantValue.init;
		result.kind = ConstantKind.stringBytes;
		result.typeId = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_));
		return result;
	}
	if (rule == rules.targetVariantExpr && state.expectedTargetType != creek.types.invalidType) {
		const enumInfo = &creek.types.typeOf(*state.types, state.expectedTargetType);
		immutable idNode = findDirectChild(state, node, rules.identifier);
		if (idNode != ecrs.registry.invalidEntity && !fp.string.contains(cstTrimmedText(state, node), "(")) {
			const vName = extractIdentifierText(state, idNode);
			foreach (ref member; fp.dynarray.slice(enumInfo.enumMembers)) {
				if (fp.string.slice(member.name) == vName) {
					result.kind = ConstantKind.integer;
					result.typeId = state.expectedTargetType;
					result.signedValue = member.value;
					return result;
				}
			}
		}
	}
	if (rule == rules.qualifiedIdentifier) {
		const found = creek.emit_state.lookupSymbol(state, extractIdentifierText(state, node));
		if (found !is null && (found.kind == creek.emit_state.SymbolKind.enumConstant || found.kind == creek.emit_state.SymbolKind.comptimeConstant || found.hasConstexprValue)) {
			result.typeId = found.typeId;
			if (found.hasStringConstant) {
				const strCopy = fp.string.clone(fp.string.slice(found.comptimeStringVal));
				if (strCopy.isNull) return ConstantValue.init;
				result.kind = ConstantKind.stringBytes;
				result.textValue = cast(fp.string.String) strCopy.get;
				return result;
			}
			if (found.hasFloatConstant) {
				result.kind = ConstantKind.floating;
				result.floatValue = found.floatConstantValue;
				return result;
			}
			result.kind = ConstantKind.integer;
			result.signedValue = found.constantValue;
			result.isUnsigned = found.isUnsignedConstant;
			return result;
		}
	}
	return result;
}

/// Evaluates `node` at compile time, using fast CST folding first and falling back to DOIR's in-process evaluator (`CK-MidComptime`).
///
/// Params:
///   state = Emitter state.
///   node = Expression or `block_expression` CST entity.
///   expectedType = Optional destination type hint (`invalidType` to infer).
///   depth = Recursion depth counter.
///
/// Returns: Folded `ConstantValue`, or `ConstantKind.invalid` on failure.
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
/// auto folded = evaluateComptimeOrFold(state, ecrs.registry.invalidEntity, creek.types.invalidType);
/// assert(folded.kind == ConstantKind.invalid);
/// ---
ConstantValue evaluateComptimeOrFold(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return ConstantValue.init;
	auto fast = evaluateConstantExpr(state, node, depth + 1);
	if (fast.kind != ConstantKind.invalid) return fast;
	if (state.mode == creek.emit_state.EmitMode.headerModule || state.inParameterizedFn || state.inComptimeExpr)
		return ConstantValue.init;
	return creek.comptime_eval.evaluateComptimeNode(state, node, expectedType, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating C23 `static_assert` condition
/// Evaluates a C23 `static_assert(expr)` or `static_assert(expr, "message")` CST declaration.
/// Records a diagnostic on `state` and returns false if the condition is non-constant or zero.
///
/// Params:
///   state = Emitter state.
///   assertNode = `static_assert_declaration` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True when the assertion holds, or false on failure.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "static_assert(sizeof(int) == 4);");
/// state.cstRoot = parsed.root;
/// immutable ext = findDirectChild(state, parsed.root, grammar.rules.externalDeclaration);
/// immutable sa = findDirectChild(state, ext, grammar.rules.staticAssertDeclaration);
/// assert(evaluateStaticAssert(state, sa));
/// ---
bool evaluateStaticAssert(ref creek.emit_state.EmitState state, ecrs.registry.EntityId assertNode, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || assertNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed static_assert declaration");
	immutable condNode = findDirectChild(state, assertNode, state.grammar.rules.constantExpression);
	if (condNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "missing condition in static_assert");
	const condText = cstTrimmedText(state, condNode);
	if (state.grammar.dialect == creek.driver.Dialect.creek
		&& (fp.string.contains(condText, "doir::")
			|| fp.string.contains(condText, "creek::has_attribute")
			|| fp.string.contains(condText, "creek::get_attribute")))
		return emitDeferredStaticAssert(state, assertNode, condNode, depth + 1);
	auto folded = evaluateConstantExpr(state, condNode, depth + 1);
	scope(exit) freeConstantValue(folded);
	if (folded.kind != ConstantKind.integer) {
		if (state.grammar.dialect == creek.driver.Dialect.creek)
			return emitDeferredStaticAssert(state, assertNode, condNode, depth + 1);
		return creek.emit_state.failEmit(state, "static_assert condition is not an integer constant expression");
	}
	if (folded.signedValue != 0) return true;

	fp.string.String detail;
	scope(exit) fp.string.free(detail);
	foreach (child; parse.cst.childrenOf(*state.store, assertNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == state.grammar.rules.stringLiteral || childRule == state.grammar.rules.stringLiterals)
			cast(void) decodeAdjacentStrings(state, child, detail);
	}
	if (fp.string.size(detail) > 0) {
		fp.string.String fullMsg;
		scope(exit) fp.string.free(fullMsg);
		cast(void) fp.string.append(fullMsg, "static_assert failed: ", fp.string.slice(detail));
		return creek.emit_state.failEmit(state, fp.string.slice(fullMsg));
	}
	return creek.emit_state.failEmit(state, "static_assert failed");
}

private bool emitDeferredStaticAssert(ref creek.emit_state.EmitState state, ecrs.registry.EntityId assertNode, ecrs.registry.EntityId condNode, size_t depth) @trusted {
	doir.core.builders.BlockBuilder targetBlock = state.activeBlock;
	doir.core.strings.StringId helperFnName = doir.core.strings.unnamed;
	immutable u1Type = doir.core.strings.intern(*state.strings, "std.u1");
	immutable voidType = doir.core.strings.intern(*state.strings, "void");
	if (!state.inFunction) {
		immutable fnTypeName = creek.emit_state.freshName(state, "_c_sa_t_");
		helperFnName = creek.emit_state.freshName(state, "_c_sa_fn_");
		immutable typeId = doir.core.strings.intern(*state.strings, "type");
		immutable fnTypeEntity = doir.core.builders.pushFunctionType(state.rootBlock, fnTypeName, typeId);
		if (fnTypeEntity == ecrs.registry.invalidEntity || !doir.core.builders.setReturnType(*state.store, fnTypeEntity, u1Type))
			return creek.emit_state.failEmit(state, "out of memory creating comptime static_assert type");
		immutable doir.core.strings.StringId[1] stageArgs = [fnTypeName];
		if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "std.types.always_comptime"), stageArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory marking comptime static_assert always_comptime");
		targetBlock = doir.core.builders.pushBlock(state.rootBlock, helperFnName, fnTypeName);
		if (targetBlock.block == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory creating comptime static_assert block");
	}
	immutable savedBlock = state.activeBlock.block;
	immutable savedPure = state.emitPureComptime;
	immutable savedInCt = state.inComptimeExpr;
	immutable savedInFn = state.inFunction;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock = targetBlock;
	state.emitPureComptime = true;
	state.inComptimeExpr = true;
	state.inFunction = true;
	state.blockTerminated = false;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.emitPureComptime = savedPure;
		state.inComptimeExpr = savedInCt;
		state.inFunction = savedInFn;
		state.blockTerminated = savedTerm;
	}

	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth);
	if (!condVal.valid)
		return creek.emit_state.failEmit(state, "static_assert condition is not a constant expression");
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	if (flag == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory converting static_assert condition");

	doir.core.strings.StringId assertFlag = flag;
	auto assertBlock = state.activeBlock;
	if (helperFnName != doir.core.strings.unnamed) {
		immutable doir.core.strings.StringId[1] retArgs = [flag];
		immutable doir.core.strings.StringId[0] noArgs;
		assertFlag = creek.emit_state.freshName(state, "_c_sa_ok_");
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(state.rootBlock, assertFlag, u1Type, helperFnName, noArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory invoking comptime static_assert");
		assertBlock = state.rootBlock;
	}
	fp.string.String detail;
	scope(exit) fp.string.free(detail);
	cast(void) decodeAdjacentStrings(state, assertNode, detail);
	const msgText = fp.string.size(detail) > 0 ? fp.string.slice(detail) : "static_assert failed";
	immutable msgConst = creek.emit_state.freshName(state, "_c_sa_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable msgId = doir.core.strings.intern(*state.strings, msgText);
	immutable doir.core.strings.StringId[2] assertArgs = [assertFlag, msgConst];
	if (doir.core.builders.pushConstant(assertBlock, msgConst, cstrType, doir.core.components.ast.bytesConstant(msgId)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(assertBlock, doir.core.strings.unnamed, voidType, doir.core.strings.intern(*state.strings, "std.diagnostics.assert"), assertArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting comptime static_assert");
	return true;
}

/// Applies C23 lvalue decay (arrays, functions, and `va_list` decay to pointers).
///
/// Params:
///   types = Session type table.
///   typeId = Input canonical `TypeId`.
///
/// Returns: Decayed `TypeId`.
///
/// Examples:
/// ---
/// static import creek.types;
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// immutable arrayType = creek.types.makeArray(types, creek.types.builtinType(types, creek.types.TypeKind.int_), 4);
/// assert(creek.types.typeOf(types, decayType(types, arrayType)).kind == creek.types.TypeKind.pointer);
/// ---
creek.types.TypeId decayType(ref creek.types.TypeTable types, creek.types.TypeId typeId) {
	if (typeId == creek.types.invalidType) return typeId;
	immutable kind = creek.types.typeOf(types, typeId).kind;
	if (kind == creek.types.TypeKind.array)
		return creek.types.makePointer(types, creek.types.typeOf(types, typeId).inner);
	if (kind == creek.types.TypeKind.function_ || kind == creek.types.TypeKind.vaList)
		return creek.types.makePointer(types, typeId);
	return typeId;
}

// bounded: `creek.emit_state.maxEmitDepth`, side-effect-free expression type inference (`typeof`, `auto`, `_Generic`, `sizeof`)
/// Infers the canonical C23 `TypeId` of expression CST node `node` without emitting DOIR code or evaluating side effects.
///
/// Params:
///   state = Emitter state.
///   node = Expression CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Inferred canonical `TypeId`, or `creek.types.invalidType` if unresolved.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "1 + 2.5", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// assert(inferExpressionType(state, parsed.root) == creek.types.builtinType(types, creek.types.TypeKind.double_));
/// ---
creek.types.TypeId inferExpressionType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const rules = &state.grammar.rules;
	const children = parse.cst.childrenOf(*state.store, node);

	immutable leaf = inferLeafExprType(state, rule, node, children);
	if (leaf != creek.types.invalidType) return leaf;
	immutable special = inferSpecialExprType(state, rule, node, depth + 1);
	if (special != creek.types.invalidType) return special;
	if (rule == rules.expression && children.length > 1) return inferCommaExprType(state, children, depth + 1);
	if (rule == rules.assignmentExpression && children.length == 3) {
		immutable lhsType = inferExpressionType(state, children[0], depth + 1);
		immutable rhsType = inferExpressionType(state, children[2], depth + 1);
		immutable opAssign = creek.emit_operator.inferBinaryOperatorType(state, normalizeOperatorToken(cstTrimmedText(state, children[1])), lhsType, rhsType, depth + 1);
		return opAssign != creek.types.invalidType ? opAssign : lhsType;
	}
	if (rule == rules.conditionalExpression && children.length == 3) return inferTernaryType(state, children[1], children[2], depth + 1);
	if (rule == rules.orExpression && children.length > 1) return creek.emit_error.inferOrChainType(state, children, depth + 1);
	if (rule == rules.orJumpExpr) return creek.types.invalidType;
	if (isPrattBinaryRule(*rules, rule) && children.length == 2) return inferBinaryType(state, rule, children[0], children[1], depth + 1);
	if (rule == rules.castExpression && children.length == 2) return inferCastType(state, children[0], children[1], depth + 1);
	if (rule == rules.unaryExpression) return inferUnaryType(state, node, children, depth + 1);
	if (rule == rules.postfixExpression) return inferPostfixType(state, children, depth + 1);
	if (children.length == 1) return inferExpressionType(state, children[0], depth + 1);
	return creek.types.invalidType;
}

private creek.types.TypeId inferSpecialExprType(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (rule == rules.compilesExpression) return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (rule == rules.lambdaExpression) return creek.emit_lambda.inferLambdaExpressionType(state, node, depth);
	if (rule == rules.gnuStatementExpression) return inferGnuStatementExprType(state, node, depth);
	if (rule == rules.genericSelection) {
		immutable selected = selectGenericAssociation(state, node, depth);
		return selected != ecrs.registry.invalidEntity ? inferExpressionType(state, selected, depth) : creek.types.invalidType;
	}
	if (rule == rules.compoundLiteral) return resolveCompoundLiteralType(state, node, depth);
	if (rule == rules.comptimeStatement) return inferComptimeStmtType(state, node, depth);
	if (rule == rules.expressionStatement) {
		immutable exprChild = findDirectChild(state, node, rules.expression);
		return exprChild != ecrs.registry.invalidEntity
			? inferExpressionType(state, exprChild, depth)
			: creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	}
	if (isControlTypeRule(*rules, rule)) return inferControlExprType(state, rule, node, depth);
	return creek.types.invalidType;
}

private creek.types.TypeId inferGnuStatementExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable blockNode = findDirectChild(state, node, rules.blockExpression);
	if (blockNode == ecrs.registry.invalidEntity) return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	ecrs.registry.EntityId lastItem = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.blockItem) continue;
		if (lastItem != ecrs.registry.invalidEntity)
			registerSpeculativeDecl(state, lastItem, depth + 1);
		lastItem = child;
	}
	if (lastItem == ecrs.registry.invalidEntity)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable exprStmt = findDirectChild(state, lastItem, rules.expressionStatement);
	if (exprStmt != ecrs.registry.invalidEntity) {
		immutable exprNode = findDirectChild(state, exprStmt, rules.expression);
		if (exprNode != ecrs.registry.invalidEntity)
			return decayType(*state.types, inferExpressionType(state, exprNode, depth + 1));
	}
	immutable unlabeled = findDirectChild(state, lastItem, rules.unlabeledStatement);
	if (unlabeled != ecrs.registry.invalidEntity) {
		immutable innerExprStmt = findDirectChild(state, unlabeled, rules.expressionStatement);
		if (innerExprStmt != ecrs.registry.invalidEntity) {
			immutable exprNode = findDirectChild(state, innerExprStmt, rules.expression);
			if (exprNode != ecrs.registry.invalidEntity)
				return decayType(*state.types, inferExpressionType(state, exprNode, depth + 1));
		}
	}
	return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

private creek.types.TypeId inferCommaExprType(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	return inferExpressionType(state, children[$ - 1], depth);
}

private creek.types.TypeId inferComptimeStmtType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable swChild = findDirectChild(state, node, rules.switchExpression);
	if (swChild != ecrs.registry.invalidEntity)
		return creek.emit_switch.inferSwitchExprType(state, swChild, depth, creek.emit_switch.SwitchStage.forcedComptime);
	immutable blockChild = findDirectChild(state, node, rules.blockExpression);
	if (blockChild != ecrs.registry.invalidEntity)
		return inferConstexprBlockReturnType(state, blockChild, depth);
	return creek.types.invalidType;
}

private creek.types.TypeId inferLeafExprType(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children) @trusted {
	const rules = &state.grammar.rules;
	if (rule == rules.integerConstant) return parseIntegerLiteral(state, cstTrimmedText(state, node)).typeId;
	if (rule == rules.characterConstant) return parseCharLiteral(state, cstTrimmedText(state, node)).typeId;
	if (rule == rules.floatingConstant) return inferFloatLiteralType(state, node);
	if (rule == rules.predefinedConstant) return evalPredefinedConstant(state, cstTrimmedText(state, node)).typeId;
	if (rule == rules.stringLiteral || rule == rules.stringLiterals || (rule == rules.primaryExpression && children.length > 1 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == rules.stringLiteral))
		return inferStringLiteralType(state, node);
	if (rule == rules.typeExpression) return creek.types.builtinType(*state.types, creek.types.TypeKind.type_);
	if (rule == rules.qualifiedVariantBracedExpr) return inferQualifiedVariantBracedType(state, node);
	if (rule == rules.targetVariantExpr) return state.expectedTargetType;
	if (rule == rules.qualifiedIdentifier) {
		const identText = extractIdentifierText(state, node);
		if (creek.emit_ns.isCreekBuiltinName(state, identText, "nothing"))
			return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
		if (state.inFunction && (identText == "__func__" || identText == "__FUNCTION__" || identText == "__PRETTY_FUNCTION__")) {
			immutable fnNameLen = fp.string.size(state.enclosingFn.cName);
			return creek.types.makeArray(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), fnNameLen + 1, creek.types.ArrayElementMutability.constant_);
		}
		const sym = creek.emit_state.lookupSymbol(state, identText);
		if (sym !is null) return sym.typeId;
		return creek.emit_interop.tryInferDoirPassthroughValueType(state, identText);
	}
	if (rule == rules.operatorDeclaratorName) {
		fp.string.String opName;
		scope(exit) fp.string.free(opName);
		if (!creek.emit_operator.extractOperatorDeclaratorName(state, node, opName)) return creek.types.invalidType;
		const sym = creek.emit_state.lookupSymbol(state, fp.string.slice(opName));
		return sym !is null ? sym.typeId : creek.types.invalidType;
	}
	return creek.types.invalidType;
}

private creek.types.TypeId inferQualifiedVariantBracedType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	immutable bracedNode = findDirectChild(state, node, state.grammar.rules.bracedInitializer);
	if (bracedNode == ecrs.registry.invalidEntity) return creek.types.invalidType;
	immutable nodeSpan = parse.cst.spanOf(*state.store, node);
	immutable bracedSpan = parse.cst.spanOf(*state.store, bracedNode);
	const fullText = parse.cst.textOf(*state.store, state.cstRoot, node);
	immutable headLen = bracedSpan.startByte > nodeSpan.startByte ? bracedSpan.startByte - nodeSpan.startByte : 0;
	if (headLen == 0 || headLen > fullText.length) return creek.types.invalidType;
	size_t start = 0;
	while (start < headLen && (fullText[start] == ' ' || fullText[start] == '\t' || fullText[start] == '\n' || fullText[start] == '\r')) ++start;
	size_t stop = headLen;
	while (stop > start && (fullText[stop - 1] == ' ' || fullText[stop - 1] == '\t' || fullText[stop - 1] == '\n' || fullText[stop - 1] == '\r')) --stop;
	const sym = creek.emit_state.lookupSymbol(state, fullText[start .. stop]);
	return (sym !is null && sym.kind == creek.emit_state.SymbolKind.taggedVariantCtor) ? sym.typeId : creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving `(Type){ ... }` compound literal target type
/// Resolves the target `TypeId` of a C23 `(Type){ ... }` `compound_literal` CST node.
package creek.types.TypeId resolveCompoundLiteralType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId compLitNode, size_t depth = 0) @trusted {
	if (compLitNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	immutable typeNode = findDirectChild(state, compLitNode, state.grammar.rules.typeName);
	return typeNode != ecrs.registry.invalidEntity ? resolveTypeName(state, typeNode, depth + 1) : creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, C23 `_Generic` association matching
/// Selects the winning association expression CST entity of a C23 `_Generic(ctrl, T1: e1, default: ed)` node.
///
/// Params:
///   state = Emitter state.
///   genNode = `generic_selection` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Selected association's `assignment_expression` CST entity, or `ecrs.registry.invalidEntity` on error.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "_Generic(1, int: 10, default: 20)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// auto folded = evaluateConstantExpr(state, parsed.root);
/// scope(exit) freeConstantValue(folded);
/// assert(folded.kind == ConstantKind.integer);
/// assert(folded.signedValue == 10);
/// ---
ecrs.registry.EntityId selectGenericAssociation(ref creek.emit_state.EmitState state, ecrs.registry.EntityId genNode, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || genNode == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	const children = parse.cst.childrenOf(*state.store, genNode);
	ecrs.registry.EntityId ctrlNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId assocListNode = ecrs.registry.invalidEntity;
	foreach (child; children) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.assignmentExpression && ctrlNode == ecrs.registry.invalidEntity) ctrlNode = child;
		else if (rule != rules.assignmentExpression) assocListNode = child;
	}
	immutable rawCtrlType = inferExpressionType(state, ctrlNode, depth + 1);
	if (rawCtrlType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "cannot infer controlling expression type in `_Generic`");
		return ecrs.registry.invalidEntity;
	}
	immutable ctrlType = decayType(*state.types, rawCtrlType);
	const ctrlInfo = creek.types.typeOf(*state.types, ctrlType);
	immutable ctrlFallback = (ctrlInfo.isEnumTag && ctrlInfo.distinctBase == creek.types.invalidType)
		? creek.types.builtinType(*state.types, ctrlInfo.kind)
		: creek.types.invalidType;
	ecrs.registry.EntityId fallbackExpr = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId defaultExpr = ecrs.registry.invalidEntity;
	if (assocListNode != ecrs.registry.invalidEntity) {
		foreach (assoc; parse.cst.childrenOf(*state.store, assocListNode)) {
			if (parse.cst.syntaxNodeOf(*state.store, assoc).ruleId != rules.genericAssociation) continue;
			immutable typeNode = findDirectChild(state, assoc, rules.typeName);
			immutable exprNode = findDirectChild(state, assoc, rules.assignmentExpression);
			if (typeNode == ecrs.registry.invalidEntity) {
				defaultExpr = exprNode;
				continue;
			}
			immutable assocType = resolveTypeName(state, typeNode, depth + 1);
			if (assocType == ctrlType) return exprNode;
			if (ctrlFallback != creek.types.invalidType && assocType == ctrlFallback && fallbackExpr == ecrs.registry.invalidEntity)
				fallbackExpr = exprNode;
		}
	}
	if (fallbackExpr != ecrs.registry.invalidEntity) return fallbackExpr;
	if (defaultExpr != ecrs.registry.invalidEntity) return defaultExpr;
	cast(void) creek.emit_state.failEmit(state, "`_Generic` controlling expression matches no association");
	return ecrs.registry.invalidEntity;
}


// --- helpers -----------------------------------------------------------------

private bool isSpaceByte(char byteChar) @safe {
	return byteChar == ' ' || byteChar == '\t' || byteChar == '\r' || byteChar == '\n' || byteChar == '\v' || byteChar == '\f';
}

private struct ScalarSpecAccumulator {
	creek.types.TypeId explicitType = creek.types.invalidType;
	bool hasVoid = false;
	bool hasBool = false;
	bool hasChar = false;
	bool hasShort = false;
	bool hasInt = false;
	bool hasSigned = false;
	bool hasUnsigned = false;
	bool hasFloat16 = false;
	bool hasFloat = false;
	bool hasDouble = false;
	bool hasComplex = false;
	bool hasVaList = false;
	bool hasInt128 = false;
	bool hasBitInt = false;
	bool hasTypeKeyword = false;
	uint bitIntWidth = 0;
	uint longCount = 0;
}

private bool collectTypeQualifierSpec(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref DeclSpecResult result) @trusted {
	const word = extractIdentifierText(state, node);
	if (word == "const" || word == "__const" || word == "__const__")
		result.isConst = true;
	else if (word == "volatile" || word == "__volatile" || word == "__volatile__")
		result.isVolatile = true;
	else if (word == "_Atomic")
		result.isAtomic = true;
	return true;
}

private bool collectTypedefOrTypeCallSpec(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref DeclSpecResult result, ref ScalarSpecAccumulator accum, size_t depth) @trusted {
	const rawText = cstTrimmedText(state, node);
	if (rawText.length > 0 && rawText[$ - 1] == ')') {
		immutable ctorType = creek.emit_comptime.resolveTypeCallNode(state, node, depth + 1);
		if (ctorType == creek.types.invalidType) return false;
		accum.explicitType = ctorType;
		return true;
	}
	const name = extractIdentifierText(state, node);
	creek.types.TypeId found = creek.emit_state.lookupTypedef(state, name);
	immutable fromTypedef = found != creek.types.invalidType;
	if (!fromTypedef && state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek)
		found = creek.emit_state.lookupTag(state, name);
	if (found == creek.types.invalidType) {
		immutable passthrough = creek.emit_ns.lookupDoirPassthroughType(state, name);
		if (passthrough != creek.types.invalidType) {
			accum.explicitType = passthrough;
			return true;
		}
		if (state.mode == creek.emit_state.EmitMode.headerModule) state.unresolvedType = true;
		return false;
	}
	if (fromTypedef) {
		immutable quals = creek.emit_state.lookupTypedefQualifiers(state, name);
		if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0) result.isVolatile = true;
		if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0) result.isAtomic = true;
		if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0) result.isConst = true;
	}
	accum.explicitType = found;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, walking declaration specifier CST subtree
private bool collectSpecifiers(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref DeclSpecResult result, ref ScalarSpecAccumulator accum, size_t depth, EnumAttrHint enumAttrHint = EnumAttrHint.plain) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const rules = &state.grammar.rules;
	if (rule == rules.storageClassSpecifier) {
		const word = extractIdentifierText(state, node);
		if (word == "typedef") result.isTypedef = true;
		else if (word == "extern") result.isExtern = true;
		else if (word == "static") result.isStatic = true;
		else if (word == "register") result.isRegister = true;
		else if (word == "export" || word == "_Export") result.isExport = true;
		else if (word == "thread_local" || word == "_Thread_local") result.isThreadLocal = true;
		else if (word == "constexpr") {
			result.isConstexpr = true;
			if (state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek)
				result.isComptime = true;
		} else if (word == "auto") result.isAuto = true;
		return true;
	}
	if (rule == rules.typeQualifier)
		return collectTypeQualifierSpec(state, node, result);
	if (rule == rules.functionSpecifier) {
		const word = extractIdentifierText(state, node);
		if (word == "inline" || word == "__inline" || word == "__inline__")
			result.isInline = true;
		else if (word == "_Noreturn")
			result.isNoreturn = true;
		return true;
	}
	if (rule == rules.alignmentSpecifier) {
		immutable alignVal = resolveAlignmentSpecifier(state, node, depth + 1);
		if (alignVal > result.alignBytes) result.alignBytes = alignVal;
		return true;
	}
	if (rule == rules.typeBrackets || rule == rules.sliceTypeBrackets || rule == rules.arrayTypeBrackets) return true;
	if (rule == rules.concreteTypeSpecifier)
		return collectConcreteTypeSpec(state, node, result, accum, depth + 1, enumAttrHint);
	if (rule == rules.typedefOrTypeCall || rule == rules.conversionTypedefOrTypeCall)
		return collectTypedefOrTypeCallSpec(state, node, result, accum, depth);
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (!collectSpecifiers(state, child, result, accum, depth + 1, enumAttrHint)) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving `alignas(T)` or `alignas(N)`
private size_t resolveAlignmentSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.typeName) {
			immutable targetType = resolveTypeName(state, child, depth + 1);
			if (targetType != creek.types.invalidType)
				return creek.types.typeAlignBytes(*state.types, targetType);
		} else if (childRule == rules.constantExpression) {
			auto folded = evaluateConstantExpr(state, child, depth + 1);
			scope(exit) freeConstantValue(folded);
			if (folded.kind == ConstantKind.integer && folded.signedValue > 0)
				return cast(size_t) folded.signedValue;
		}
	}
	return 0;
}

// bounded: `creek.emit_state.maxEmitDepth`, nested struct/union/enum/_Atomic specifiers
private bool collectConcreteTypeSpec(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref DeclSpecResult result, ref ScalarSpecAccumulator accum, size_t depth, EnumAttrHint enumAttrHint = EnumAttrHint.plain) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.bitintSpecifier)
			return resolveBitIntSpecifier(state, child, accum, depth + 1);
		if (childRule == rules.atomicTypeSpecifier) {
			immutable innerTypeNode = findDirectChild(state, child, rules.typeName);
			accum.explicitType = resolveTypeName(state, innerTypeNode, depth + 1);
			result.isAtomic = true;
			return accum.explicitType != creek.types.invalidType;
		}
		if (childRule == rules.typeofSpecifier)
			return resolveTypeofSpecifier(state, child, result, accum, depth + 1);
		if (childRule == rules.structOrUnionSpecifier) {
			accum.explicitType = resolveRecordSpecifier(state, child, depth + 1);
			return accum.explicitType != creek.types.invalidType;
		}
		if (childRule == rules.enumUnionSpecifier) {
			accum.explicitType = creek.emit_slice.resolveEnumUnionSpecifier(state, child, depth + 1);
			return accum.explicitType != creek.types.invalidType;
		}
		if (childRule == rules.enumStructSpecifier) {
			accum.explicitType = resolveEnumSpecifier(state, child, depth + 1, enumAttrHint, creek.types.EnumScopeKind.scoped);
			return accum.explicitType != creek.types.invalidType;
		}
		if (childRule == rules.enumSpecifier) {
			accum.explicitType = resolveEnumSpecifier(state, child, depth + 1, enumAttrHint);
			return accum.explicitType != creek.types.invalidType;
		}
	}
	const word = extractIdentifierText(state, node);
	applyConcreteKeywordSpec(word, accum);
	return true;
}

private void applyConcreteKeywordSpec(const(char)[] word, ref ScalarSpecAccumulator accum) @safe {
	if (word == "void") accum.hasVoid = true;
	else if (word == "bool" || word == "_Bool") accum.hasBool = true;
	else if (word == "char") accum.hasChar = true;
	else if (word == "short") accum.hasShort = true;
	else if (word == "int") accum.hasInt = true;
	else if (word == "long") ++accum.longCount;
	else if (word == "signed" || word == "__signed" || word == "__signed__") accum.hasSigned = true;
	else if (word == "unsigned") accum.hasUnsigned = true;
	else if (word == "float" || word == "_Float32") accum.hasFloat = true;
	else if (word == "_Float16") accum.hasFloat16 = true;
	else if (word == "_Float64x" || word == "_Float128") {
		accum.hasDouble = true;
		++accum.longCount;
	} else if (word == "double" || word == "_Float64" || word == "_Float32x") accum.hasDouble = true;
	else if (word == "_Complex" || word == "__complex__" || word == "__complex") accum.hasComplex = true;
	else if (word == "__builtin_va_list") accum.hasVaList = true;
	else if (word == "__int128") accum.hasInt128 = true;
	else if (word == "type" || word == "_Type") accum.hasTypeKeyword = true;
}

private creek.types.TypeId finalizeIntegerScalarSpec(ref creek.emit_state.EmitState state, ref const ScalarSpecAccumulator accum) {
	if (accum.hasInt128)
		return creek.types.builtinType(*state.types, accum.hasUnsigned ? creek.types.TypeKind.uint128 : creek.types.TypeKind.int128);
	if (accum.hasChar) {
		if (accum.hasUnsigned) return creek.types.builtinType(*state.types, creek.types.TypeKind.uchar);
		if (accum.hasSigned) return creek.types.builtinType(*state.types, creek.types.TypeKind.schar);
		return creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
	}
	if (accum.hasShort)
		return creek.types.builtinType(*state.types, accum.hasUnsigned ? creek.types.TypeKind.ushort_ : creek.types.TypeKind.short_);
	if (accum.longCount >= 2)
		return creek.types.builtinType(*state.types, accum.hasUnsigned ? creek.types.TypeKind.ullong : creek.types.TypeKind.llong);
	if (accum.longCount == 1)
		return creek.types.builtinType(*state.types, accum.hasUnsigned ? creek.types.TypeKind.ulong_ : creek.types.TypeKind.long_);
	if (accum.hasUnsigned) return creek.types.builtinType(*state.types, creek.types.TypeKind.uint_);
	return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
}

private creek.types.TypeId finalizeScalarSpec(ref creek.emit_state.EmitState state, ref const ScalarSpecAccumulator accum) {
	if (accum.hasTypeKeyword) return creek.types.builtinType(*state.types, creek.types.TypeKind.type_);
	if (accum.hasVoid) return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	if (accum.hasBool) return creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	if (accum.hasVaList) return creek.types.builtinType(*state.types, creek.types.TypeKind.vaList);
	if (accum.hasComplex) {
		if (accum.hasFloat) return creek.types.builtinType(*state.types, creek.types.TypeKind.complexFloat);
		if (accum.hasDouble && accum.longCount >= 1) return creek.types.builtinType(*state.types, creek.types.TypeKind.complexLdouble);
		return creek.types.builtinType(*state.types, creek.types.TypeKind.complexDouble);
	}
	if (accum.hasBitInt) {
		if (!accum.hasUnsigned && accum.bitIntWidth < 2) {
			cast(void) creek.emit_state.failEmit(state, "signed `_BitInt` width must be at least 2");
			return creek.types.invalidType;
		}
		immutable sign = accum.hasUnsigned ? creek.types.BitIntSignedness.unsigned_ : creek.types.BitIntSignedness.signed_;
		return creek.types.makeBitInt(*state.types, accum.bitIntWidth, sign);
	}
	if (accum.hasFloat16) return creek.types.builtinType(*state.types, creek.types.TypeKind.float16_);
	if (accum.hasFloat) return creek.types.builtinType(*state.types, creek.types.TypeKind.float_);
	if (accum.hasDouble)
		return creek.types.builtinType(*state.types, accum.longCount >= 1 ? creek.types.TypeKind.ldouble : creek.types.TypeKind.double_);
	return finalizeIntegerScalarSpec(state, accum);
}

/// Bitfield packing cursor carried across consecutive members of a `struct` or `union`.
struct BitfieldPackState {
	size_t backingIndex = fp.pointer.notFound; /// Active `_bf_N` backing byte-array field index in `fields`, or `notFound`.
	size_t structBitOffset = 0; /// Running bit offset from the start of the `struct`.
	size_t runStartByte = 0; /// Byte offset in the `struct` where the active `_bf_N` run begins.
	size_t unionBackingBytes = 0; /// Current byte width of the `union`'s bitfield storage array.
	bool sawFlexArray = false; /// True once a flexible array member (`T name[];`) was added to this `struct`.
	bool sawNamedMember = false; /// True once any named member (or anonymous record) was added to this `struct`.
}

/// Applies an emitted `__creek_pragma_pack(N);` directive node onto `state.currentPackAlign`.
package bool applyPragmaPackDirective(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity) return true;
	immutable intNode = findDirectChild(state, node, state.grammar.rules.integerConstant);
	if (intNode == ecrs.registry.invalidEntity) return true;
	const parsed = parseIntegerLiteral(state, cstTrimmedText(state, intNode));
	if (parsed.kind == ConstantKind.integer && parsed.signedValue >= 0)
		state.currentPackAlign = cast(size_t) parsed.signedValue;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering one `member_declaration` inside a struct/union (including `comptime if` members)
/// Populates a single `member_declaration` CST node into `recordId` (handling `static_assert`, `comptime_member_item`, and nested definitions).
///
/// Params:
///   state = Emitter state.
///   recordId = Target `struct`/`union` `TypeId`.
///   recordKind = `RecordKind.struct_` or `RecordKind.union_`.
///   memberNode = `member_declaration` CST entity.
///   packState = Running bitfield packing state.
///   depth = Recursion depth counter.
///   deferredMembers = Optional Phase-2 member queue for Creek `struct`/`union` type-namespaces (`null` in strict C23).
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// BitfieldPackState pack;
/// assert(emitRecordMemberNode(state, creek.types.invalidType, creek.types.RecordKind.struct_, ecrs.registry.invalidEntity, pack));
/// ---
bool emitRecordMemberNode(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId memberNode, ref BitfieldPackState packState, size_t depth = 0, fp.dynarray.DynamicArray!DeferredTypeMember* deferredMembers = null) @trusted {
	if (memberNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	immutable packNode = findDirectChild(state, memberNode, rules.pragmaPackDirective);
	if (packNode != ecrs.registry.invalidEntity)
		return applyPragmaPackDirective(state, packNode);
	immutable saNode = findDirectChild(state, memberNode, rules.staticAssertDeclaration);
	if (saNode != ecrs.registry.invalidEntity) {
		if (deferredMembers !is null) {
			immutable condNode = findDirectChild(state, saNode, rules.constantExpression);
			immutable savedFailed = state.failed;
			auto probe = evaluateConstantExpr(state, condNode, depth + 1);
			scope(exit) freeConstantValue(probe);
			if (!savedFailed && state.failed) {
				fp.string.free(state.errorMessage);
				state.failed = false;
			}
			if (probe.kind == ConstantKind.integer)
				return evaluateStaticAssert(state, saNode, depth + 1);
			return fp.dynarray.pushBack(*deferredMembers, DeferredTypeMember(saNode, DeferredMemberKind.staticAssert));
		}
		return evaluateStaticAssert(state, saNode, depth + 1);
	}
	immutable ctMember = findDirectChild(state, memberNode, rules.comptimeMemberItem);
	if (ctMember != ecrs.registry.invalidEntity)
		return creek.emit_comptime.emitComptimeMemberItem(state, recordId, recordKind, ctMember, packState, depth + 1, deferredMembers);
	immutable creekItem = findDirectChild(state, memberNode, rules.creekMemberItem);
	if (creekItem != ecrs.registry.invalidEntity)
		return handleCreekMemberItem(state, creekItem, deferredMembers, depth + 1);
	immutable usingField = findDirectChild(state, memberNode, rules.usingMemberField);
	if (usingField != ecrs.registry.invalidEntity)
		return populateRecordMember(state, recordId, recordKind == creek.types.RecordKind.union_, usingField, packState, depth + 1, creek.types.FieldPromotion.usingField);
	immutable storageDecl = findDirectChild(state, memberNode, rules.creekMemberStorageDecl);
	if (storageDecl != ecrs.registry.invalidEntity)
		return handleCreekMemberStorageDecl(state, storageDecl, deferredMembers);
	if (findDirectChild(state, memberNode, rules.specifierQualifierList) == ecrs.registry.invalidEntity)
		return true;
	if (deferredMembers !is null && creek.emit_stmt.declContainsFunctionDeclarator(state, memberNode))
		return fp.dynarray.pushBack(*deferredMembers, DeferredTypeMember(memberNode, DeferredMemberKind.memberProto));
	return populateRecordMember(state, recordId, recordKind == creek.types.RecordKind.union_, memberNode, packState, depth + 1);
}

/// Dispatches a Creek `creek_member_item` inside a `struct`, `union`, or `enum union` body.
package bool handleCreekMemberItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, fp.dynarray.DynamicArray!DeferredTypeMember* deferredMembers, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, itemNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.usingDeclaration)
			return creek.emit_ns.emitUsingDeclaration(state, child, depth);
		if (rule == rules.conversionFunctionDecl) {
			if (deferredMembers is null) return creek.emit_stmt.emitConversionFunctionDecl(state, child);
			return fp.dynarray.pushBack(*deferredMembers, DeferredTypeMember(child, DeferredMemberKind.conversionDecl));
		}
		if (rule == rules.functionDefinition) {
			if (deferredMembers is null) return creek.emit_stmt.emitTypeMemberFunctionDef(state, child);
			return fp.dynarray.pushBack(*deferredMembers, DeferredTypeMember(child, DeferredMemberKind.functionDef));
		}
		if (rule == rules.unittestDeclaration) {
			if (deferredMembers is null) return creek.emit_interop.emitUnittestDeclaration(state, child);
			return fp.dynarray.pushBack(*deferredMembers, DeferredTypeMember(child, DeferredMemberKind.unittestDecl));
		}
		if (rule == rules.languageBlock) {
			if (deferredMembers is null) return creek.emit_interop.emitLanguageBlock(state, child, depth);
			return fp.dynarray.pushBack(*deferredMembers, DeferredTypeMember(child, DeferredMemberKind.languageBlk));
		}
	}
	return true;
}

/// Dispatches a `creek_member_storage_decl` (`constexpr`, `typedef`, `static`, `extern`, `inline`) inside a `struct`, `union`, or `enum union` body.
package bool handleCreekMemberStorageDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId storageNode, fp.dynarray.DynamicArray!DeferredTypeMember* deferredMembers) @trusted {
	const rules = &state.grammar.rules;
	immutable declNode = findDirectChild(state, storageNode, rules.declaration);
	if (declNode == ecrs.registry.invalidEntity) return true;
	immutable specNode = findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return creek.emit_stmt.emitTypeMemberDeclaration(state, declNode);
	const specText = cstTrimmedText(state, specNode);
	immutable isPhase1 = hasWordToken(specText, "typedef")
		|| (hasWordToken(specText, "constexpr")
			&& !creek.emit_stmt.declContainsFunctionDeclarator(state, declNode));
	if (isPhase1 || deferredMembers is null)
		return creek.emit_stmt.emitTypeMemberDeclaration(state, declNode);
	immutable isStorageOrFn = hasWordToken(specText, "static") || hasWordToken(specText, "extern")
		|| hasWordToken(specText, "inline") || hasWordToken(specText, "__inline") || hasWordToken(specText, "__inline__")
		|| creek.emit_stmt.declContainsFunctionDeclarator(state, declNode);
	if (!isStorageOrFn)
		return creek.emit_state.failEmit(state, "non-static data member initializers are not supported in struct/union bodies");
	return fp.dynarray.pushBack(*deferredMembers, DeferredTypeMember(declNode, DeferredMemberKind.declaration));
}

private bool hasWordToken(const(char)[] text, const(char)[] word) @safe {
	if (word.length == 0 || text.length < word.length) return false;
	for (size_t pos = 0; pos + word.length <= text.length; ++pos) {
		if (text[pos .. pos + word.length] != word) continue;
		immutable leftOk = pos == 0 || !isWordCont(text[pos - 1]);
		immutable rightOk = pos + word.length == text.length || !isWordCont(text[pos + word.length]);
		if (leftOk && rightOk) return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, nested struct/union definitions
/// Resolves a `struct_or_union_specifier` or `struct_or_union_definition` CST node into its canonical `TypeId`.
///
/// Params:
///   state = Emitter state.
///   node = `struct_or_union_specifier` / `struct_or_union_definition` CST entity.
///   depth = Recursion depth counter.
///   outerCxxAttrs = Optional `[[creek::cxx::*]]` record attributes lifted from a surrounding declaration.
///
/// Returns: Canonical record `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(resolveRecordSpecifier(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId resolveRecordSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0, creek.emit_cxx.CxxRecordAttrs outerCxxAttrs = creek.emit_cxx.CxxRecordAttrs.init) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	const rules = &state.grammar.rules;
	auto kind = creek.types.RecordKind.struct_;
	const(char)[] tagName;
	immutable hasBody = fp.string.contains(cstTrimmedText(state, node), "{");

	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.structOrUnion && extractIdentifierText(state, child) == "union")
			kind = creek.types.RecordKind.union_;
		else if (childRule == rules.qualifiedIdentifier)
			tagName = extractIdentifierText(state, child);
	}
	creek.emit_ns.DeclAttrInfo attrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(attrs);
	creek.emit_ns.extractDeclAttrs(state, node, attrs);
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, node, rawAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	immutable layoutHints = creek.emit_attr.extractLayoutHints(state, fp.dynarray.slice(rawAttrs));
	creek.emit_cxx.CxxRecordAttrs cxxRecAttrs;
	if (!creek.emit_cxx.extractCxxRecordAttrs(state, fp.dynarray.slice(rawAttrs), cxxRecAttrs))
		return creek.types.invalidType;
	immutable pendingRec = state.pendingCxxRecordAttrs;
	state.pendingCxxRecordAttrs = creek.emit_cxx.CxxRecordAttrs.init;
	cxxRecAttrs.isClass = cxxRecAttrs.isClass || outerCxxAttrs.isClass || pendingRec.isClass || attrs.isCxxClass;
	cxxRecAttrs.isNonTrivial = cxxRecAttrs.isNonTrivial || outerCxxAttrs.isNonTrivial || pendingRec.isNonTrivial;
	cxxRecAttrs.hasVtable = cxxRecAttrs.hasVtable || outerCxxAttrs.hasVtable || pendingRec.hasVtable;
	cxxRecAttrs.isMoveOnly = cxxRecAttrs.isMoveOnly || outerCxxAttrs.isMoveOnly || pendingRec.isMoveOnly;

	creek.types.TypeId recordId = creek.types.invalidType;
	bool newlyCreated = false;
	if (tagName.length > 0) recordId = creek.emit_state.lookupTag(state, tagName);
	if (recordId == creek.types.invalidType) {
		recordId = creek.types.createRecord(*state.types, kind, tagName);
		if (recordId == creek.types.invalidType) return creek.types.invalidType;
		newlyCreated = true;
		creek.types.setRecordNamespace(*state.types, recordId, state.currentNamespace);
		if (tagName.length > 0 && !creek.emit_state.registerTag(state, tagName, recordId))
			return creek.types.invalidType;
	} else if (state.inExportedScope && tagName.length > 0) {
		cast(void) creek.emit_state.registerTag(state, tagName, recordId);
	}
	immutable isNewlyCreatedAnon = newlyCreated && tagName.length == 0;
	if (!applyRecordHeaderAttrs(state, recordId, cxxRecAttrs, layoutHints, isNewlyCreatedAnon))
		return creek.types.invalidType;
	if (!hasBody || creek.types.typeOf(*state.types, recordId).recordComplete)
		return recordId;

	return completeRecordBody(state, recordId, kind, tagName, node, fp.dynarray.slice(rawAttrs), depth);
}

private bool applyRecordHeaderAttrs(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ref const creek.emit_cxx.CxxRecordAttrs cxxRecAttrs, ref const creek.emit_attr.LayoutHints layoutHints, bool isNewlyCreatedAnon) {
	if (state.hasPendingCxxTemplate && (isNewlyCreatedAnon || state.pendingCxxTemplateExplicit)) {
		state.hasPendingCxxTemplate = false;
		if (!creek.types.setRecordCxxTemplate(*state.types, recordId, fp.string.slice(state.pendingCxxTemplateName), state.pendingCxxTemplateNs, fp.dynarray.slice(state.pendingCxxTemplateArgs)))
			return false;
	}
	if (cxxRecAttrs.isClass) creek.types.markCxxClass(*state.types, recordId);
	if (cxxRecAttrs.isMoveOnly) creek.types.markMoveOnly(*state.types, recordId);
	if (cxxRecAttrs.isNonTrivial) creek.types.markRecordCxxSpecial(*state.types, recordId, creek.types.CxxSpecialKind.none);
	if (cxxRecAttrs.hasVtable) {
		const existingVt = fp.string.slice(creek.types.typeOf(*state.types, recordId).cxxVtableDoirName);
		if (existingVt.length == 0) {
			immutable reservedVt = creek.emit_state.freshName(state, "_c_ztv_");
			creek.types.markRecordCxxVtable(*state.types, recordId, doir.core.strings.text(*state.strings, reservedVt));
		} else {
			creek.types.markRecordCxxVtable(*state.types, recordId);
		}
	}
	if (layoutHints.isPacked) creek.types.markRecordPacked(*state.types, recordId);
	if (state.currentPackAlign > 0) creek.types.setRecordPackAlign(*state.types, recordId, state.currentPackAlign);
	if (layoutHints.alignBytes > 0) creek.types.raiseRecordAlignment(*state.types, recordId, layoutHints.alignBytes);
	return true;
}

private creek.types.TypeId completeRecordBody(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind kind, const(char)[] tagName, ecrs.registry.EntityId node, const(creek.emit_attr.RawAttribute)[] rawAttrs, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek) {
		if (!lowerCreekRecordBody(state, recordId, kind, tagName, node, rawAttrs, depth))
			return creek.types.invalidType;
		return recordId;
	}

	BitfieldPackState packState;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.memberDeclaration) continue;
		if (!emitRecordMemberNode(state, recordId, kind, child, packState, depth + 1))
			return creek.types.invalidType;
	}
	creek.types.markRecordComplete(*state.types, recordId);
	if (!applyRecordFieldAttributes(state, recordId, node, depth + 1))
		return creek.types.invalidType;
	if (rawAttrs.length > 0) {
		creek.types.setTypeWarningFlags(*state.types, recordId, extractTypeWarningFlags(rawAttrs));
		if (!creek.emit_attr.registerRecordAttrSpec(state, rawAttrs, recordId))
			return creek.types.invalidType;
		immutable recDoir = creek.types.ensureDoirType(*state.types, recordId, state.typesBlock, *state.strings);
		if (!creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.type_, recDoir))
			return creek.types.invalidType;
	}
	return recordId;
}

private bool lowerCreekRecordBody(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind kind, const(char)[] tagName, ecrs.registry.EntityId node, const(creek.emit_attr.RawAttribute)[] rawAttrs, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable enclosingNs = state.currentNamespace;
	immutable typeNs = creek.emit_ns.getOrCreateTypeNamespace(state, recordId, enclosingNs, tagName);
	if (typeNs == fp.pointer.notFound) return false;
	if (state.inExportedScope) state.namespaces[typeNs].isExported = true;
	creek.types.setTypeNamespace(*state.types, recordId, typeNs);

	immutable savedInTypeBody = state.inTypeBody;
	immutable savedInFn = state.inFunction;
	state.currentNamespace = typeNs;
	state.inTypeBody = true;
	state.inFunction = false;
	scope(exit) {
		state.currentNamespace = enclosingNs;
		state.inTypeBody = savedInTypeBody;
		state.inFunction = savedInFn;
	}

	if (!creek.emit_state.registerTypedef(state, "Self", recordId) || !creek.emit_state.registerTag(state, "Self", recordId))
		return false;
	if (tagName.length > 0 && (!creek.emit_state.registerTypedef(state, tagName, recordId) || !creek.emit_state.registerTag(state, tagName, recordId)))
		return false;

	fp.dynarray.DynamicArray!DeferredTypeMember deferredMembers;
	scope(exit) fp.dynarray.free(deferredMembers);
	BitfieldPackState packState;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.memberDeclaration) continue;
		if (!emitRecordMemberNode(state, recordId, kind, child, packState, depth + 1, &deferredMembers))
			return false;
	}

	creek.types.markRecordComplete(*state.types, recordId);
	if (!applyRecordFieldAttributes(state, recordId, node, depth + 1)) return false;
	immutable recDoir = creek.types.ensureDoirType(*state.types, recordId, state.typesBlock, *state.strings);
	if (recDoir == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory materializing struct/union aggregate block");
	immutable aggBlockEnt = creek.types.typeOf(*state.types, recordId).doirBlock;
	if (!creek.emit_ns.bindTypeNamespaceDoirBlock(state, typeNs, aggBlockEnt, doir.core.strings.text(*state.strings, recDoir)))
		return false;
	if (!exposeRecordAliasInEnclosingNs(state, enclosingNs, tagName, recDoir)) return false;
	if (rawAttrs.length > 0) {
		creek.types.setTypeWarningFlags(*state.types, recordId, extractTypeWarningFlags(rawAttrs));
		if (!creek.emit_attr.registerRecordAttrSpec(state, rawAttrs, recordId)) return false;
		if (!creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.type_, recDoir))
			return false;
	}
	if (!runRecordPhase2(state, fp.dynarray.slice(deferredMembers), depth + 1))
		return false;
	return creek.emit_cxx.emitRecordVtable(state, recordId);
}

/// Exposes an `export`ed alias for a nested record type inside its enclosing namespace or type block.
package bool exposeRecordAliasInEnclosingNs(ref creek.emit_state.EmitState state, size_t enclosingNs, const(char)[] tagName, doir.core.strings.StringId recDoir) {
	if (enclosingNs == 0 || tagName.length == 0 || enclosingNs >= fp.dynarray.size(state.namespaces)) return true;
	immutable parentBlock = state.namespaces[enclosingNs].doirBlock;
	if (parentBlock == ecrs.registry.invalidEntity) return true;
	immutable parentType = state.namespaces[enclosingNs].ownerTypeId;
	if (parentType != creek.types.invalidType && creek.types.typeOf(*state.types, parentType).kind == creek.types.TypeKind.record
		&& creek.types.findField(*state.types, parentType, tagName) != fp.pointer.notFound)
		return true;
	auto targetBlk = doir.core.builders.BlockBuilder(state.store, parentBlock);
	immutable aliasEnt = doir.core.builders.pushAlias(targetBlk, doir.core.strings.intern(*state.strings, tagName), recDoir);
	if (aliasEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, aliasEnt, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory exposing nested type alias in enclosing block");
	return true;
}

/// Runs Phase 2 lowering for deferred type-namespace functions, prototypes, `static` locals, and `unittest` blocks.
package bool runRecordPhase2(ref creek.emit_state.EmitState state, const(DeferredTypeMember)[] deferredMembers, size_t depth) @trusted {
	foreach (item; deferredMembers) {
		if (item.kind != DeferredMemberKind.functionDef && item.kind != DeferredMemberKind.conversionDecl) continue;
		if (item.kind == DeferredMemberKind.conversionDecl) {
			if (!creek.emit_stmt.predeclareConversionFunction(state, item.node)) return false;
		} else if (!creek.emit_stmt.predeclareTypeMemberFunction(state, item.node)) {
			return false;
		}
	}
	foreach (item; deferredMembers) {
		final switch (item.kind) {
			case DeferredMemberKind.functionDef:
				if (!creek.emit_stmt.emitTypeMemberFunctionDef(state, item.node)) return false;
				break;
			case DeferredMemberKind.conversionDecl:
				if (!creek.emit_stmt.emitConversionFunctionDecl(state, item.node)) return false;
				break;
			case DeferredMemberKind.declaration:
				if (!creek.emit_stmt.emitTypeMemberDeclaration(state, item.node)) return false;
				break;
			case DeferredMemberKind.memberProto:
				if (!creek.emit_stmt.emitTypeMemberPrototype(state, item.node)) return false;
				break;
			case DeferredMemberKind.unittestDecl:
				if (!creek.emit_interop.emitUnittestDeclaration(state, item.node)) return false;
				break;
			case DeferredMemberKind.languageBlk:
				if (!creek.emit_interop.emitLanguageBlock(state, item.node, depth)) return false;
				break;
			case DeferredMemberKind.staticAssert:
				if (!evaluateStaticAssert(state, item.node, depth)) return false;
				break;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, applying `creek::target::field` attributes after record completion
private bool applyRecordFieldAttributes(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId recordNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, recordNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.memberDeclaration) continue;
		immutable usingField = findDirectChild(state, child, rules.usingMemberField);
		immutable targetMember = usingField != ecrs.registry.invalidEntity ? usingField : child;
		if (findDirectChild(state, targetMember, rules.specifierQualifierList) == ecrs.registry.invalidEntity) continue;
		if (usingField == ecrs.registry.invalidEntity && creek.emit_stmt.declContainsFunctionDeclarator(state, child)) continue;
		fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) memberAttrs;
		scope(exit) creek.emit_attr.freeRawAttributes(memberAttrs);
		creek.emit_attr.collectAttributes(state, targetMember, memberAttrs, creek.emit_attr.AttrScanMode.declaration, 0);
		immutable specNode = findDirectChild(state, targetMember, rules.specifierQualifierList);
		creek.emit_attr.stripSpecTypeTransformers(state, specNode, memberAttrs);
		if (!applyAttrsToMemberDeclarators(state, recordId, targetMember, fp.dynarray.slice(memberAttrs), depth))
			return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, visiting member_declarator nodes under a member_declaration
private bool applyAttrsToMemberDeclarators(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId node, const(creek.emit_attr.RawAttribute)[] memberAttrs, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.memberDeclarator) {
			fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) combined;
			scope(exit) creek.emit_attr.freeRawAttributes(combined);
			foreach (ref item; memberAttrs) {
				creek.emit_attr.RawAttribute dup;
				dup.token = fp.string.clone(fp.string.slice(item.token)).get(fp.string.String.init);
				dup.argsText = fp.string.clone(fp.string.slice(item.argsText)).get(fp.string.String.init);
				dup.hasArgs = item.hasArgs;
				dup.isGnu = item.isGnu;
				cast(void) fp.dynarray.pushBack(combined, dup);
			}
			creek.emit_attr.collectAttributes(state, child, combined, creek.emit_attr.AttrScanMode.directOnly, 0);
			immutable declNode = findDirectChild(state, child, rules.declarator);
			if (declNode != ecrs.registry.invalidEntity) {
				immutable direct = findDirectChild(state, declNode, rules.directDeclarator);
				if (direct != ecrs.registry.invalidEntity)
					creek.emit_attr.collectAttributes(state, direct, combined, creek.emit_attr.AttrScanMode.directOnly, 0);
			}
			if (fp.dynarray.size(combined) == 0) continue;
			const fieldName = extractMemberDeclName(state, declNode, 0);
			if (fieldName.length == 0) continue;
			immutable fieldIdx = creek.types.findField(*state.types, recordId, fieldName);
			if (fieldIdx == fp.pointer.notFound) continue;
			immutable fieldEnt = creek.emit_state.ensureFieldEntity(state, recordId, fieldIdx);
			if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(combined), creek.types.AttrTarget.field, fieldEnt, creek.emit_attr.AttrTargetForm.entityValue))
				return false;
		} else if (childRule != rules.specifierQualifierList && childRule != rules.attributeSpecifier) {
			if (!applyAttrsToMemberDeclarators(state, recordId, child, memberAttrs, depth + 1)) return false;
		}
	}
	return true;
}

// bounded: `32`, extracting member declarator leaf identifier
private const(char)[] extractMemberDeclName(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return null;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.qualifiedIdentifier) return extractIdentifierText(state, node);
	if (rule == rules.declaratorSuffix || rule == rules.arrayDeclaratorSuffix || rule == rules.functionDeclaratorSuffix) return null;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		const found = extractMemberDeclName(state, child, depth + 1);
		if (found.length > 0) return found;
	}
	return null;
}

// bounded: `creek.emit_state.maxEmitDepth`, nested record members and bitfield packing
private bool populateRecordMember(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, bool isUnion, ecrs.registry.EntityId memberNode, ref BitfieldPackState packState, size_t depth, creek.types.FieldPromotion promotion = creek.types.FieldPromotion.plain) @trusted {
	const rules = &state.grammar.rules;
	immutable specNode = findDirectChild(state, memberNode, rules.specifierQualifierList);
	if (specNode == ecrs.registry.invalidEntity) return true;
	immutable spec = resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!spec.ok) return false;
	if (spec.alignBytes > 0)
		creek.types.raiseRecordAlignment(*state.types, recordId, spec.alignBytes);

	bool sawDeclarator = false;
	foreach (child; parse.cst.childrenOf(*state.store, memberNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.memberDeclarator) {
			sawDeclarator = true;
			if (!addOneRecordMember(state, recordId, isUnion, spec, child, packState, depth + 1, promotion)) return false;
		} else if (childRule != rules.specifierQualifierList) {
			foreach (inner; parse.cst.childrenOf(*state.store, child)) {
				if (parse.cst.syntaxNodeOf(*state.store, inner).ruleId != rules.memberDeclarator) continue;
				sawDeclarator = true;
				if (!addOneRecordMember(state, recordId, isUnion, spec, inner, packState, depth + 1, promotion)) return false;
			}
		}
	}
	if (!sawDeclarator) {
		const baseInfo = creek.types.typeOf(*state.types, spec.baseType);
		if (baseInfo.kind == creek.types.TypeKind.record && fp.string.size(baseInfo.tagName) == 0) {
			if (creek.types.isIncompleteValueType(*state.types, spec.baseType))
				return creek.emit_state.failEmit(state, "anonymous struct or union member has incomplete or recursive value type");
			if (!isUnion && packState.sawFlexArray)
				return creek.emit_state.failEmit(state, "flexible array member must be the last member of a `struct`");
			if (!isUnion) {
				advancePackOffsetForField(*state.types, recordId, spec.baseType, spec.alignBytes, packState);
				packState.sawNamedMember = true;
			}
			return creek.types.addRecordField(*state.types, recordId, "", spec.baseType, fieldMutabilityOf(specQualifiers(spec)), creek.types.FieldPromotion.plain, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, specQualifiers(spec), spec.alignBytes);
		}
		return true;
	}
	return true;
}

private void advancePackOffsetForField(ref const creek.types.TypeTable types, creek.types.TypeId recordId, creek.types.TypeId fieldType, size_t explicitAlign, ref BitfieldPackState packState) {
	packState.backingIndex = fp.pointer.notFound;
	const recInfo = &creek.types.typeOf(types, recordId);
	immutable natAlign = creek.types.effectiveRecordFieldNatAlign(*recInfo, creek.types.typeAlignBytes(types, fieldType));
	immutable effAlign = explicitAlign > natAlign ? explicitAlign : natAlign;
	size_t byteOff = (packState.structBitOffset + 7) / 8;
	byteOff = (byteOff + effAlign - 1) & ~(effAlign - 1);
	byteOff += creek.types.typeSizeBytes(types, fieldType);
	packState.structBitOffset = byteOff * 8;
}

private bool addZeroWidthBitfield(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, bool isUnion, creek.types.TypeId fieldType, const(char)[] fieldName, ref BitfieldPackState packState) {
	if (fieldName.length > 0)
		return creek.emit_state.failEmit(state, "zero-width bit-field cannot have a name");
	if (isUnion) return true;
	immutable unitBits = creek.types.scalarBitsForModel(creek.types.typeOf(*state.types, fieldType).kind, state.types.targetModel);
	immutable alignedBit = ((packState.structBitOffset + unitBits - 1) / unitBits) * unitBits;
	if (alignedBit > packState.structBitOffset) {
		immutable byteType = creek.types.builtinType(*state.types, creek.types.TypeKind.uchar);
		if (packState.backingIndex == fp.pointer.notFound) {
			packState.runStartByte = (packState.structBitOffset + 7) / 8;
			immutable padBytes = (alignedBit / 8) - packState.runStartByte;
			packState.backingIndex = creek.types.addBitfieldStorage(*state.types, recordId, creek.types.makeArray(*state.types, byteType, padBytes));
			if (packState.backingIndex == fp.pointer.notFound) return false;
		} else {
			immutable runBytes = (alignedBit / 8) - packState.runStartByte;
			creek.types.updateBitfieldStorageType(*state.types, recordId, packState.backingIndex, creek.types.makeArray(*state.types, byteType, runBytes));
		}
		packState.structBitOffset = alignedBit;
	}
	packState.backingIndex = fp.pointer.notFound;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, packing one C23 SysV AMD64 bitfield member
private bool addBitfieldRecordMember(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, bool isUnion, ref const DeclSpecResult spec, ecrs.registry.EntityId declNode, ecrs.registry.EntityId widthNode, ecrs.registry.EntityId defaultInitNode, ecrs.registry.EntityId defaultInitRoot, ref BitfieldPackState packState, size_t depth) @trusted {
	if (spec.isAtomic)
		return creek.emit_state.failEmit(state, "cannot declare `_Atomic` bit-field");
	if (spec.alignBytes > 0)
		return creek.emit_state.failEmit(state, "cannot apply `alignas` to a bit-field");
	auto widthVal = evaluateConstantExpr(state, widthNode, depth + 1);
	scope(exit) freeConstantValue(widthVal);
	if (widthVal.kind != ConstantKind.integer || widthVal.signedValue < 0 || widthVal.signedValue > 64)
		return creek.emit_state.failEmit(state, "invalid bit-field width");
	immutable width = cast(uint) widthVal.signedValue;
	creek.types.TypeId fieldType = spec.baseType;
	auto fieldQuals = specQualifiers(spec);
	auto fieldMut = fieldMutabilityOf(fieldQuals);
	fp.string.String fieldName;
	scope(exit) fp.string.free(fieldName);
	if (declNode != ecrs.registry.invalidEntity) {
		auto resolved = resolveDeclarator(state, declNode, spec.baseType, depth + 1, fieldQuals);
		if (!resolved.ok) { freeDeclarator(resolved); return false; }
		fieldType = resolved.fullType;
		fieldQuals = resolved.topQuals;
		fieldMut = fieldMutabilityOf(fieldQuals);
		fieldName = resolved.name;
		resolved.name = fp.string.String.init;
		freeDeclarator(resolved);
	}
	immutable fieldKind = creek.types.typeOf(*state.types, fieldType).kind;
	if (!creek.types.isIntegerKind(fieldKind))
		return creek.emit_state.failEmit(state, "bit-field must have an integer or boolean type");
	if (width == 0)
		return addZeroWidthBitfield(state, recordId, isUnion, fieldType, fp.string.slice(fieldName), packState);
	immutable maxBits = fieldKind == creek.types.TypeKind.bool_ ? 1u : creek.types.scalarBitsForModel(fieldKind, state.types.targetModel);
	if (width > maxBits)
		return creek.emit_state.failEmit(state, "bit-field width exceeds width of its type");
	immutable isPacked = creek.types.typeOf(*state.types, recordId).isPacked;
	immutable packCap = creek.types.typeOf(*state.types, recordId).packAlign;
	if (fp.string.size(fieldName) > 0) {
		packState.sawNamedMember = true;
		if (!isPacked) {
			immutable rawAlign = creek.types.typeAlignBytes(*state.types, fieldType);
			immutable effAlign = (packCap > 0 && rawAlign > packCap) ? packCap : rawAlign;
			creek.types.raiseRecordAlignment(*state.types, recordId, effAlign);
		}
	}
	immutable byteType = creek.types.builtinType(*state.types, creek.types.TypeKind.uchar);
	if (isUnion) {
		immutable needBytes = (width + 7) / 8;
		if (packState.backingIndex == fp.pointer.notFound) {
			packState.backingIndex = creek.types.addBitfieldStorage(*state.types, recordId, creek.types.makeArray(*state.types, byteType, needBytes));
			if (packState.backingIndex == fp.pointer.notFound) return false;
			packState.unionBackingBytes = needBytes;
		} else if (needBytes > packState.unionBackingBytes) {
			packState.unionBackingBytes = needBytes;
			creek.types.updateBitfieldStorageType(*state.types, recordId, packState.backingIndex, creek.types.makeArray(*state.types, byteType, needBytes));
		}
		return creek.types.addBitfieldMember(*state.types, recordId, fp.string.slice(fieldName), fieldType, packState.backingIndex, 0, width, fieldMut, defaultInitNode, defaultInitRoot, fieldQuals);
	}
	immutable prevEndByte = (packState.structBitOffset + 7) / 8;
	immutable unitBits = creek.types.scalarBitsForModel(fieldKind, state.types.targetModel);
	if (!isPacked && packCap == 0 && unitBits > 0 && (packState.structBitOffset / unitBits) != ((packState.structBitOffset + width - 1) / unitBits))
		packState.structBitOffset = ((packState.structBitOffset + unitBits - 1) / unitBits) * unitBits;
	if (packState.backingIndex == fp.pointer.notFound) {
		packState.runStartByte = prevEndByte;
		packState.backingIndex = creek.types.addBitfieldStorage(*state.types, recordId, creek.types.makeArray(*state.types, byteType, 1));
		if (packState.backingIndex == fp.pointer.notFound) return false;
	}
	immutable bitOffset = cast(uint) (packState.structBitOffset - packState.runStartByte * 8);
	packState.structBitOffset += width;
	immutable runBytes = ((packState.structBitOffset + 7) / 8) - packState.runStartByte;
	creek.types.updateBitfieldStorageType(*state.types, recordId, packState.backingIndex, creek.types.makeArray(*state.types, byteType, runBytes));
	return creek.types.addBitfieldMember(*state.types, recordId, fp.string.slice(fieldName), fieldType, packState.backingIndex, bitOffset, width, fieldMut, defaultInitNode, defaultInitRoot, fieldQuals);
}

// bounded: `creek.emit_state.maxEmitDepth`, adding one regular or bitfield struct/union member
private bool addOneRecordMember(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, bool isUnion, ref const DeclSpecResult spec, ecrs.registry.EntityId memberDeclNode, ref BitfieldPackState packState, size_t depth, creek.types.FieldPromotion promotion = creek.types.FieldPromotion.plain) @trusted {
	const rules = &state.grammar.rules;
	immutable declNode = findDirectChild(state, memberDeclNode, rules.declarator);
	immutable widthNode = findDirectChild(state, memberDeclNode, rules.constantExpression);
	immutable defaultInitWrapper = findDirectChild(state, memberDeclNode, rules.memberDefaultInit);
	immutable defaultInitNode = defaultInitWrapper != ecrs.registry.invalidEntity
		? findDirectChild(state, defaultInitWrapper, rules.initializer)
		: ecrs.registry.invalidEntity;
	immutable defaultInitRoot = defaultInitNode != ecrs.registry.invalidEntity ? state.cstRoot : ecrs.registry.invalidEntity;
	if (defaultInitNode != ecrs.registry.invalidEntity && isUnion)
		return creek.emit_state.failEmit(state, "default field initializers are only supported on structs");
	if (!isUnion && packState.sawFlexArray)
		return creek.emit_state.failEmit(state, "flexible array member must be the last member of a `struct`");
	if (widthNode != ecrs.registry.invalidEntity) {
		if (promotion == creek.types.FieldPromotion.usingField)
			return creek.emit_state.failEmit(state, "`using` struct member field cannot be a bitfield (CK-UsingField)");
		return addBitfieldRecordMember(state, recordId, isUnion, spec, declNode, widthNode, defaultInitNode, defaultInitRoot, packState, depth);
	}
	if (declNode == ecrs.registry.invalidEntity) return true;
	auto resolved = resolveDeclarator(state, declNode, spec.baseType, depth + 1, specQualifiers(spec), ZeroArrayPolicy.allowInRecord);
	scope(exit) freeDeclarator(resolved);
	if (!resolved.ok) return false;
	const fieldInfo = creek.types.typeOf(*state.types, resolved.fullType);
	if (fieldInfo.kind == creek.types.TypeKind.array && fieldInfo.arraySize == 0) {
		if (resolved.isExplicitZeroArray) {
			if (creek.types.isIncompleteValueType(*state.types, fieldInfo.inner))
				return creek.emit_state.failEmit(state, "zero-length array member has incomplete or recursive element type");
		} else {
			if (isUnion)
				return creek.emit_state.failEmit(state, "flexible array member is not allowed in a `union`");
			if (!packState.sawNamedMember)
				return creek.emit_state.failEmit(state, "flexible array member cannot be the only member of a `struct`");
			if (creek.types.isIncompleteValueType(*state.types, fieldInfo.inner))
				return creek.emit_state.failEmit(state, "flexible array member has incomplete or recursive element type");
			packState.sawFlexArray = true;
		}
	} else if (creek.types.isIncompleteValueType(*state.types, resolved.fullType)) {
		return creek.emit_state.failEmit(state, "struct or union member has incomplete or recursive value type");
	}
	if (fp.string.size(resolved.name) > 0) packState.sawNamedMember = true;
	if (!isUnion) advancePackOffsetForField(*state.types, recordId, resolved.fullType, spec.alignBytes, packState);
	if (promotion == creek.types.FieldPromotion.usingField
		&& creek.types.usingTargetRecord(*state.types, resolved.fullType) == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "`using` struct member field must be an embedded value struct or union (pointer `using` is not supported)");
	return creek.types.addRecordField(*state.types, recordId, fp.string.slice(resolved.name), resolved.fullType, fieldMutabilityOf(resolved.topQuals), promotion, defaultInitNode, defaultInitRoot, resolved.topQuals, spec.alignBytes);
}

// bounded: `creek.emit_state.maxEmitDepth`, enum definitions
/// Resolves an `enum_specifier`, `enum_struct_specifier`, or `enum_definition` CST node into its underlying integer `TypeId`.
///
/// Params:
///   state = Emitter state.
///   node = `enum_specifier` / `enum_struct_specifier` / `enum_definition` CST entity.
///   depth = Recursion depth counter.
///   attrHint = Whether an enclosing attribute-bearing declaration targets this `enum`.
///   scopeKind = Whether this is a scoped `enum struct` or unscoped `enum`.
///
/// Returns: Enum `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(resolveEnumSpecifier(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId resolveEnumSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0, EnumAttrHint attrHint = EnumAttrHint.plain, creek.types.EnumScopeKind scopeKind = creek.types.EnumScopeKind.unscoped) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	immutable isScoped = scopeKind == creek.types.EnumScopeKind.scoped;
	const rules = &state.grammar.rules;
	immutable hasBody = fp.string.contains(cstTrimmedText(state, node), "{");
	creek.types.TypeId underlyingType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable typeSpecNode = findDirectChild(state, node, rules.enumTypeSpecifier);
	if (typeSpecNode != ecrs.registry.invalidEntity) {
		immutable specList = findDirectChild(state, typeSpecNode, rules.specifierQualifierList);
		if (specList != ecrs.registry.invalidEntity) {
			immutable resolvedSpec = resolveDeclSpecifiers(state, specList, depth + 1);
			if (resolvedSpec.ok && resolvedSpec.baseType != creek.types.invalidType)
				underlyingType = resolvedSpec.baseType;
		}
	}
	const(char)[] tagName;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.qualifiedIdentifier) {
			tagName = extractIdentifierText(state, child);
			break;
		}
	}
	if (!hasBody && tagName.length > 0) {
		immutable existing = creek.emit_state.lookupTag(state, tagName);
		if (existing != creek.types.invalidType) return existing;
	}

	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) enumAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(enumAttrs);
	creek.emit_attr.collectAttributes(state, node, enumAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	creek.types.TypeId enumType = underlyingType;
	if (hasBody && (attrHint == EnumAttrHint.attributed || fp.dynarray.size(enumAttrs) > 0)) {
		immutable distinctEnum = creek.types.makeDistinctCopy(*state.types, underlyingType);
		if (distinctEnum != creek.types.invalidType) {
			enumType = distinctEnum;
			creek.types.markEnumTag(*state.types, distinctEnum, tagName, state.currentNamespace, scopeKind);
		}
	} else if (isScoped) {
		immutable scopedEnum = creek.types.makeScopedEnum(*state.types, underlyingType, tagName, state.currentNamespace);
		if (scopedEnum != creek.types.invalidType) enumType = scopedEnum;
	} else if (tagName.length > 0) {
		immutable namedEnum = creek.types.makeNamedEnum(*state.types, underlyingType, tagName, state.currentNamespace);
		if (namedEnum != creek.types.invalidType) enumType = namedEnum;
	}

	size_t enumNs = 0;
	if (hasBody && tagName.length > 0 && state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek) {
		immutable createdNs = creek.emit_ns.getOrCreateTypeNamespace(state, enumType, state.currentNamespace, tagName);
		if (createdNs != fp.pointer.notFound) {
			enumNs = createdNs;
			if (state.inExportedScope) state.namespaces[enumNs].isExported = true;
			creek.types.setTypeNamespace(*state.types, enumType, enumNs);
		}
	}

	long nextValue = 0;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule != rules.qualifiedIdentifier && childRule != rules.enumTypeSpecifier)
			collectEnumerators(state, child, enumType, nextValue, enumNs, isScoped, depth + 1);
	}
	if (tagName.length > 0)
		cast(void) creek.emit_state.registerTag(state, tagName, enumType);
	if (fp.dynarray.size(enumAttrs) > 0) {
		immutable enumDoir = creek.types.ensureDoirType(*state.types, enumType, state.typesBlock, *state.strings);
		if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(enumAttrs), creek.types.AttrTarget.type_, enumDoir))
			return creek.types.invalidType;
	}
	return state.failed ? creek.types.invalidType : enumType;
}

// bounded: `creek.emit_state.maxEmitDepth`, walking enumerator_list
private void collectEnumerators(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId enumType, ref long nextValue, size_t enumNs, bool isScoped, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.enumerator) {
		const(char)[] name;
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (childRule == rules.identifier && name.length == 0) {
				name = extractIdentifierText(state, child);
			} else if (childRule != rules.identifier) {
				auto evaluated = evaluateConstantExpr(state, child, depth + 1);
				scope(exit) freeConstantValue(evaluated);
				if (evaluated.kind == ConstantKind.integer) nextValue = evaluated.signedValue;
			}
		}
		if (name.length > 0) {
			creek.emit_state.SymbolEntry entry;
			const copy = fp.string.clone(name);
			if (!copy.isNull) {
				entry.name = cast(fp.string.String) copy.get;
				entry.typeId = enumType;
				entry.kind = creek.emit_state.SymbolKind.enumConstant;
				entry.constantValue = nextValue;
				fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) evAttrs;
				scope(exit) creek.emit_attr.freeRawAttributes(evAttrs);
				creek.emit_attr.collectAttributes(state, node, evAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
				if (fp.dynarray.size(evAttrs) > 0) {
					immutable evId = materializeAttributedEnumerator(state, enumType, nextValue);
					if (evId != doir.core.strings.refused) {
						const doirCopy = fp.string.clone(doir.core.strings.text(*state.strings, evId));
						if (!doirCopy.isNull) entry.doirName = cast(fp.string.String) doirCopy.get;
						cast(void) creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(evAttrs), creek.types.AttrTarget.enumerator, evId);
					}
				}
				if (enumNs != 0)
					registerEnumScopedConstant(state, enumNs, name, enumType, nextValue, fp.string.slice(entry.doirName));
				immutable memberIdx = fp.dynarray.size(creek.types.typeOf(*state.types, enumType).enumMembers);
				cast(void) creek.types.addEnumMember(*state.types, enumType, name, nextValue);
				if (fp.string.size(entry.doirName) > 0)
					creek.types.setEnumMemberDoirName(*state.types, enumType, memberIdx, fp.string.slice(entry.doirName));
				if (!isScoped)
					cast(void) creek.emit_state.registerSymbol(state, entry);
				else
					creek.emit_state.freeSymbolEntry(entry);
			}
		}
		++nextValue;
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectEnumerators(state, child, enumType, nextValue, enumNs, isScoped, depth + 1);
}

private void registerEnumScopedConstant(ref creek.emit_state.EmitState state, size_t enumNs, const(char)[] name, creek.types.TypeId enumType, long enumValue, const(char)[] doirName) {
	immutable savedNs = state.currentNamespace;
	immutable savedInType = state.inTypeBody;
	immutable savedInFn = state.inFunction;
	state.currentNamespace = enumNs;
	state.inTypeBody = true;
	state.inFunction = false;
	scope(exit) {
		state.currentNamespace = savedNs;
		state.inTypeBody = savedInType;
		state.inFunction = savedInFn;
	}
	creek.emit_state.SymbolEntry copyEntry;
	const nCopy = fp.string.clone(name);
	if (nCopy.isNull) return;
	copyEntry.name = cast(fp.string.String) nCopy.get;
	if (doirName.length > 0) {
		const dCopy = fp.string.clone(doirName);
		if (!dCopy.isNull) copyEntry.doirName = cast(fp.string.String) dCopy.get;
	}
	copyEntry.typeId = enumType;
	copyEntry.kind = creek.emit_state.SymbolKind.enumConstant;
	copyEntry.constantValue = enumValue;
	copyEntry.ownerNamespace = enumNs;
	cast(void) creek.emit_state.registerSymbol(state, copyEntry);
}

private doir.core.strings.StringId materializeAttributedEnumerator(ref creek.emit_state.EmitState state, creek.types.TypeId enumType, long enumValue) {
	immutable evId = creek.emit_state.freshName(state, "_c_ev_");
	immutable typeDoir = creek.types.ensureDoirType(*state.types, enumType, state.typesBlock, *state.strings);
	immutable isSigned = creek.types.isSignedKind(creek.types.typeOf(*state.types, enumType).kind);
	immutable constVal = (isSigned && enumValue < 0)
		? doir.core.components.ast.negativeIntegerConstant(0UL - cast(ulong) enumValue)
		: doir.core.components.ast.integerConstant(cast(ulong) enumValue);
	if (doir.core.builders.pushConstant(state.rootBlock, evId, typeDoir, constVal) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return evId;
}

private creek.types.TypeId applyPointerStars(ref creek.emit_state.EmitState state, ecrs.registry.EntityId pointerNode, creek.types.TypeId baseType, ref creek.types.PointerQualifiers pendingQuals) @trusted {
	const text = cstTrimmedText(state, pointerNode);
	creek.types.TypeId current = baseType;
	size_t cursor = 0;
	while (cursor < text.length) {
		if (text[cursor] == '[') {
			cursor = skipBalancedBrackets(text, cursor);
			continue;
		}
		if (text[cursor] == '*') {
			current = creek.types.makePointer(*state.types, current, pendingQuals);
			if (current == creek.types.invalidType) return creek.types.invalidType;
			pendingQuals = creek.types.PointerQualifiers.none;
			++cursor;
		} else if (isWordStart(text[cursor])) {
			immutable start = cursor;
			while (cursor < text.length && isWordCont(text[cursor])) ++cursor;
			if (!accumulatePointerWord(state, text[start .. cursor], pendingQuals))
				return creek.types.invalidType;
		} else {
			++cursor;
		}
	}
	return creek.emit_attr.applyTypeUseAttributes(state, pointerNode, current, 0);
}

private size_t skipBalancedBrackets(const(char)[] text, size_t start) @safe {
	size_t depth = 1;
	size_t cursor = start + 1;
	while (cursor < text.length && depth > 0) {
		if (text[cursor] == '[') ++depth;
		else if (text[cursor] == ']') --depth;
		++cursor;
	}
	return cursor;
}

private creek.types.TypeWarningFlag extractTypeWarningFlags(const(creek.emit_attr.RawAttribute)[] rawAttrs) @safe {
	ubyte bits = 0;
	if (creek.emit_attr.hasNodiscardAttr(rawAttrs)) bits |= cast(ubyte) creek.types.TypeWarningFlag.nodiscard;
	if (creek.emit_attr.hasDeprecatedAttr(rawAttrs)) bits |= cast(ubyte) creek.types.TypeWarningFlag.deprecated_;
	return cast(creek.types.TypeWarningFlag) bits;
}

private bool accumulatePointerWord(ref creek.emit_state.EmitState state, const(char)[] word, ref creek.types.PointerQualifiers pendingQuals) {
	if (word == "volatile" || word == "__volatile" || word == "__volatile__")
		pendingQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) pendingQuals | cast(ubyte) creek.types.PointerQualifiers.volatile_);
	else if (word == "_Atomic")
		pendingQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) pendingQuals | cast(ubyte) creek.types.PointerQualifiers.atomic_);
	else if (word == "const" || word == "__const" || word == "__const__")
		pendingQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) pendingQuals | cast(ubyte) creek.types.PointerQualifiers.const_);
	else if (word == "restrict" || word == "__restrict" || word == "__restrict__")
		pendingQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) pendingQuals | cast(ubyte) creek.types.PointerQualifiers.restrict_);
	return true;
}

private bool isWordStart(char byteChar) @safe {
	return (byteChar >= 'a' && byteChar <= 'z') || (byteChar >= 'A' && byteChar <= 'Z') || byteChar == '_';
}

private bool isWordCont(char byteChar) @safe {
	return isWordStart(byteChar) || (byteChar >= '0' && byteChar <= '9');
}

private struct DeclaratorSuffixOutputs {
	StringArray* parameterNames = null;
	ParamStageArray* paramStages = null;
	fp.dynarray.DynamicArray!bool* paramIsConst = null;
	ParamQualArray* paramQuals = null;
	ParamDefaultArray* paramDefaults = null;
	ecrs.registry.EntityId* vlaLength = null;
	size_t* staticCount = null;
	bool* explicitZeroArray = null;
	ZeroArrayPolicy zeroPolicy = ZeroArrayPolicy.forbid;
}

private bool collectDirectDeclaratorParts(ref creek.emit_state.EmitState state, ecrs.registry.EntityId directNode, ref ecrs.registry.EntityId groupedInner, ref const(char)[] directName, ref fp.string.String opDeclName, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) suffixes) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, directNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.declarator || childRule == rules.abstractDeclarator) {
			groupedInner = child;
		} else if (childRule == rules.operatorDeclaratorName) {
			if (!creek.emit_operator.extractOperatorDeclaratorName(state, child, opDeclName)) return false;
			directName = fp.string.slice(opDeclName);
		} else if (childRule == rules.qualifiedIdentifier) {
			directName = extractIdentifierText(state, child);
		} else if (childRule == rules.declaratorSuffix || childRule == rules.arrayDeclaratorSuffix || childRule == rules.functionDeclaratorSuffix) {
			if (!fp.dynarray.pushBack(suffixes, child)) return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, direct declarator & suffix application
private DeclaratorResult resolveDirectDeclarator(ref creek.emit_state.EmitState state, ecrs.registry.EntityId directNode, creek.types.TypeId outerType, size_t depth, creek.types.PointerQualifiers topQuals, ZeroArrayPolicy zeroPolicy) @trusted {
	DeclaratorResult result;
	ecrs.registry.EntityId groupedInner = ecrs.registry.invalidEntity;
	const(char)[] directName;
	fp.string.String opDeclName;
	scope(exit) fp.string.free(opDeclName);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) suffixes;
	scope(exit) fp.dynarray.free(suffixes);
	if (!collectDirectDeclaratorParts(state, directNode, groupedInner, directName, opDeclName, suffixes))
		return result;

	creek.types.TypeId wrapped = outerType;
	ArrayDimSpec[8] revDims;
	ubyte revDimCount = 0;
	creek.types.TypeId vlaLeaf = outerType;
	bool sawExplicitZero = false;
	// Apply suffixes from right to left (`int a[2][3]` -> array of 2 arrays of 3 ints).
	for (size_t index = fp.dynarray.size(suffixes); index > 0; --index) {
		ecrs.registry.EntityId stepVlaExpr = ecrs.registry.invalidEntity;
		size_t stepStaticCount = 0;
		bool stepExplicitZero = false;
		immutable prevWrapped = wrapped;
		auto outputs = DeclaratorSuffixOutputs(
			index == 1 ? &result.parameterNames : null,
			index == 1 ? &result.paramStages : null,
			index == 1 ? &result.paramIsConst : null,
			index == 1 ? &result.paramQuals : null,
			index == 1 ? &result.paramDefaults : null,
			&stepVlaExpr, &stepStaticCount, &stepExplicitZero, zeroPolicy);
		wrapped = applyDeclaratorSuffix(state, suffixes[index - 1], wrapped, topQuals, outputs, depth + 1);
		if (wrapped == creek.types.invalidType) {
			freeDeclarator(result);
			return result;
		}
		if (index == 1 && stepExplicitZero) sawExplicitZero = true;
		if (stepVlaExpr != ecrs.registry.invalidEntity || revDimCount > 0) {
			if (revDimCount == 0) vlaLeaf = prevWrapped;
			if (revDimCount < 8)
				revDims[revDimCount++] = ArrayDimSpec(stepStaticCount, stepVlaExpr);
		}
	}
	if (revDimCount > 0) {
		result.vlaDimCount = revDimCount;
		result.vlaLeafType = vlaLeaf;
		foreach (i; 0 .. revDimCount)
			result.vlaDims[i] = revDims[revDimCount - 1 - i];
		result.vlaLengthExpr = result.vlaDims[0].runtimeExpr;
	}
	if (groupedInner != ecrs.registry.invalidEntity) {
		auto inner = resolveDeclarator(state, groupedInner, wrapped, depth + 1, topQuals, zeroPolicy);
		freeDeclarator(result);
		return inner;
	}
	if (directName.length > 0) {
		const copy = fp.string.clone(directName);
		if (copy.isNull) {
			freeDeclarator(result);
			return result;
		}
		result.name = cast(fp.string.String) copy.get;
	}
	result.fullType = wrapped;
	result.topQuals = topQuals;
	result.isExplicitZeroArray = sawExplicitZero;
	result.ok = true;
	return result;
}

private alias TypeIdArray = fp.dynarray.DynamicArray!(creek.types.TypeId);
private alias StringArray = fp.dynarray.DynamicArray!(fp.string.String);
private alias ParamStageArray = fp.dynarray.DynamicArray!(creek.types.ParamStage);
private alias ParamQualArray = fp.dynarray.DynamicArray!(creek.types.PointerQualifiers);
private alias ParamDefaultArray = fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo);

// bounded: `creek.emit_state.maxEmitDepth`, array and function declarator suffixes
private creek.types.TypeId applyDeclaratorSuffix(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, creek.types.TypeId innerType, creek.types.PointerQualifiers elemQuals, ref DeclaratorSuffixOutputs outputs, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, suffixNode).ruleId;
	if (rule == rules.declaratorSuffix) {
		foreach (child; parse.cst.childrenOf(*state.store, suffixNode)) {
			immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (childRule == rules.arrayDeclaratorSuffix || childRule == rules.functionDeclaratorSuffix)
				return applyDeclaratorSuffix(state, child, innerType, elemQuals, outputs, depth + 1);
		}
		return innerType;
	}
	if (rule == rules.arrayDeclaratorSuffix) {
		size_t count = 0;
		foreach (child; parse.cst.childrenOf(*state.store, suffixNode)) {
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.assignmentExpression) {
				auto evaluated = evaluateConstantExpr(state, child, depth + 1);
				scope(exit) freeConstantValue(evaluated);
				if (evaluated.kind == ConstantKind.integer) {
					if (evaluated.signedValue == 0 && outputs.zeroPolicy == ZeroArrayPolicy.allowInRecord) {
						count = 0;
						if (outputs.explicitZeroArray !is null) *outputs.explicitZeroArray = true;
					} else if (evaluated.signedValue <= 0) {
						cast(void) creek.emit_state.failEmit(state, "array size must be a positive integer constant");
						return creek.types.invalidType;
					} else {
						count = cast(size_t) evaluated.signedValue;
						if (outputs.staticCount !is null) *outputs.staticCount = count;
					}
				} else if (outputs.vlaLength !is null) {
					*outputs.vlaLength = child;
				}
			}
		}
		immutable elemMut = isConstBinding(state, elemQuals)
			? creek.types.ArrayElementMutability.constant_
			: creek.types.ArrayElementMutability.mutable_;
		return creek.types.makeArray(*state.types, innerType, count, elemMut);
	}
	if (rule == rules.functionDeclaratorSuffix)
		return applyFunctionSuffix(state, suffixNode, innerType, outputs.parameterNames, outputs.paramStages, outputs.paramIsConst, outputs.paramQuals, outputs.paramDefaults, depth + 1);
	return innerType;
}

private bool validateTrailingParamDefaults(ref creek.emit_state.EmitState state, const(creek.types.TypeId)[] paramTypes, const(creek.types.ParamDefaultInfo)[] defaults) {
	bool sawDefault = false;
	foreach (i, ref defInfo; defaults) {
		if (defInfo.hasDefault) {
			if (creek.types.typeOf(*state.types, paramTypes[i]).kind == creek.types.TypeKind.void_)
				return creek.emit_state.failEmit(state, "`void` parameter cannot have a default value");
			sawDefault = true;
		} else if (sawDefault) {
			return creek.emit_state.failEmit(state, "non-default parameter cannot follow a parameter with a default value");
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, function parameter list resolution
private creek.types.TypeId applyFunctionSuffix(ref creek.emit_state.EmitState state, ecrs.registry.EntityId fnSuffixNode, creek.types.TypeId returnType, StringArray* parameterNames, ParamStageArray* paramStagesOut, fp.dynarray.DynamicArray!bool* paramIsConstOut, ParamQualArray* paramQualsOut, ParamDefaultArray* paramDefaultsOut, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	fp.dynarray.DynamicArray!(creek.types.TypeId) paramTypes;
	scope(exit) fp.dynarray.free(paramTypes);
	fp.dynarray.DynamicArray!(creek.types.ParamStage) stages;
	scope(exit) fp.dynarray.free(stages);
	fp.dynarray.DynamicArray!bool constFlags;
	scope(exit) fp.dynarray.free(constFlags);
	ParamQualArray qualFlags;
	scope(exit) fp.dynarray.free(qualFlags);
	fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo) defaults;
	scope(exit) fp.dynarray.free(defaults);
	fp.dynarray.DynamicArray!(fp.string.String) localNames;
	scope(exit) {
		foreach (ref item; fp.dynarray.slice(localNames)) fp.string.free(item);
		fp.dynarray.free(localNames);
	}
	fp.dynarray.DynamicArray!(fp.string.String) autoTpNames;
	scope(exit) {
		foreach (ref item; fp.dynarray.slice(autoTpNames)) fp.string.free(item);
		fp.dynarray.free(autoTpNames);
	}
	auto variadic = creek.types.VariadicKind.fixed;
	auto namesTarget = parameterNames !is null ? parameterNames : &localNames;

	immutable paramListNode = findDirectChild(state, fnSuffixNode, rules.parameterTypeList);
	if (paramListNode != ecrs.registry.invalidEntity) {
		if (fp.string.contains(cstTrimmedText(state, paramListNode), "..."))
			variadic = creek.types.VariadicKind.variadic;
		if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
		scope(exit) creek.emit_state.popScope(state);
		auto prevAutoTp = state.activeAutoTpNames;
		state.activeAutoTpNames = &autoTpNames;
		scope(exit) { state.activeAutoTpNames = prevAutoTp; prevAutoTp = null; }
		if (!collectFunctionParams(state, paramListNode, paramTypes, stages, constFlags, qualFlags, defaults, namesTarget, autoTpNames, depth + 1))
			return creek.types.invalidType;
	}
	if (!validateTrailingParamDefaults(state, fp.dynarray.slice(paramTypes), fp.dynarray.slice(defaults)))
		return creek.types.invalidType;
	if (fp.dynarray.size(autoTpNames) > 0 && !prependAutoDeducedParams(state, fp.dynarray.slice(autoTpNames), paramTypes, stages, constFlags, qualFlags, defaults, *namesTarget))
		return creek.types.invalidType;
	if (fp.dynarray.size(paramTypes) == 1 && creek.types.typeOf(*state.types, paramTypes[0]).kind == creek.types.TypeKind.void_) {
		fp.dynarray.clear(paramTypes);
		fp.dynarray.clear(stages);
		fp.dynarray.clear(constFlags);
		fp.dynarray.clear(qualFlags);
		fp.dynarray.clear(defaults);
		foreach (ref item; fp.dynarray.slice(*namesTarget)) fp.string.free(item);
		fp.dynarray.clear(*namesTarget);
	}
	bool hasParameterized = false;
	foreach (stage; fp.dynarray.slice(stages))
		if (stage != creek.types.ParamStage.runtime_) hasParameterized = true;
	if (!copyOutParamArrays(stages, constFlags, qualFlags, defaults, paramStagesOut, paramIsConstOut, paramQualsOut, paramDefaultsOut))
		return creek.types.invalidType;
	creek.types.TypeId effectiveReturn = returnType;
	if (effectiveReturn != creek.types.invalidType && creek.types.typeOf(*state.types, effectiveReturn).kind == creek.types.TypeKind.comptimeString)
		effectiveReturn = creek.types.makeSlice(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), creek.types.ArrayElementMutability.constant_);
	if (hasParameterized)
		return creek.types.makeParameterizedFunction(*state.types, effectiveReturn, fp.dynarray.slice(paramTypes), fp.dynarray.slice(stages), fp.dynarray.slice(*namesTarget), variadic, creek.types.FunctionStage.dual);
	return creek.types.makeFunction(*state.types, effectiveReturn, fp.dynarray.slice(paramTypes), variadic);
}

private bool copyOutParamArrays(ref const ParamStageArray stages, ref const fp.dynarray.DynamicArray!bool constFlags, ref const ParamQualArray qualFlags, ref const ParamDefaultArray defaults, ParamStageArray* paramStagesOut, fp.dynarray.DynamicArray!bool* paramIsConstOut, ParamQualArray* paramQualsOut, ParamDefaultArray* paramDefaultsOut) {
	if (paramStagesOut !is null)
		foreach (stage; fp.dynarray.slice(stages))
			if (!fp.dynarray.pushBack(*paramStagesOut, stage)) return false;
	if (paramIsConstOut !is null)
		foreach (flag; fp.dynarray.slice(constFlags))
			if (!fp.dynarray.pushBack(*paramIsConstOut, flag)) return false;
	if (paramQualsOut !is null)
		foreach (qual; fp.dynarray.slice(qualFlags))
			if (!fp.dynarray.pushBack(*paramQualsOut, qual)) return false;
	if (paramDefaultsOut !is null)
		foreach (defItem; fp.dynarray.slice(defaults))
			if (!fp.dynarray.pushBack(*paramDefaultsOut, defItem)) return false;
	return true;
}

private bool prependAutoDeducedParams(ref creek.emit_state.EmitState state, const(fp.string.String)[] autoTpNames, ref fp.dynarray.DynamicArray!(creek.types.TypeId) paramTypes, ref fp.dynarray.DynamicArray!(creek.types.ParamStage) stages, ref fp.dynarray.DynamicArray!bool constFlags, ref ParamQualArray qualFlags, ref fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo) defaults, ref fp.dynarray.DynamicArray!(fp.string.String) namesTarget) {
	immutable typeMeta = creek.types.builtinType(*state.types, creek.types.TypeKind.type_);
	fp.dynarray.DynamicArray!(creek.types.TypeId) mergedTypes;
	fp.dynarray.DynamicArray!(creek.types.ParamStage) mergedStages;
	fp.dynarray.DynamicArray!bool mergedConsts;
	ParamQualArray mergedQuals;
	fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo) mergedDefaults;
	fp.dynarray.DynamicArray!(fp.string.String) mergedNames;
	foreach (ref tpName; autoTpNames) {
		const copy = fp.string.clone(fp.string.slice(tpName));
		if (copy.isNull || !fp.dynarray.pushBack(mergedTypes, typeMeta) || !fp.dynarray.pushBack(mergedStages, creek.types.ParamStage.deducedType)
			|| !fp.dynarray.pushBack(mergedConsts, false) || !fp.dynarray.pushBack(mergedQuals, creek.types.PointerQualifiers.none)
			|| !fp.dynarray.pushBack(mergedDefaults, creek.types.ParamDefaultInfo.init)
			|| !fp.dynarray.pushBack(mergedNames, cast(fp.string.String) copy.get)) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			fp.dynarray.free(mergedTypes);
			fp.dynarray.free(mergedStages);
			fp.dynarray.free(mergedConsts);
			fp.dynarray.free(mergedQuals);
			fp.dynarray.free(mergedDefaults);
			foreach (ref item; fp.dynarray.slice(mergedNames)) fp.string.free(item);
			fp.dynarray.free(mergedNames);
			return false;
		}
	}
	foreach (index; 0 .. fp.dynarray.size(paramTypes)) {
		immutable defItem = index < fp.dynarray.size(defaults) ? defaults[index] : creek.types.ParamDefaultInfo.init;
		immutable qualItem = index < fp.dynarray.size(qualFlags) ? qualFlags[index] : creek.types.PointerQualifiers.none;
		if (!fp.dynarray.pushBack(mergedTypes, paramTypes[index]) || !fp.dynarray.pushBack(mergedStages, stages[index])
			|| !fp.dynarray.pushBack(mergedConsts, constFlags[index]) || !fp.dynarray.pushBack(mergedQuals, qualItem)
			|| !fp.dynarray.pushBack(mergedDefaults, defItem)
			|| !fp.dynarray.pushBack(mergedNames, namesTarget[index])) {
			fp.dynarray.free(mergedTypes);
			fp.dynarray.free(mergedStages);
			fp.dynarray.free(mergedConsts);
			fp.dynarray.free(mergedQuals);
			fp.dynarray.free(mergedDefaults);
			fp.dynarray.free(mergedNames);
			return false;
		}
		namesTarget[index] = fp.string.String.init;
	}
	fp.dynarray.free(paramTypes);
	fp.dynarray.free(stages);
	fp.dynarray.free(constFlags);
	fp.dynarray.free(qualFlags);
	fp.dynarray.free(defaults);
	fp.dynarray.free(namesTarget);
	paramTypes = mergedTypes;
	stages = mergedStages;
	constFlags = mergedConsts;
	qualFlags = mergedQuals;
	defaults = mergedDefaults;
	namesTarget = mergedNames;
	return true;
}

/// Resolves an `auto_type_placeholder` CST node (`auto`, `const auto *`, `auto[]`, `auto[4]`) inside a type-constructor parameter pattern (`Option(auto)`).
package creek.types.TypeId resolveAutoPlaceholderNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (state.activeAutoTpNames is null) {
		cast(void) creek.emit_state.failEmit(state, "`auto` inside type-constructor arguments is only valid in function parameters");
		return creek.types.invalidType;
	}
	creek.types.TypeId baseType = synthesizeAutoParamType(state, *state.activeAutoTpNames);
	if (baseType == creek.types.invalidType) return creek.types.invalidType;
	const rules = &state.grammar.rules;
	const raw = cstTrimmedText(state, node);
	DeclSpecResult tmpSpec;
	tmpSpec.baseType = baseType;
	tmpSpec.hasTypeSpec = true;
	tmpSpec.isConst = fp.string.startsWith(raw, "const ") || fp.string.startsWith(raw, "const\t");
	if (!applyTypeBrackets(state, node, tmpSpec, depth + 1)) return creek.types.invalidType;
	baseType = tmpSpec.baseType;
	immutable quals = specQualifiers(tmpSpec);
	immutable absNode = findDirectChild(state, node, rules.abstractDeclarator);
	if (absNode != ecrs.registry.invalidEntity) {
		auto resolved = resolveDeclarator(state, absNode, baseType, depth + 1, quals);
		scope(exit) freeDeclarator(resolved);
		if (!resolved.ok) return creek.types.invalidType;
		baseType = resolved.fullType;
	}
	return baseType;
}

private creek.types.TypeId synthesizeAutoParamType(ref creek.emit_state.EmitState state, ref fp.dynarray.DynamicArray!(fp.string.String) autoTpNames) {
	if (state.grammar.dialect != creek.driver.Dialect.creek) {
		cast(void) creek.emit_state.failEmit(state, "`auto` function parameters require Creek mode (CK-AutoFn)");
		return creek.types.invalidType;
	}
	fp.string.String synthetic;
	if (!fp.string.concatenate(synthetic, "_auto_T") || !fp.string.numbers.appendUnsigned(synthetic, fp.dynarray.size(autoTpNames))) {
		fp.string.free(synthetic);
		return creek.types.invalidType;
	}
	immutable tpId = creek.types.makeTypeParam(*state.types, fp.string.slice(synthetic));
	if (tpId == creek.types.invalidType || !fp.dynarray.pushBack(autoTpNames, synthetic)) {
		fp.string.free(synthetic);
		return creek.types.invalidType;
	}
	return tpId;
}

private creek.types.TypeId adjustFunctionParamType(ref creek.emit_state.EmitState state, ref const DeclSpecResult spec, creek.types.TypeId paramType, ref creek.types.ParamStage stageOut) {
	stageOut = creek.types.ParamStage.runtime_;
	immutable paramKind = creek.types.typeOf(*state.types, paramType).kind;
	if (paramKind == creek.types.TypeKind.type_) {
		if (spec.isAuto) {
			cast(void) creek.emit_state.failEmit(state, "`auto type` parameters are not supported; use `constexpr type T` or `auto` parameters with `typeof(...)`");
			return creek.types.invalidType;
		}
		stageOut = creek.types.ParamStage.comptime_;
		return paramType;
	}
	if (spec.isComptime) {
		stageOut = creek.types.ParamStage.comptime_;
		if (paramKind == creek.types.TypeKind.array && creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, paramType).inner).kind == creek.types.TypeKind.char_)
			return creek.types.makeComptimeString(*state.types);
		return paramType;
	}
	if (paramKind == creek.types.TypeKind.array) {
		const arrInfo = creek.types.typeOf(*state.types, paramType);
		immutable arrQual = arrInfo.arrayConstElements ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none;
		return creek.types.makePointer(*state.types, arrInfo.inner, arrQual);
	}
	if (paramKind == creek.types.TypeKind.function_ || paramKind == creek.types.TypeKind.vaList)
		return creek.types.makePointer(*state.types, paramType);
	return paramType;
}

private void registerParamPreviewSymbol(ref creek.emit_state.EmitState state, const(char)[] paramName, creek.types.TypeId paramType, bool isParamConst, creek.types.PointerQualifiers paramTopQuals) {
	if (paramName.length == 0 || creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_) return;
	creek.emit_state.SymbolEntry paramSymbol;
	const copy = fp.string.clone(paramName);
	if (copy.isNull) return;
	paramSymbol.name = cast(fp.string.String) copy.get;
	paramSymbol.typeId = paramType;
	paramSymbol.kind = creek.emit_state.SymbolKind.localSlot;
	paramSymbol.isConst = isParamConst;
	paramSymbol.isVolatile = (cast(ubyte) paramTopQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	paramSymbol.isAtomic = (cast(ubyte) paramTopQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	cast(void) creek.emit_state.registerSymbol(state, paramSymbol);
}

private bool resolveOneFunctionParam(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref TypeIdArray paramTypes, ref ParamStageArray paramStages, ref fp.dynarray.DynamicArray!bool paramConstFlags, ref ParamQualArray paramQuals, ref ParamDefaultArray paramDefaults, StringArray* parameterNames, ref StringArray autoTpNames, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable specNode = findDirectChild(state, node, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return false;
	immutable spec = resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!spec.ok) return false;
	creek.types.TypeId baseParamType = spec.baseType;
	if (spec.isAuto && !spec.hasTypeSpec) {
		baseParamType = synthesizeAutoParamType(state, autoTpNames);
		if (baseParamType == creek.types.invalidType) return false;
		foreach (layer; 0 .. spec.autoSliceDepth) {
			immutable layerMut = spec.autoSliceConst[layer]
				? creek.types.ArrayElementMutability.constant_
				: creek.types.ArrayElementMutability.mutable_;
			baseParamType = creek.types.makeSlice(*state.types, baseParamType, layerMut);
		}
	}
	ecrs.registry.EntityId declNode = findDirectChild(state, node, rules.declarator);
	if (declNode == ecrs.registry.invalidEntity)
		declNode = findDirectChild(state, node, rules.abstractDeclarator);
	creek.types.TypeId paramType = baseParamType;
	auto paramTopQuals = specQualifiers(spec);
	fp.string.String paramName;
	if (declNode != ecrs.registry.invalidEntity) {
		auto resolved = resolveDeclarator(state, declNode, baseParamType, depth + 1, specQualifiers(spec));
		if (!resolved.ok) { freeDeclarator(resolved); return false; }
		paramType = resolved.fullType;
		paramTopQuals = resolved.topQuals;
		paramName = resolved.name;
		resolved.name = fp.string.String.init;
		freeDeclarator(resolved);
	}
	auto stage = creek.types.ParamStage.runtime_;
	immutable preDecayKind = creek.types.typeOf(*state.types, paramType).kind;
	paramType = adjustFunctionParamType(state, spec, paramType, stage);
	if (paramType == creek.types.invalidType) { fp.string.free(paramName); return false; }
	immutable paramKind = creek.types.typeOf(*state.types, paramType).kind;
	immutable isParamConst = (preDecayKind == creek.types.TypeKind.array && paramKind == creek.types.TypeKind.pointer)
		? false
		: isConstBinding(state, paramTopQuals);
	creek.types.ParamDefaultInfo defInfo;
	immutable defInitWrap = findDirectChild(state, node, rules.parameterDefaultInit);
	if (defInitWrap != ecrs.registry.invalidEntity) {
		immutable initExpr = findDirectChild(state, defInitWrap, rules.initializer);
		if (initExpr != ecrs.registry.invalidEntity)
			defInfo = creek.types.ParamDefaultInfo(initExpr, state.cstRoot, true);
	}
	registerParamPreviewSymbol(state, fp.string.slice(paramName), paramType, isParamConst, paramTopQuals);
	if (!fp.dynarray.pushBack(paramTypes, paramType) || !fp.dynarray.pushBack(paramStages, stage) || !fp.dynarray.pushBack(paramConstFlags, isParamConst) || !fp.dynarray.pushBack(paramQuals, paramTopQuals) || !fp.dynarray.pushBack(paramDefaults, defInfo)) {
		fp.string.free(paramName);
		return false;
	}
	if (parameterNames !is null) {
		if (!fp.dynarray.pushBack(*parameterNames, paramName)) { fp.string.free(paramName); return false; }
	} else {
		fp.string.free(paramName);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, walking parameter_list
private bool collectFunctionParams(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref TypeIdArray paramTypes, ref ParamStageArray paramStages, ref fp.dynarray.DynamicArray!bool paramConstFlags, ref ParamQualArray paramQuals, ref ParamDefaultArray paramDefaults, StringArray* parameterNames, ref StringArray autoTpNames, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.parameterDeclaration)
		return resolveOneFunctionParam(state, node, paramTypes, paramStages, paramConstFlags, paramQuals, paramDefaults, parameterNames, autoTpNames, depth);
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (!collectFunctionParams(state, child, paramTypes, paramStages, paramConstFlags, paramQuals, paramDefaults, parameterNames, autoTpNames, depth + 1)) return false;
	return true;
}

private creek.types.TypeId chooseIntegerLiteralType(ref const creek.types.TypeTable types, ulong value, bool hasUnsigned, uint longCount, bool isDecimal) {
	if (longCount >= 2)
		return creek.types.builtinType(types, hasUnsigned ? creek.types.TypeKind.ullong : creek.types.TypeKind.llong);
	if (longCount == 1)
		return creek.types.builtinType(types, hasUnsigned ? creek.types.TypeKind.ulong_ : creek.types.TypeKind.long_);
	if (hasUnsigned) {
		if (value <= uint.max) return creek.types.builtinType(types, creek.types.TypeKind.uint_);
		return creek.types.builtinType(types, creek.types.TypeKind.ulong_);
	}
	if (value <= int.max) return creek.types.builtinType(types, creek.types.TypeKind.int_);
	if (!isDecimal && value <= uint.max) return creek.types.builtinType(types, creek.types.TypeKind.uint_);
	if (value <= cast(ulong) long.max) return creek.types.builtinType(types, creek.types.TypeKind.long_);
	return creek.types.builtinType(types, creek.types.TypeKind.ulong_);
}

private bool decodeSingleQuotedString(const(char)[] literal, ref fp.string.String output) {
	size_t cursor = 0;
	while (cursor < literal.length && literal[cursor] != '"') ++cursor;
	if (cursor >= literal.length) return false;
	size_t openQuotes = 0;
	while (cursor + openQuotes < literal.length && literal[cursor + openQuotes] == '"')
		++openQuotes;
	if (openQuotes >= 3 && literal.length >= cursor + openQuotes * 2) {
		bool closingOk = true;
		foreach (quotePos; 0 .. openQuotes)
			if (literal[$ - 1 - quotePos] != '"') closingOk = false;
		if (closingOk)
			return fp.string.concatenate(output, literal[cursor + openQuotes .. $ - openQuotes]);
	}
	++cursor;
	while (cursor < literal.length && literal[cursor] != '"') {
		immutable byteChar = literal[cursor++];
		if (byteChar == '\\' && cursor < literal.length) {
			if (literal[cursor] == 'u' || literal[cursor] == 'U') {
				immutable codepoint = decodeEscapeCodepoint(literal, cursor);
				if (!appendUtf8Codepoint(output, codepoint)) return false;
				continue;
			}
			immutable char[1] escapedByte = [cast(char) decodeEscapeByte(literal, cursor)];
			if (!fp.string.concatenate(output, escapedByte[])) return false;
			continue;
		}
		immutable char[1] single = [byteChar];
		if (!fp.string.concatenate(output, single[])) return false;
	}
	return true;
}

private uint decodeHexCodepoint(const(char)[] text, ref size_t cursor, size_t digitCount) {
	uint codepoint = 0;
	foreach (_; 0 .. digitCount) {
		if (cursor >= text.length || !fp.string.ascii.isHexDigit(text[cursor])) break;
		immutable byteChar = text[cursor++];
		immutable digit = byteChar <= '9' ? byteChar - '0' : (byteChar <= 'F' ? 10 + byteChar - 'A' : 10 + byteChar - 'a');
		codepoint = (codepoint << 4) | digit;
	}
	return codepoint;
}

private uint decodeEscapeCodepoint(const(char)[] text, ref size_t cursor) {
	if (cursor < text.length && text[cursor] == 'u') {
		++cursor;
		return decodeHexCodepoint(text, cursor, 4);
	}
	if (cursor < text.length && text[cursor] == 'U') {
		++cursor;
		return decodeHexCodepoint(text, cursor, 8);
	}
	return decodeEscapeByte(text, cursor);
}

private uint decodeUtf8Char(const(char)[] text, ref size_t cursor) @safe {
	if (cursor >= text.length) return 0;
	immutable ubyte lead = cast(ubyte) text[cursor++];
	if (lead < 0x80u) return lead;
	uint codepoint = 0;
	size_t extra = 0;
	if ((lead & 0xE0u) == 0xC0u) {
		codepoint = lead & 0x1Fu;
		extra = 1;
	} else if ((lead & 0xF0u) == 0xE0u) {
		codepoint = lead & 0x0Fu;
		extra = 2;
	} else if ((lead & 0xF8u) == 0xF0u) {
		codepoint = lead & 0x07u;
		extra = 3;
	} else {
		return lead;
	}
	foreach (_; 0 .. extra) {
		if (cursor >= text.length) break;
		codepoint = (codepoint << 6) | (cast(ubyte) text[cursor++] & 0x3Fu);
	}
	return codepoint;
}

private bool appendUtf8Codepoint(ref fp.string.String output, uint codepoint) {
	if (codepoint <= 0x7Fu) {
		immutable char[1] bytes = [cast(char) codepoint];
		return fp.string.concatenate(output, bytes[]);
	}
	if (codepoint <= 0x7FFu) {
		immutable char[2] bytes = [cast(char) (0xC0u | (codepoint >> 6)), cast(char) (0x80u | (codepoint & 0x3Fu))];
		return fp.string.concatenate(output, bytes[]);
	}
	if (codepoint <= 0xFFFFu) {
		immutable char[3] bytes = [cast(char) (0xE0u | (codepoint >> 12)), cast(char) (0x80u | ((codepoint >> 6) & 0x3Fu)), cast(char) (0x80u | (codepoint & 0x3Fu))];
		return fp.string.concatenate(output, bytes[]);
	}
	immutable char[4] bytes = [cast(char) (0xF0u | (codepoint >> 18)), cast(char) (0x80u | ((codepoint >> 12) & 0x3Fu)), cast(char) (0x80u | ((codepoint >> 6) & 0x3Fu)), cast(char) (0x80u | (codepoint & 0x3Fu))];
	return fp.string.concatenate(output, bytes[]);
}

private ubyte decodeEscapeByte(const(char)[] text, ref size_t cursor) {
	immutable escaped = text[cursor++];
	switch (escaped) {
		case 'n':
			return '\n';
		case 'r':
			return '\r';
		case 't':
			return '\t';
		case 'v':
			return '\v';
		case 'f':
			return '\f';
		case 'a':
			return '\a';
		case 'b':
			return '\b';
		case '\\':
			return '\\';
		case '\'':
			return '\'';
		case '"':
			return '"';
		case '?':
			return '?';
		case 'x':
			uint hexVal = 0;
			while (cursor < text.length && fp.string.ascii.isHexDigit(text[cursor])) {
				immutable byteChar = text[cursor++];
				immutable digit = byteChar <= '9' ? byteChar - '0' : (byteChar <= 'F' ? 10 + byteChar - 'A' : 10 + byteChar - 'a');
				hexVal = (hexVal << 4) | digit;
			}
			return cast(ubyte) hexVal;
		default:
			if (escaped >= '0' && escaped <= '7') {
				uint octVal = escaped - '0';
				foreach (_; 0 .. 2) {
					if (cursor < text.length && text[cursor] >= '0' && text[cursor] <= '7')
						octVal = (octVal << 3) | (text[cursor++] - '0');
				}
				return cast(ubyte) octVal;
			}
			return cast(ubyte) escaped;
	}
}

private ConstantValue evalPredefinedConstant(ref creek.emit_state.EmitState state, const(char)[] text) {
	ConstantValue result;
	if (text == "true") {
		result.kind = ConstantKind.integer;
		result.signedValue = 1;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	} else if (text == "false") {
		result.kind = ConstantKind.integer;
		result.signedValue = 0;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	} else if (text == "nullptr") {
		result.kind = ConstantKind.nullPointer;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.nullptrT);
	}
	return result;
}

// bounded: `creek.emit_state.maxEmitDepth`, constant cast folding
private ConstantValue evalConstantCast(ref creek.emit_state.EmitState state, ecrs.registry.EntityId typeNode, ecrs.registry.EntityId exprNode, size_t depth) @trusted {
	immutable targetType = resolveTypeName(state, typeNode, depth);
	if (targetType == creek.types.invalidType) return ConstantValue.init;
	auto inner = evaluateConstantExpr(state, exprNode, depth);
	scope(exit) freeConstantValue(inner);
	if (inner.kind != ConstantKind.integer && inner.kind != ConstantKind.floating) return ConstantValue.init;
	return foldConstantCast(state, targetType, inner);
}

private long maskConstantInteger(long value, creek.types.TypeKind kind) @safe {
	if (kind == creek.types.TypeKind.bool_) return value != 0 ? 1 : 0;
	immutable bits = creek.types.scalarBits(kind);
	if (bits == 0 || bits >= 64) return value;
	immutable ulong mask = (1UL << bits) - 1UL;
	immutable ulong masked = cast(ulong) value & mask;
	if (!creek.types.isSignedKind(kind)) return cast(long) masked;
	immutable shift = 64 - bits;
	return (cast(long) (masked << shift)) >> shift;
}

private long maskConstantIntegerType(ref const creek.types.TypeTable types, long value, creek.types.TypeId typeId) {
	const info = creek.types.typeOf(types, typeId);
	if (info.kind == creek.types.TypeKind.bitInt_) {
		if (info.bitIntWidth == 0 || info.bitIntWidth >= 64) return value;
		immutable ulong mask = (1UL << info.bitIntWidth) - 1UL;
		immutable ulong masked = cast(ulong) value & mask;
		if (info.bitIntUnsigned) return cast(long) masked;
		immutable shift = 64 - info.bitIntWidth;
		return (cast(long) (masked << shift)) >> shift;
	}
	return maskConstantInteger(value, info.kind);
}

private ConstantValue foldConstantCast(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, ref const ConstantValue inner) @trusted {
	ConstantValue result;
	if (creek.types.isWideBitInt(*state.types, targetType)
		|| (inner.typeId != creek.types.invalidType && creek.types.isWideBitInt(*state.types, inner.typeId)))
		return result;
	immutable targetKind = creek.types.typeOf(*state.types, targetType).kind;
	if (targetKind == creek.types.TypeKind.pointer && inner.kind == ConstantKind.integer && inner.signedValue == 0) {
		result.kind = ConstantKind.nullPointer;
		result.typeId = targetType;
		return result;
	}
	if (creek.types.isIntegerKind(targetKind) && inner.kind == ConstantKind.integer) {
		result.kind = ConstantKind.integer;
		result.signedValue = maskConstantIntegerType(*state.types, inner.signedValue, targetType);
		result.isUnsigned = !creek.types.isSignedIntegerType(*state.types, targetType);
		result.typeId = targetType;
		return result;
	}
	if (creek.types.isIntegerKind(targetKind) && inner.kind == ConstantKind.floating) {
		result.kind = ConstantKind.integer;
		immutable isUnsignedTarget = !creek.types.isSignedIntegerType(*state.types, targetType) && targetKind != creek.types.TypeKind.bool_;
		immutable long rawInt = isUnsignedTarget
			? cast(long) cast(ulong) inner.floatValue
			: cast(long) inner.floatValue;
		result.signedValue = targetKind == creek.types.TypeKind.bool_
			? (inner.floatValue != 0.0 ? 1 : 0)
			: maskConstantIntegerType(*state.types, rawInt, targetType);
		result.isUnsigned = !creek.types.isSignedIntegerType(*state.types, targetType);
		result.typeId = targetType;
		return result;
	}
	if (creek.types.isFloatKind(targetKind) && (inner.kind == ConstantKind.integer || inner.kind == ConstantKind.floating)) {
		result.kind = ConstantKind.floating;
		immutable double rawValue = inner.kind == ConstantKind.floating
			? inner.floatValue
			: (inner.isUnsigned ? cast(double) cast(ulong) inner.signedValue : cast(double) inner.signedValue);
		result.floatValue = targetKind == creek.types.TypeKind.float_ ? cast(double) cast(float) rawValue : rawValue;
		result.typeId = targetType;
		return result;
	}
	return result;
}

// bounded: `creek.emit_state.maxEmitDepth`, constant unary folding
private ConstantValue evalConstantUnary(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	const rawText = cstTrimmedText(state, node);
	if (fp.string.startsWith(rawText, "__extension__") && children.length > 0)
		return evaluateConstantExpr(state, children[$ - 1], depth);
	if (fp.string.startsWith(rawText, "constexpr") && children.length > 0)
		return evaluateComptimeOrFold(state, children[$ - 1], creek.types.invalidType, depth);
	if (fp.string.startsWith(rawText, "sizeof") || fp.string.startsWith(rawText, "alignof") || fp.string.startsWith(rawText, "_Alignof") || fp.string.startsWith(rawText, "__alignof"))
		return evalConstantSizeof(state, children, !fp.string.startsWith(rawText, "sizeof"), depth);
	if (children.length == 1) return evaluateConstantExpr(state, children[0], depth);
	if (children.length == 2 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == state.grammar.rules.unaryOperator) {
		const opText = normalizeOperatorToken(cstTrimmedText(state, children[0]));
		auto operand = evaluateConstantExpr(state, children[1], depth);
		if (operand.kind == ConstantKind.integer) {
			if (creek.types.isWideBitInt(*state.types, operand.typeId)) {
				if (opText == "+") return operand;
				if (opText == "-") {
					operand.isWideNegated = !operand.isWideNegated;
					return operand;
				}
				freeConstantValue(operand);
				return ConstantValue.init;
			}
			if (opText == "!") {
				operand.signedValue = operand.signedValue == 0 ? 1 : 0;
				operand.isUnsigned = false;
				operand.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
				return operand;
			}
			immutable promotedType = creek.types.typeOf(*state.types, operand.typeId).kind == creek.types.TypeKind.bitInt_
				? operand.typeId
				: creek.types.integerPromote(*state.types, operand.typeId);
			operand.typeId = promotedType;
			operand.isUnsigned = !creek.types.isSignedIntegerType(*state.types, promotedType);
			immutable long promotedVal = maskConstantIntegerType(*state.types, operand.signedValue, promotedType);
			if (opText == "-") operand.signedValue = maskConstantIntegerType(*state.types, cast(long) (0UL - cast(ulong) promotedVal), promotedType);
			else if (opText == "~") operand.signedValue = maskConstantIntegerType(*state.types, ~promotedVal, promotedType);
			else if (opText == "+") operand.signedValue = promotedVal;
			else {
				freeConstantValue(operand);
				return ConstantValue.init;
			}
			return operand;
		}
		if (operand.kind == ConstantKind.floating) {
			if (opText == "-") operand.floatValue = -operand.floatValue;
			else if (opText != "+") {
				freeConstantValue(operand);
				return ConstantValue.init;
			}
			return operand;
		}
		freeConstantValue(operand);
	}
	return ConstantValue.init;
}

// bounded: `creek.emit_state.maxEmitDepth`, compile-time sizeof/alignof folding
private ConstantValue evalConstantSizeof(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, bool isAlignof, size_t depth) @trusted {
	creek.types.TypeId targetType = creek.types.invalidType;
	foreach (child; children) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == state.grammar.rules.typeName) {
			targetType = resolveTypeName(state, child, depth);
			break;
		}
	}
	if (targetType == creek.types.invalidType && children.length > 0) {
		if (isBitfieldExpression(state, children[$ - 1], depth + 1)) {
			cast(void) creek.emit_state.failEmit(state, "cannot apply `sizeof`/`alignof` to a bit-field");
			return ConstantValue.init;
		}
		immutable reflType = creek.emit_reflect.tryResolveReflectionTypeExpr(state, children[$ - 1]);
		targetType = reflType != creek.types.invalidType ? reflType : inferExpressionType(state, children[$ - 1], depth + 1);
	}
	if (targetType == creek.types.invalidType) return ConstantValue.init;
	immutable bytes = isAlignof ? creek.types.typeAlignBytes(*state.types, targetType) : creek.types.typeSizeBytes(*state.types, targetType);
	const targetInfo = creek.types.typeOf(*state.types, targetType);
	immutable isCompleteEmptyRecord = !isAlignof && targetInfo.kind == creek.types.TypeKind.record && targetInfo.recordComplete;
	if (bytes == 0 && !isCompleteEmptyRecord) return ConstantValue.init;
	ConstantValue result;
	result.kind = ConstantKind.integer;
	result.signedValue = cast(long) bytes;
	result.isUnsigned = true;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	return result;
}

private bool isPrattBinaryRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.opMul || rule == rules.opDiv || rule == rules.opRem
		|| rule == rules.opAdd || rule == rules.opSub || rule == rules.opShl
		|| rule == rules.opShr || rule == rules.opSpaceship || rule == rules.opLe || rule == rules.opGe
		|| rule == rules.opLt || rule == rules.opGt || rule == rules.opEq
		|| rule == rules.opNe || rule == rules.opBitAnd || rule == rules.opBitXor
		|| rule == rules.opBitOr || rule == rules.opLogAnd || rule == rules.opLogOr;
}

// bounded: `creek.emit_state.maxEmitDepth`, folding `creek::length(...)` and `constexpr char[]` indexing (`s[i]`)
private ConstantValue evalConstantPostfix(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	ConstantValue result;
	if (children.length < 2) return result;
	const suffixText = cstTrimmedText(state, children[1]);
	if (suffixText.length == 0) return result;
	if (children.length == 2 && suffixText[0] == '.') {
		const baseName = cstTrimmedText(state, children[0]);
		const sym = creek.emit_state.lookupSymbol(state, baseName);
		if (sym !is null && creek.emit_reflect.isReflectionHandle(*sym)) {
			immutable identNode = findMemberIdent(state, children[1]);
			const propName = extractIdentifierText(state, identNode);
			return creek.emit_reflect.evalReflectionPropertyConst(state, *sym, propName);
		}
	}
	if (children.length == 2 && suffixText[0] == '(')
		return evalConstantPostfixCall(state, cstTrimmedText(state, children[0]), children[1], depth + 1);
	if (children.length == 3 && suffixText[0] == '.' && cstTrimmedText(state, children[2]) == "()") {
		const memberText = cstTrimmedText(state, children[1]);
		if (memberText == ".length" || memberText == ".creek::length" || memberText == ".::creek::length")
			return evalConstantLengthTarget(state, children[0], depth + 1);
	}
	if (children.length == 2 && suffixText[0] == '[') {
		auto baseVal = evaluateConstantExpr(state, children[0], depth + 1);
		scope(exit) freeConstantValue(baseVal);
		if (baseVal.kind != ConstantKind.stringBytes) return result;
		immutable idxNode = findDirectChild(state, children[1], state.grammar.rules.expression);
		auto idxVal = evaluateConstantExpr(state, idxNode, depth + 1);
		scope(exit) freeConstantValue(idxVal);
		if (idxVal.kind != ConstantKind.integer) return result;
		const slice = fp.string.slice(baseVal.textValue);
		const baseText = cstTrimmedText(state, children[0]);
		immutable isLiteral = baseText.length > 0 && (baseText[0] == '"' || fp.string.startsWith(baseText, "u8\"") || fp.string.startsWith(baseText, "L\"") || fp.string.startsWith(baseText, "u\"") || fp.string.startsWith(baseText, "U\""));
		immutable size_t limit = isLiteral ? slice.length + 1 : slice.length;
		if (idxVal.signedValue < 0 || cast(size_t) idxVal.signedValue >= limit) {
			cast(void) creek.emit_state.failEmit(state, "compile-time string index out of bounds");
			return result;
		}
		result.kind = ConstantKind.integer;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
		result.signedValue = cast(size_t) idxVal.signedValue == slice.length ? 0 : cast(byte) slice[cast(size_t) idxVal.signedValue];
		return result;
	}
	return result;
}

private ConstantValue evalConstantPostfixCall(ref creek.emit_state.EmitState state, const(char)[] callName, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	const leaf = creek.emit_ns.matchCreekBuiltinLeaf(state, callName);
	if (leaf == "length")
		return evalConstantCreekLen(state, suffixNode, depth);
	if (leaf == "type_name")
		return creek.emit_reflect.evalCreekTypeNameConst(state, suffixNode, depth);
	if (callName == "__builtin_offsetof")
		return evalBuiltinOffsetof(state, suffixNode, depth);
	if (callName == "__builtin_constant_p")
		return evalBuiltinConstantP(state, suffixNode, depth);
	if (callName == "__builtin_types_compatible_p")
		return evalBuiltinTypesCompatibleP(state, suffixNode, depth);
	if (callName == "__builtin_expect" || callName == "__builtin_expect_with_probability")
		return evalBuiltinExpectConst(state, suffixNode, depth);
	if (isGnuFloatConstBuiltin(callName))
		return evalGnuFloatConstBuiltin(state, callName);
	return ConstantValue.init;
}

/// Evaluates `__builtin_constant_p(expr)` to `1` if `expr` folds as a compile-time constant, else `0`.
package ConstantValue evalBuiltinConstantP(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	ConstantValue result;
	result.kind = ConstantKind.integer;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectMoveCallArgs(state, suffixNode, argNodes, 0);
	if (fp.dynarray.size(argNodes) != 1) return result;
	immutable savedFailed = state.failed;
	const savedErr = state.errorMessage;
	state.errorMessage = fp.string.String.init;
	auto probed = evaluateConstantExpr(state, argNodes[0], depth + 1);
	scope(exit) freeConstantValue(probed);
	fp.string.free(state.errorMessage);
	state.errorMessage = cast(fp.string.String) savedErr;
	state.failed = savedFailed;
	result.signedValue = probed.kind != ConstantKind.invalid ? 1 : 0;
	return result;
}

/// Evaluates `__builtin_types_compatible_p(T1, T2)` to `1` if `T1` and `T2` are compatible ignoring top-level qualifiers, else `0`.
package ConstantValue evalBuiltinTypesCompatibleP(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	ConstantValue result;
	result.kind = ConstantKind.integer;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectMoveCallArgs(state, suffixNode, argNodes, 0);
	if (fp.dynarray.size(argNodes) != 2) return result;
	immutable firstType = resolveTypeFromArgNode(state, argNodes[0], depth + 1);
	immutable secondType = resolveTypeFromArgNode(state, argNodes[1], depth + 1);
	if (firstType == creek.types.invalidType || secondType == creek.types.invalidType) return result;
	result.signedValue = firstType == secondType ? 1 : 0;
	return result;
}

private creek.types.TypeId resolveTypeFromArgNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	const typeText = cstTrimmedText(state, argNode);
	immutable savedRoot = state.cstRoot;
	auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, typeText, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
	if (!reparsed.ok) return creek.types.invalidType;
	state.cstRoot = reparsed.root;
	scope(exit) state.cstRoot = savedRoot;
	immutable typeNameNode = findDirectChild(state, reparsed.root, state.grammar.rules.typeName);
	return resolveTypeName(state, typeNameNode, depth + 1);
}

private ConstantValue evalBuiltinExpectConst(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	ConstantValue result;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectMoveCallArgs(state, suffixNode, argNodes, 0);
	if (fp.dynarray.size(argNodes) < 1) return result;
	auto evaluated = evaluateConstantExpr(state, argNodes[0], depth + 1);
	if (evaluated.kind == ConstantKind.integer)
		evaluated.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
	return evaluated;
}

private bool isGnuFloatConstBuiltin(const(char)[] name) @safe {
	return name == "__builtin_huge_val" || name == "__builtin_huge_valf" || name == "__builtin_huge_vall"
		|| name == "__builtin_inf" || name == "__builtin_inff" || name == "__builtin_infl"
		|| name == "__builtin_nan" || name == "__builtin_nanf" || name == "__builtin_nanl";
}

private ConstantValue evalGnuFloatConstBuiltin(ref creek.emit_state.EmitState state, const(char)[] name) {
	ConstantValue result;
	result.kind = ConstantKind.floating;
	immutable isNan = name == "__builtin_nan" || name == "__builtin_nanf" || name == "__builtin_nanl";
	result.floatValue = isNan ? double.nan : double.infinity;
	if (name == "__builtin_huge_valf" || name == "__builtin_inff" || name == "__builtin_nanf")
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.float_);
	else if (name == "__builtin_huge_vall" || name == "__builtin_infl" || name == "__builtin_nanl")
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ldouble);
	else
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.double_);
	return result;
}

/// Evaluates `__builtin_offsetof(Type, member)` into a compile-time `size_t` byte offset.
package ConstantValue evalBuiltinOffsetof(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	ConstantValue result;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectMoveCallArgs(state, suffixNode, argNodes, 0);
	if (fp.dynarray.size(argNodes) != 2) return result;
	immutable recType = creek.emit_comptime.resolveTypeExpression(state, argNodes[0], depth + 1);
	if (recType == creek.types.invalidType || creek.types.typeOf(*state.types, recType).kind != creek.types.TypeKind.record)
		return result;
	const memberText = cstTrimmedText(state, argNodes[1]);
	creek.types.TypeId curRec = recType;
	size_t totalBytes = 0;
	size_t cursor = 0;
	while (cursor < memberText.length) {
		size_t segEnd = cursor;
		while (segEnd < memberText.length && memberText[segEnd] != '.') ++segEnd;
		const seg = memberText[cursor .. segEnd];
		immutable path = creek.types.resolvePromotedField(*state.types, curRec, seg);
		if (path.status != creek.types.FieldLookupStatus.found) return result;
		creek.types.TypeId hopRec = curRec;
		foreach (hopIdx; 0 .. path.stepCount) {
			totalBytes += creek.types.fieldOffsetBytes(*state.types, hopRec, path.steps[hopIdx]);
			hopRec = creek.types.typeOf(*state.types, hopRec).fields[path.steps[hopIdx]].fieldType;
		}
		curRec = creek.types.typeOf(*state.types, path.leafRecordId).fields[path.leafFieldIndex].fieldType;
		cursor = segEnd < memberText.length ? segEnd + 1 : memberText.length;
	}
	result.kind = ConstantKind.integer;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	result.isUnsigned = true;
	result.signedValue = cast(long) totalBytes;
	return result;
}

private ConstantValue evalConstantCreekLen(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	immutable argNode = findFirstCallArgExpr(state, suffixNode, 0);
	if (argNode == ecrs.registry.invalidEntity) return ConstantValue.init;
	return evalConstantLengthTarget(state, argNode, depth + 1);
}

private ConstantValue evalConstantLengthTarget(ref creek.emit_state.EmitState state, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	ConstantValue result;
	if (argNode == ecrs.registry.invalidEntity) return result;
	auto folded = evaluateConstantExpr(state, argNode, depth + 1);
	scope(exit) freeConstantValue(folded);
	if (folded.kind == ConstantKind.stringBytes) {
		result.kind = ConstantKind.integer;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		result.isUnsigned = true;
		result.signedValue = cast(long) fp.string.size(folded.textValue);
		return result;
	}
	immutable inferred = inferExpressionType(state, argNode, depth + 1);
	if (inferred != creek.types.invalidType
		&& (creek.types.typeOf(*state.types, inferred).kind == creek.types.TypeKind.array
			|| creek.types.typeOf(*state.types, inferred).kind == creek.types.TypeKind.vector_)) {
		immutable arrLen = creek.types.typeOf(*state.types, inferred).arraySize;
		if (arrLen > 0) {
			result.kind = ConstantKind.integer;
			result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
			result.isUnsigned = true;
			result.signedValue = cast(long) arrLen;
			return result;
		}
	}
	return result;
}

// bounded: `16`, extracting the first `argument_expression` inside a call `postfix_suffix`
private ecrs.registry.EntityId findFirstCallArgExpr(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.argumentExpression) return child;
		immutable nested = findFirstCallArgExpr(state, child, depth + 1);
		if (nested != ecrs.registry.invalidEntity) return nested;
	}
	return ecrs.registry.invalidEntity;
}

private ConstantValue evalConstantIntBinaryOp(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, creek.types.TypeId resultType, long sLeft, long sRight) {
	const rules = &state.grammar.rules;
	ConstantValue result;
	result.kind = ConstantKind.integer;
	result.typeId = resultType;
	result.isUnsigned = !creek.types.isSignedIntegerType(*state.types, resultType);
	immutable ulong uLeft = cast(ulong) sLeft;
	immutable ulong uRight = cast(ulong) sRight;
	immutable uint widthBits = cast(uint) creek.types.integerTypeBits(*state.types, resultType);
	immutable uint shiftAmt = (widthBits == 32 || widthBits == 64) ? (cast(uint) sRight & (widthBits - 1u)) : (cast(uint) sRight & 63u);

	if (rule == rules.opAdd) result.signedValue = maskConstantIntegerType(*state.types, cast(long) (uLeft + uRight), resultType);
	else if (rule == rules.opSub) result.signedValue = maskConstantIntegerType(*state.types, cast(long) (uLeft - uRight), resultType);
	else if (rule == rules.opMul) result.signedValue = maskConstantIntegerType(*state.types, cast(long) (uLeft * uRight), resultType);
	else if (rule == rules.opBitAnd) result.signedValue = maskConstantIntegerType(*state.types, sLeft & sRight, resultType);
	else if (rule == rules.opBitOr) result.signedValue = maskConstantIntegerType(*state.types, sLeft | sRight, resultType);
	else if (rule == rules.opBitXor) result.signedValue = maskConstantIntegerType(*state.types, sLeft ^ sRight, resultType);
	else if (rule == rules.opShl) result.signedValue = maskConstantIntegerType(*state.types, cast(long) (uLeft << shiftAmt), resultType);
	else if (rule == rules.opShr) result.signedValue = maskConstantIntegerType(*state.types, result.isUnsigned ? cast(long) (uLeft >> shiftAmt) : (sLeft >> shiftAmt), resultType);
	else if (rule == rules.opDiv || rule == rules.opRem) return evalConstantDivRem(state, result, rule == rules.opDiv, widthBits, sLeft, sRight, uLeft, uRight);
	else return evalConstantComparison(state, rule, sLeft, sRight, uLeft, uRight, result.isUnsigned);
	return result;
}

private ConstantValue evalConstantDivRem(ref const creek.emit_state.EmitState state, ConstantValue result, bool isDiv, uint widthBits, long sLeft, long sRight, ulong uLeft, ulong uRight) {
	if (sRight == 0) return ConstantValue.init;
	if (!result.isUnsigned && sRight == -1 && (sLeft == long.min || (widthBits == 32 && sLeft == int.min)))
		return ConstantValue.init;
	immutable long quotientOrRem = isDiv
		? (result.isUnsigned ? cast(long) (uLeft / uRight) : (sLeft / sRight))
		: (result.isUnsigned ? cast(long) (uLeft % uRight) : (sLeft % sRight));
	result.signedValue = maskConstantIntegerType(*state.types, quotientOrRem, result.typeId);
	return result;
}

// bounded: `creek.emit_state.maxEmitDepth`, constant binary folding
private ConstantValue evalConstantBinary(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId leftNode, ecrs.registry.EntityId rightNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	auto left = evaluateConstantExpr(state, leftNode, depth);
	scope(exit) freeConstantValue(left);
	if (left.kind == ConstantKind.integer && (rule == rules.opLogAnd || rule == rules.opLogOr)) {
		if ((rule == rules.opLogAnd && left.signedValue == 0) || (rule == rules.opLogOr && left.signedValue != 0)) {
			ConstantValue shortCircuit;
			shortCircuit.kind = ConstantKind.integer;
			shortCircuit.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
			shortCircuit.signedValue = rule == rules.opLogOr ? 1 : 0;
			return shortCircuit;
		}
	}
	auto right = evaluateConstantExpr(state, rightNode, depth);
	scope(exit) freeConstantValue(right);
	if (left.kind == ConstantKind.stringBytes && right.kind == ConstantKind.stringBytes
		&& (rule == rules.opEq || rule == rules.opNe)) {
		immutable equal = fp.string.slice(left.textValue) == fp.string.slice(right.textValue);
		ConstantValue strCmp;
		strCmp.kind = ConstantKind.integer;
		strCmp.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		strCmp.signedValue = (rule == rules.opEq ? equal : !equal) ? 1 : 0;
		return strCmp;
	}
	if (left.kind != ConstantKind.integer || right.kind != ConstantKind.integer)
		return ConstantValue.init;
	if (creek.types.isWideBitInt(*state.types, left.typeId) || creek.types.isWideBitInt(*state.types, right.typeId))
		return ConstantValue.init;

	immutable isShift = rule == rules.opShl || rule == rules.opShr;
	immutable leftIsBitInt = creek.types.typeOf(*state.types, left.typeId).kind == creek.types.TypeKind.bitInt_;
	immutable resultType = isShift
		? (leftIsBitInt ? left.typeId : creek.types.integerPromote(*state.types, left.typeId))
		: creek.types.usualArithmeticType(*state.types, left.typeId, right.typeId);
	if (creek.types.isWideBitInt(*state.types, resultType)) return ConstantValue.init;
	immutable long sLeft = maskConstantIntegerType(*state.types, left.signedValue, resultType);
	immutable long sRight = isShift ? right.signedValue : maskConstantIntegerType(*state.types, right.signedValue, resultType);
	return evalConstantIntBinaryOp(state, rule, resultType, sLeft, sRight);
}

private ConstantValue evalConstantComparison(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, long sLeft, long sRight, ulong uLeft, ulong uRight, bool cmpUnsigned) {
	const rules = &state.grammar.rules;
	ConstantValue result;
	result.kind = ConstantKind.integer;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (rule == rules.opSpaceship) {
		immutable lt = cmpUnsigned ? (uLeft < uRight) : (sLeft < sRight);
		immutable gt = cmpUnsigned ? (uLeft > uRight) : (sLeft > sRight);
		result.signedValue = lt ? -1 : (gt ? 1 : 0);
		return result;
	}
	bool truth = false;
	if (rule == rules.opEq) truth = uLeft == uRight;
	else if (rule == rules.opNe) truth = uLeft != uRight;
	else if (rule == rules.opLt) truth = cmpUnsigned ? (uLeft < uRight) : (sLeft < sRight);
	else if (rule == rules.opLe) truth = cmpUnsigned ? (uLeft <= uRight) : (sLeft <= sRight);
	else if (rule == rules.opGt) truth = cmpUnsigned ? (uLeft > uRight) : (sLeft > sRight);
	else if (rule == rules.opGe) truth = cmpUnsigned ? (uLeft >= uRight) : (sLeft >= sRight);
	else if (rule == rules.opLogAnd) truth = sLeft != 0 && sRight != 0;
	else if (rule == rules.opLogOr) truth = sLeft != 0 || sRight != 0;
	else return ConstantValue.init;
	result.signedValue = truth ? 1 : 0;
	return result;
}

private bool hasAnyScalarSpec(ref const ScalarSpecAccumulator accum) @safe {
	return accum.hasVoid || accum.hasBool || accum.hasChar || accum.hasShort || accum.hasInt
		|| accum.hasSigned || accum.hasUnsigned || accum.hasFloat16 || accum.hasFloat || accum.hasDouble
		|| accum.hasComplex || accum.hasVaList || accum.hasInt128 || accum.hasBitInt || accum.hasTypeKeyword || accum.longCount > 0;
}

private bool resolveBitIntSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref ScalarSpecAccumulator accum, size_t depth) @trusted {
	immutable exprNode = findDirectChild(state, node, state.grammar.rules.constantExpression);
	if (exprNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "`_BitInt` requires a constant integer width expression");
	auto widthVal = evaluateConstantExpr(state, exprNode, depth);
	scope(exit) freeConstantValue(widthVal);
	if (widthVal.kind != ConstantKind.integer || widthVal.signedValue <= 0 || widthVal.signedValue > 4096)
		return creek.emit_state.failEmit(state, "`_BitInt` width must be an integer constant in 1..4096");
	accum.hasBitInt = true;
	accum.bitIntWidth = cast(uint) widthVal.signedValue;
	return true;
}

private uint computeBitIntLiteralWidth(const(char)[] rawDigits, uint radix, ulong lowValue, bool overflowed64, bool hasUnsigned) @safe {
	if (!overflowed64) {
		if (lowValue == 0) return hasUnsigned ? 1u : 2u;
		uint bitCount = 0;
		ulong remaining = lowValue;
		while (remaining != 0) {
			++bitCount;
			remaining >>= 1;
		}
		return hasUnsigned ? bitCount : bitCount + 1u;
	}
	ulong[64] limbs = 0;
	if (!parseWideIntDigits(rawDigits, radix, limbs[])) return 0;
	uint highestBit = 0;
	foreach_reverse (limbIndex; 0 .. limbs.length) {
		if (limbs[limbIndex] == 0) continue;
		uint topInLimb = 0;
		ulong word = limbs[limbIndex];
		while (word != 0) {
			++topInLimb;
			word >>= 1;
		}
		highestBit = cast(uint) (limbIndex * 64 + topInLimb);
		break;
	}
	if (highestBit == 0) return hasUnsigned ? 1u : 2u;
	return hasUnsigned ? highestBit : highestBit + 1u;
}

/// Parses an arbitrary-precision integer digit string (`radix` 2, 8, 10, or 16, ignoring `'`) into little-endian 64-bit `limbs`.
package bool parseWideIntDigits(const(char)[] rawDigits, uint radix, ulong[] limbs) @safe {
	foreach (ref limb; limbs) limb = 0;
	foreach (byteChar; rawDigits) {
		if (byteChar == '\'') continue;
		uint digit = 255;
		if (byteChar >= '0' && byteChar <= '9') digit = cast(uint) (byteChar - '0');
		else if (byteChar >= 'a' && byteChar <= 'f') digit = cast(uint) (10 + byteChar - 'a');
		else if (byteChar >= 'A' && byteChar <= 'F') digit = cast(uint) (10 + byteChar - 'A');
		if (digit >= radix) return false;
		ulong carry = digit;
		foreach (index; 0 .. limbs.length) {
			immutable lowHalf = (limbs[index] & 0xFFFF_FFFFUL) * radix + carry;
			immutable highHalf = (limbs[index] >> 32) * radix + (lowHalf >> 32);
			limbs[index] = (highHalf << 32) | (lowHalf & 0xFFFF_FFFFUL);
			carry = highHalf >> 32;
		}
		if (carry != 0) return false;
	}
	return true;
}

private bool canRunDoirComptimeFallback(ref const creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node) @trusted {
	if (state.mode == creek.emit_state.EmitMode.headerModule || state.inParameterizedFn || state.inComptimeExpr)
		return false;
	const rules = &state.grammar.rules;
	if (rule == rules.postfixExpression || rule == rules.blockExpression)
		return true;
	const raw = cstTrimmedText(state, node);
	return fp.string.contains(raw, "(") || fp.string.contains(raw, "{") || fp.string.startsWith(raw, "constexpr");
}

private bool symbolTopConst(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym) {
	if (sym.isVla) {
		const ptrInfo = creek.types.typeOf(*state.types, sym.typeId);
		return ptrInfo.kind == creek.types.TypeKind.pointer
			&& (cast(ubyte) ptrInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	}
	return sym.isConst;
}

private void copySymbolTypeofVla(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym, ref DeclSpecResult result, ref bool fromConst, ref bool fromVolatile, ref bool fromAtomic) {
	fromConst = symbolTopConst(state, sym);
	fromVolatile = sym.isVolatile;
	fromAtomic = sym.isAtomic;
	if (sym.isVla && sym.vlaDimCount > 0) {
		result.typeofVlaDims = sym.vlaDimCounts;
		result.typeofVlaDimCount = sym.vlaDimCount;
		result.typeofVlaElemType = sym.vlaElemType;
		result.typeofVlaSizeName = sym.vlaSizeName;
	}
}

private bool inferTypeNameTopConst(ref creek.emit_state.EmitState state, ecrs.registry.EntityId typeNode, ref const DeclSpecResult innerSpec, creek.types.TypeId inferred, size_t depth) @trusted {
	const info = creek.types.typeOf(*state.types, inferred);
	if (info.kind != creek.types.TypeKind.pointer)
		return innerSpec.isConst;
	immutable absDecl = findDirectChild(state, typeNode, state.grammar.rules.abstractDeclarator);
	if (absDecl == ecrs.registry.invalidEntity) return false;
	auto resolved = resolveDeclarator(state, absDecl, innerSpec.baseType, depth + 1);
	scope(exit) freeDeclarator(resolved);
	return (cast(ubyte) resolved.topQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
}

// bounded: `creek.emit_state.maxEmitDepth`, walking expression wrappers for `typeof` top-level `const`
private bool inferExprTopConst(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, size_t depth) @trusted {
	if (exprNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const raw = cstTrimmedText(state, exprNode);
	if (const sym = creek.emit_state.lookupSymbol(state, raw))
		return symbolTopConst(state, *sym);
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, exprNode).ruleId;
	const children = parse.cst.childrenOf(*state.store, exprNode);
	if (rule == rules.unaryExpression && children.length == 2 && cstTrimmedText(state, children[0]) == "*") {
		immutable ptrType = decayType(*state.types, inferExpressionType(state, children[1], depth + 1));
		if (ptrType != creek.types.invalidType) {
			const ptrInfo = creek.types.typeOf(*state.types, ptrType);
			return ptrInfo.kind == creek.types.TypeKind.pointer
				&& (cast(ubyte) ptrInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		}
	}
	if (children.length == 1) return inferExprTopConst(state, children[0], depth + 1);
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving `typeof(...)` and `typeof_unqual(...)`
private bool resolveTypeofSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref DeclSpecResult result, ref ScalarSpecAccumulator accum, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable isUnqual = fp.string.startsWith(cstTrimmedText(state, node), "typeof_unqual");
	creek.types.TypeId inferred = creek.types.invalidType;
	bool fromConst = false;
	bool fromVolatile = false;
	bool fromAtomic = false;

	immutable typeNode = findDirectChild(state, node, rules.typeName);
	if (typeNode != ecrs.registry.invalidEntity) {
		const rawInner = cstTrimmedText(state, typeNode);
		const sym = creek.emit_state.lookupSymbol(state, rawInner);
		if (creek.emit_state.lookupTypedef(state, rawInner) == creek.types.invalidType && sym !is null) {
			inferred = sym.typeId;
			copySymbolTypeofVla(state, *sym, result, fromConst, fromVolatile, fromAtomic);
		} else {
			immutable savedUnresolved = state.unresolvedType;
			immutable savedFailed = state.failed;
			immutable specNode = findDirectChild(state, typeNode, rules.specifierQualifierList);
			immutable innerSpec = specNode != ecrs.registry.invalidEntity ? resolveDeclSpecifiers(state, specNode, depth + 1) : DeclSpecResult.init;
			inferred = resolveTypeName(state, typeNode, depth + 1);
			state.unresolvedType = savedUnresolved;
			if (inferred == creek.types.invalidType && !savedFailed) {
				fp.string.free(state.errorMessage);
				state.failed = false;
			}
			if (inferred != creek.types.invalidType) {
				fromConst = inferTypeNameTopConst(state, typeNode, innerSpec, inferred, depth);
				fromVolatile = innerSpec.isVolatile;
				fromAtomic = innerSpec.isAtomic;
			} else {
				immutable savedRoot = state.cstRoot;
				auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, rawInner, creek.syntax.grammar.GrammarEntry.standaloneExpression);
				if (reparsed.ok) {
					state.cstRoot = reparsed.root;
					inferred = inferExpressionType(state, reparsed.root, depth + 1);
					fromConst = inferExprTopConst(state, reparsed.root, depth + 1);
					state.cstRoot = savedRoot;
				}
			}
		}
	} else {
		immutable exprNode = findDirectChild(state, node, rules.expression);
		inferred = inferExpressionType(state, exprNode, depth + 1);
		const rawExpr = cstTrimmedText(state, exprNode);
		const sym = creek.emit_state.lookupSymbol(state, rawExpr);
		if (sym !is null) copySymbolTypeofVla(state, *sym, result, fromConst, fromVolatile, fromAtomic);
		else fromConst = inferExprTopConst(state, exprNode, depth + 1);
	}
	if (inferred == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "cannot resolve operand of `typeof`");
	if (isUnqual) {
		const infInfo = creek.types.typeOf(*state.types, inferred);
		if (infInfo.kind == creek.types.TypeKind.array && infInfo.arrayConstElements)
			inferred = creek.types.makeArray(*state.types, infInfo.inner, infInfo.arraySize, creek.types.ArrayElementMutability.mutable_);
		result.isConst = false;
		result.isVolatile = false;
		result.isAtomic = false;
	} else {
		if (fromConst) result.isConst = true;
		if (fromVolatile) result.isVolatile = true;
		if (fromAtomic) result.isAtomic = true;
	}
	accum.explicitType = inferred;
	return true;
}

private creek.types.TypeId inferFloatLiteralType(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	const lit = parseFloatLiteral(state, cstTrimmedText(state, node));
	if (lit.kind != ConstantKind.floating) return creek.types.invalidType;
	if (!lit.isImaginary) return lit.typeId;
	immutable elemKind = creek.types.typeOf(*state.types, lit.typeId).kind;
	if (elemKind == creek.types.TypeKind.float_) return creek.types.builtinType(*state.types, creek.types.TypeKind.complexFloat);
	if (elemKind == creek.types.TypeKind.ldouble) return creek.types.builtinType(*state.types, creek.types.TypeKind.complexLdouble);
	return creek.types.builtinType(*state.types, creek.types.TypeKind.complexDouble);
}

private creek.types.TypeId inferStringLiteralType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) {
	fp.string.String decoded;
	scope(exit) fp.string.free(decoded);
	if (!decodeAdjacentStrings(state, node, decoded)) return creek.types.invalidType;
	return creek.types.makeArray(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), fp.string.size(decoded) + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether an expression designates a struct/union bit-field
/// Returns true if `node` designates a bit-field member (so `sizeof`/`alignof` can reject it per C23 §6.5.3.4).
package bool isBitfieldExpression(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const children = parse.cst.childrenOf(*state.store, node);
	if (rule == rules.postfixExpression && children.length >= 2) {
		const lastText = cstTrimmedText(state, children[$ - 1]);
		if (lastText.length == 0 || (lastText[0] != '.' && !fp.string.startsWith(lastText, "->"))) return false;
		auto baseType = inferPostfixType(state, children[0 .. $ - 1], depth + 1);
		if (baseType == creek.types.invalidType) return false;
		if (lastText[0] == '-') {
			baseType = decayType(*state.types, baseType);
			if (creek.types.typeOf(*state.types, baseType).kind != creek.types.TypeKind.pointer) return false;
			baseType = creek.types.typeOf(*state.types, baseType).inner;
		}
		if (creek.types.typeOf(*state.types, baseType).kind != creek.types.TypeKind.record) return false;
		const fieldName = extractIdentifierText(state, findMemberIdent(state, children[$ - 1]));
		immutable path = creek.types.resolvePromotedField(*state.types, baseType, fieldName);
		return path.status == creek.types.FieldLookupStatus.found
			&& creek.types.typeOf(*state.types, path.leafRecordId).fields[path.leafFieldIndex].bitWidth > 0;
	}
	if (children.length == 1) return isBitfieldExpression(state, children[0], depth + 1);
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, ternary expression type inference
/// Infers the common decayed type of a conditional `cond ? thenNode : elseNode` expression.
package creek.types.TypeId inferTernaryType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, size_t depth) {
	immutable thenType = decayType(*state.types, inferExpressionType(state, thenNode, depth));
	immutable elseType = decayType(*state.types, inferExpressionType(state, elseNode, depth));
	if (thenType == creek.types.invalidType) return elseType;
	if (elseType == creek.types.invalidType) return thenType;
	if (thenType == elseType) return thenType;
	const thenInfo = creek.types.typeOf(*state.types, thenType);
	const elseInfo = creek.types.typeOf(*state.types, elseType);
	if (thenInfo.kind == creek.types.TypeKind.void_ || elseInfo.kind == creek.types.TypeKind.void_)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable thenPtr = thenInfo.kind == creek.types.TypeKind.pointer;
	immutable elsePtr = elseInfo.kind == creek.types.TypeKind.pointer;
	if (thenInfo.kind == creek.types.TypeKind.nullptrT && elsePtr) return elseType;
	if (elseInfo.kind == creek.types.TypeKind.nullptrT && thenPtr) return thenType;
	if (thenInfo.kind == creek.types.TypeKind.nullptrT && elseInfo.kind == creek.types.TypeKind.nullptrT) return thenType;
	if (thenPtr && elsePtr) {
		if (cstTrimmedText(state, thenNode) == "nullptr") return elseType;
		if (cstTrimmedText(state, elseNode) == "nullptr") return thenType;
		immutable mergedQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) thenInfo.pointerQuals | cast(ubyte) elseInfo.pointerQuals);
		if (creek.types.typeOf(*state.types, thenInfo.inner).kind == creek.types.TypeKind.void_)
			return creek.types.makePointer(*state.types, thenInfo.inner, mergedQuals);
		if (creek.types.typeOf(*state.types, elseInfo.inner).kind == creek.types.TypeKind.void_)
			return creek.types.makePointer(*state.types, elseInfo.inner, mergedQuals);
		return creek.types.makePointer(*state.types, thenInfo.inner, mergedQuals);
	}
	if (thenPtr) return thenType;
	if (elsePtr) return elseType;
	return creek.types.usualArithmeticType(*state.types, thenType, elseType);
}

private const(char)[] binaryRuleOpSymbol(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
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
	if (rule == rules.opLogOr) return "||";
	return "";
}

// bounded: `creek.emit_state.maxEmitDepth`, binary expression type inference
private creek.types.TypeId inferBinaryType(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId leftNode, ecrs.registry.EntityId rightNode, size_t depth) {
	const rules = &state.grammar.rules;
	if (rule == rules.opLogAnd || rule == rules.opLogOr)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable leftType = decayType(*state.types, inferExpressionType(state, leftNode, depth));
	immutable rightType = decayType(*state.types, inferExpressionType(state, rightNode, depth));
	if (leftType != creek.types.invalidType && rightType != creek.types.invalidType) {
		immutable opType = creek.emit_operator.inferBinaryOperatorType(state, binaryRuleOpSymbol(*rules, rule), leftType, rightType, depth + 1);
		if (opType != creek.types.invalidType) return opType;
	}
	if (rule == rules.opSpaceship || rule == rules.opEq || rule == rules.opNe || rule == rules.opLt || rule == rules.opLe || rule == rules.opGt || rule == rules.opGe)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (leftType == creek.types.invalidType || rightType == creek.types.invalidType) return creek.types.invalidType;
	if (creek.types.typeOf(*state.types, leftType).kind == creek.types.TypeKind.typeParam) return leftType;
	if (creek.types.typeOf(*state.types, rightType).kind == creek.types.TypeKind.typeParam) return rightType;
	if (leftType == rightType && (creek.types.typeOf(*state.types, leftType).kind == creek.types.TypeKind.vector_ || creek.types.typeOf(*state.types, leftType).isNominalDistinct))
		return leftType;
	immutable leftIsPtr = creek.types.typeOf(*state.types, leftType).kind == creek.types.TypeKind.pointer;
	immutable rightIsPtr = creek.types.typeOf(*state.types, rightType).kind == creek.types.TypeKind.pointer;
	if (leftIsPtr && rightIsPtr && rule == rules.opSub)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
	if (leftIsPtr) return leftType;
	if (rightIsPtr) return rightType;
	if (rule == rules.opShl || rule == rules.opShr)
		return creek.types.integerPromote(*state.types, leftType);
	return creek.types.usualArithmeticType(*state.types, leftType, rightType);
}

// bounded: `creek.emit_state.maxEmitDepth`, cast vs SYN-Typedef binary type inference
private creek.types.TypeId inferCastType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId typeNode, ecrs.registry.EntityId operandNode, size_t depth) @trusted {
	const typeText = cstTrimmedText(state, typeNode);
	if (creek.emit_state.lookupTypedef(state, typeText) == creek.types.invalidType) {
		const sym = creek.emit_state.lookupSymbol(state, typeText);
		if (sym !is null) {
			const opChildren = parse.cst.childrenOf(*state.store, operandNode);
			if (opChildren.length == 1 && parse.cst.syntaxNodeOf(*state.store, opChildren[0]).ruleId == state.grammar.rules.unaryExpression) {
				const inner = parse.cst.childrenOf(*state.store, opChildren[0]);
				if (inner.length == 2 && parse.cst.syntaxNodeOf(*state.store, inner[0]).ruleId == state.grammar.rules.unaryOperator) {
					immutable rightType = decayType(*state.types, inferExpressionType(state, inner[1], depth));
					return creek.types.usualArithmeticType(*state.types, decayType(*state.types, sym.typeId), rightType);
				}
			}
		}
	}
	return resolveTypeName(state, typeNode, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, infers pointee const/volatile qualifiers for `&expr` type inference
private creek.types.PointerQualifiers inferAddressOfQuals(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.PointerQualifiers.none;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	const children = parse.cst.childrenOf(*state.store, node);
	if (rule == rules.identifier || rule == rules.qualifiedIdentifier) {
		const sym = creek.emit_state.lookupSymbol(state, cstTrimmedText(state, node));
		if (sym is null) return creek.types.PointerQualifiers.none;
		ubyte bits = 0;
		if (sym.isConst) bits |= cast(ubyte) creek.types.PointerQualifiers.const_;
		if (sym.isVolatile) bits |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
		return cast(creek.types.PointerQualifiers) bits;
	}
	if (rule == rules.stringLiteral || rule == rules.stringLiterals) return creek.types.PointerQualifiers.const_;
	if (rule == rules.unaryExpression && children.length == 2
		&& parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == rules.unaryOperator
		&& cstTrimmedText(state, children[0]) == "*") {
		immutable ptrType = decayType(*state.types, inferExpressionType(state, children[1], depth + 1));
		if (ptrType != creek.types.invalidType && creek.types.typeOf(*state.types, ptrType).kind == creek.types.TypeKind.pointer)
			return creek.types.typeOf(*state.types, ptrType).pointerQuals;
		return creek.types.PointerQualifiers.none;
	}
	if (rule == rules.postfixExpression && children.length >= 2)
		return inferPostfixAddressQuals(state, children, depth + 1);
	if (children.length == 1)
		return inferAddressOfQuals(state, children[0], depth + 1);
	return creek.types.PointerQualifiers.none;
}

private creek.types.PointerQualifiers inferPostfixAddressQuals(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	auto quals = inferAddressOfQuals(state, children[0], depth);
	auto curType = inferExpressionType(state, children[0], depth);
	foreach (suffix; children[1 .. $]) {
		const text = cstTrimmedText(state, suffix);
		if (text.length == 0) continue;
		if (text[0] == '[') {
			if (curType != creek.types.invalidType && creek.types.typeOf(*state.types, curType).kind == creek.types.TypeKind.array) {
				if (creek.types.typeOf(*state.types, curType).arrayConstElements)
					quals = cast(creek.types.PointerQualifiers)(cast(ubyte) quals | cast(ubyte) creek.types.PointerQualifiers.const_);
				curType = creek.types.typeOf(*state.types, curType).inner;
			} else {
				immutable decayed = decayType(*state.types, curType);
				if (decayed != creek.types.invalidType && creek.types.typeOf(*state.types, decayed).kind == creek.types.TypeKind.pointer) {
					quals = creek.types.typeOf(*state.types, decayed).pointerQuals;
					curType = creek.types.typeOf(*state.types, decayed).inner;
				}
			}
		} else if (text[0] == '.' || fp.string.startsWith(text, "->")) {
			creek.types.TypeId recId = curType;
			if (text[0] == '-') {
				immutable decayed = decayType(*state.types, recId);
				if (decayed == creek.types.invalidType || creek.types.typeOf(*state.types, decayed).kind != creek.types.TypeKind.pointer)
					return creek.types.PointerQualifiers.none;
				quals = creek.types.typeOf(*state.types, decayed).pointerQuals;
				recId = creek.types.typeOf(*state.types, decayed).inner;
			}
			immutable identNode = findMemberIdent(state, suffix);
			immutable path = creek.types.resolvePromotedField(*state.types, recId, extractIdentifierText(state, identNode));
			if (path.status != creek.types.FieldLookupStatus.found) return creek.types.PointerQualifiers.none;
			creek.types.TypeId walkRec = recId;
			foreach (stepIdx; 0 .. path.stepCount) {
				const stepField = &creek.types.typeOf(*state.types, walkRec).fields[path.steps[stepIdx]];
				ubyte bits = cast(ubyte) quals;
				if (stepField.mutability == creek.types.FieldMutability.constant_)
					bits |= cast(ubyte) creek.types.PointerQualifiers.const_;
				quals = cast(creek.types.PointerQualifiers) bits;
				curType = stepField.fieldType;
				if (stepIdx + 1 < path.stepCount) {
					const stepTypeInfo = &creek.types.typeOf(*state.types, stepField.fieldType);
					if (stepTypeInfo.kind == creek.types.TypeKind.pointer) {
						quals = stepTypeInfo.pointerQuals;
						walkRec = stepTypeInfo.inner;
					} else {
						walkRec = stepField.fieldType;
					}
				}
			}
		}
	}
	return quals;
}

// bounded: `creek.emit_state.maxEmitDepth`, unary expression type inference
private creek.types.TypeId inferUnaryType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	const rawText = cstTrimmedText(state, node);
	if (fp.string.startsWith(rawText, "__extension__") && children.length > 0)
		return inferExpressionType(state, children[$ - 1], depth);
	if (fp.string.startsWith(rawText, "constexpr") && children.length > 0) {
		immutable inner = children[$ - 1];
		if (parse.cst.syntaxNodeOf(*state.store, inner).ruleId == state.grammar.rules.blockExpression)
			return inferConstexprBlockReturnType(state, inner, depth + 1);
		return inferExpressionType(state, inner, depth);
	}
	if (fp.string.startsWith(rawText, "sizeof") || fp.string.startsWith(rawText, "alignof") || fp.string.startsWith(rawText, "_Alignof") || fp.string.startsWith(rawText, "__alignof"))
		return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	if ((fp.string.startsWith(rawText, "++") || fp.string.startsWith(rawText, "--")) && children.length > 0) {
		immutable innerType = inferExpressionType(state, children[$ - 1], depth);
		immutable opRet = creek.emit_operator.inferUnaryOperatorType(state, fp.string.startsWith(rawText, "++") ? "++" : "--", innerType, creek.emit_operator.IncDecPosition.prefix, depth + 1);
		return opRet != creek.types.invalidType ? opRet : innerType;
	}
	if (children.length == 2 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == state.grammar.rules.unaryOperator) {
		const opText = normalizeOperatorToken(cstTrimmedText(state, children[0]));
		immutable innerType = inferExpressionType(state, children[1], depth);
		if (innerType == creek.types.invalidType) return creek.types.invalidType;
		if (opText != "&") {
			immutable opRet = creek.emit_operator.inferUnaryOperatorType(state, opText, innerType, creek.emit_operator.IncDecPosition.prefix, depth + 1);
			if (opRet != creek.types.invalidType) return opRet;
		}
		if (opText == "&") {
			immutable ptrQuals = inferAddressOfQuals(state, children[1], depth + 1);
			return creek.types.makePointer(*state.types, innerType, ptrQuals);
		}
		if (opText == "*") {
			immutable decayed = decayType(*state.types, innerType);
			return creek.types.typeOf(*state.types, decayed).kind == creek.types.TypeKind.pointer
				? creek.types.typeOf(*state.types, decayed).inner
				: creek.types.invalidType;
		}
		if (opText == "!") return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		return creek.types.isIntegerKind(creek.types.typeOf(*state.types, innerType).kind)
			? creek.types.integerPromote(*state.types, innerType)
			: innerType;
	}
	return children.length == 1 ? inferExpressionType(state, children[0], depth) : creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting call arguments for `creek::move(...)` inference
private void collectMoveCallArgs(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == state.grammar.rules.argumentExpression)
			cast(void) fp.dynarray.pushBack(output, child);
		else
			collectMoveCallArgs(state, child, output, depth + 1);
	}
}

private creek.types.TypeId inferC23BuiltinCallType(ref creek.emit_state.EmitState state, const(char)[] callName, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	if (callName == "__builtin_alloca")
		return creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	if (callName == "va_arg" || callName == "__builtin_va_arg") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) vaArgs;
		scope(exit) fp.dynarray.free(vaArgs);
		collectMoveCallArgs(state, suffixNode, vaArgs, 0);
		if (fp.dynarray.size(vaArgs) < 2) return creek.types.invalidType;
		const typeText = cstTrimmedText(state, vaArgs[1]);
		immutable savedRoot = state.cstRoot;
		auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, typeText, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
		if (!reparsed.ok) return creek.types.invalidType;
		state.cstRoot = reparsed.root;
		scope(exit) state.cstRoot = savedRoot;
		immutable typeNameNode = findDirectChild(state, reparsed.root, state.grammar.rules.typeName);
		return resolveTypeName(state, typeNameNode, depth + 1);
	}
	if (callName == "__builtin_complex") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) cmplxArgs;
		scope(exit) fp.dynarray.free(cmplxArgs);
		collectMoveCallArgs(state, suffixNode, cmplxArgs, 0);
		if (fp.dynarray.size(cmplxArgs) < 2) return creek.types.invalidType;
		immutable reType = inferExpressionType(state, cmplxArgs[0], depth + 1);
		immutable reKind = reType != creek.types.invalidType ? creek.types.typeOf(*state.types, reType).kind : creek.types.TypeKind.double_;
		immutable cmplxKind = reKind == creek.types.TypeKind.float_
			? creek.types.TypeKind.complexFloat
			: (reKind == creek.types.TypeKind.ldouble ? creek.types.TypeKind.complexLdouble : creek.types.TypeKind.complexDouble);
		return creek.types.builtinType(*state.types, cmplxKind);
	}
	if (callName == "CMPLX") return creek.types.builtinType(*state.types, creek.types.TypeKind.complexDouble);
	if (callName == "CMPLXF") return creek.types.builtinType(*state.types, creek.types.TypeKind.complexFloat);
	if (callName == "CMPLXL") return creek.types.builtinType(*state.types, creek.types.TypeKind.complexLdouble);
	if (callName == "creal" || callName == "cimag") return creek.types.builtinType(*state.types, creek.types.TypeKind.double_);
	if (callName == "crealf" || callName == "cimagf") return creek.types.builtinType(*state.types, creek.types.TypeKind.float_);
	if (callName == "creall" || callName == "cimagl") return creek.types.builtinType(*state.types, creek.types.TypeKind.ldouble);
	return inferGnuCompatBuiltinCallType(state, callName);
}

private creek.types.TypeId inferGnuCompatBuiltinCallType(ref creek.emit_state.EmitState state, const(char)[] callName) {
	if (callName == "__builtin_expect" || callName == "__builtin_expect_with_probability")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
	if (callName == "__builtin_constant_p" || callName == "__builtin_types_compatible_p"
		|| callName == "__builtin_clz" || callName == "__builtin_clzl" || callName == "__builtin_clzll"
		|| callName == "__builtin_ctz" || callName == "__builtin_ctzl" || callName == "__builtin_ctzll"
		|| callName == "__builtin_popcount" || callName == "__builtin_popcountl" || callName == "__builtin_popcountll")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (callName == "__builtin_bswap16") return creek.types.builtinType(*state.types, creek.types.TypeKind.ushort_);
	if (callName == "__builtin_bswap32") return creek.types.builtinType(*state.types, creek.types.TypeKind.uint_);
	if (callName == "__builtin_bswap64") return creek.types.builtinType(*state.types, creek.types.TypeKind.ullong);
	if (callName == "__builtin_memcpy" || callName == "__builtin_memmove" || callName == "__builtin_memset")
		return creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	if (callName == "__builtin_huge_val" || callName == "__builtin_inf" || callName == "__builtin_nan")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.double_);
	if (callName == "__builtin_huge_valf" || callName == "__builtin_inff" || callName == "__builtin_nanf")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.float_);
	if (callName == "__builtin_huge_vall" || callName == "__builtin_infl" || callName == "__builtin_nanl")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.ldouble);
	if (callName == "__builtin_add_overflow" || callName == "__builtin_sub_overflow" || callName == "__builtin_mul_overflow")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	return creek.types.invalidType;
}

private creek.types.TypeId inferCreekBuiltinCallType(ref creek.emit_state.EmitState state, const(char)[] callName, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	const leaf = creek.emit_ns.matchCreekBuiltinLeaf(state, callName);
	if (leaf == "has_attribute")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	if (leaf == "get_attribute") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) attrArgs;
		scope(exit) fp.dynarray.free(attrArgs);
		collectMoveCallArgs(state, suffixNode, attrArgs, 0);
		return fp.dynarray.size(attrArgs) == 2 ? creek.emit_interop.inferCreekGetAttributeType(state, attrArgs[1], depth + 1) : creek.types.invalidType;
	}
	if (leaf == "move") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) moveArgs;
		scope(exit) fp.dynarray.free(moveArgs);
		collectMoveCallArgs(state, suffixNode, moveArgs, 0);
		return creek.emit_cxx.inferCreekMoveType(state, fp.dynarray.slice(moveArgs), depth + 1);
	}
	if (leaf == "cxx::vtable_pointer") {
		immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), creek.types.PointerQualifiers.const_);
		return creek.types.makePointer(*state.types, voidPtr, creek.types.PointerQualifiers.const_);
	}
	if (leaf == "length" || callName == "__builtin_offsetof")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	if (leaf == "pointer") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) ptrArgs;
		scope(exit) fp.dynarray.free(ptrArgs);
		collectMoveCallArgs(state, suffixNode, ptrArgs, 0);
		if (fp.dynarray.size(ptrArgs) != 1) return creek.types.invalidType;
		immutable argType = inferExpressionType(state, ptrArgs[0], depth + 1);
		immutable isStrArg = cstTrimmedText(state, ptrArgs[0]).length > 0 && cstTrimmedText(state, ptrArgs[0])[0] == '"';
		immutable origin = isVlaIdentNode(state, ptrArgs[0])
			? creek.emit_slice.SequenceOrigin.vla
			: (isStrArg ? creek.emit_slice.SequenceOrigin.stringLiteral : creek.emit_slice.SequenceOrigin.plain);
		return creek.emit_slice.inferPointerOfType(state, argType, origin);
	}
	if (leaf == "field") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fieldArgs;
		scope(exit) fp.dynarray.free(fieldArgs);
		collectMoveCallArgs(state, suffixNode, fieldArgs, 0);
		return fp.dynarray.size(fieldArgs) == 2 ? creek.emit_reflect.inferCreekFieldType(state, fieldArgs[1]) : creek.types.invalidType;
	}
	if (leaf == "type_name")
		return creek.types.makeComptimeString(*state.types);
	return inferC23BuiltinCallType(state, callName, suffixNode, depth);
}

private creek.types.TypeId inferPostfixCallHead(ref creek.emit_state.EmitState state, ecrs.registry.EntityId headNode, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	const callName = cstTrimmedText(state, headNode);
	immutable creekBuiltinType = inferCreekBuiltinCallType(state, callName, suffixNode, depth);
	if (creekBuiltinType != creek.types.invalidType) return creekBuiltinType;
	const leaf = creek.emit_ns.matchCreekBuiltinLeaf(state, callName);
	if (leaf == "expect" || leaf == "panic" || leaf == "assert" || leaf == "debug_assert" || leaf == "unreachable"
		|| callName == "__builtin_trap" || callName == "__builtin_unreachable")
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	if (const tmplSym = creek.emit_state.lookupSymbol(state, callName)) {
		if (tmplSym.kind == creek.emit_state.SymbolKind.taggedVariantCtor)
			return tmplSym.typeId;
		if (tmplSym.kind == creek.emit_state.SymbolKind.overloadSet)
			return creek.emit_overload.inferOverloadSetCallType(state, tmplSym.overloadSetIndex, null, creek.emit_ns.MemberAccessKind.dot, suffixNode, depth + 1);
		if (tmplSym.kind == creek.emit_state.SymbolKind.templateFunction)
			return creek.emit_comptime.inferTemplateFunctionCallType(state, *tmplSym, null, suffixNode, depth + 1);
	}
	return creek.emit_interop.tryInferDoirPassthroughCallType(state, headNode, suffixNode, depth + 1);
}

private creek.types.TypeId inferPostfixHeadType(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth, ref size_t indexOut) @trusted {
	indexOut = 1;
	if (children.length >= 2 && cstTrimmedText(state, children[1]).length > 0 && cstTrimmedText(state, children[1])[0] == '(') {
		const headText = cstTrimmedText(state, children[0]);
		if (creek.emit_ns.isCreekBuiltinName(state, headText, "overload_set")
			&& children.length >= 3 && cstTrimmedText(state, children[2]).length > 0 && cstTrimmedText(state, children[2])[0] == '(') {
			immutable ovType = creek.emit_overload.inferInlineOverloadSetCallType(state, children[1], children[2], depth);
			if (ovType != creek.types.invalidType) { indexOut = 3; return ovType; }
		} else {
			immutable callHead = inferPostfixCallHead(state, children[0], children[1], depth);
			if (callHead != creek.types.invalidType) { indexOut = 2; return callHead; }
		}
	}
	if (children.length >= 2) {
		const firstSuffixText = cstTrimmedText(state, children[1]);
		if (firstSuffixText.length > 0 && firstSuffixText[0] == '.') {
			if (const reflSym = creek.emit_state.lookupSymbol(state, cstTrimmedText(state, children[0]))) {
				if (creek.emit_reflect.isReflectionHandle(*reflSym)) {
					indexOut = 2;
					return creek.emit_reflect.inferReflectionPropertyType(state, *reflSym, extractIdentifierText(state, findMemberIdent(state, children[1])));
				}
			}
		}
	}
	return inferExpressionType(state, children[0], depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, postfix chain type inference
/// Infers the canonical `TypeId` of a slice of `postfix_expression` CST children.
///
/// Params:
///   state = Emitter state.
///   children = Leading primary and postfix-suffix CST entities.
///   depth = Recursion depth counter.
///
/// Returns: Inferred `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(inferPostfixType(state, null, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferPostfixType(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	if (children.length == 0) return creek.types.invalidType;
	size_t index = 1;
	creek.types.TypeId current = inferPostfixHeadType(state, children, depth, index);
	if (current == creek.types.invalidType) return creek.types.invalidType;
	while (index < children.length) {
		immutable suffix = children[index];
		const text = cstTrimmedText(state, suffix);
		if (text.length == 0) { ++index; continue; }
		if (text[0] == '(') {
			current = inferPostfixCallStep(state, current, suffix, depth);
			if (current == creek.types.invalidType) return creek.types.invalidType;
			++index;
		} else if (text[0] == '[') {
			if (findDirectChild(state, suffix, state.grammar.rules.sliceSuffix) != ecrs.registry.invalidEntity
				|| parse.cst.syntaxNodeOf(*state.store, suffix).ruleId == state.grammar.rules.sliceSuffix) {
				const headRaw = cstTrimmedText(state, children[0]);
				immutable strHint = (index == 1 && headRaw.length >= 2 && headRaw[0] == '"') ? cast(ubyte) 1 : cast(ubyte) 0;
				current = creek.emit_slice.inferSliceRangeType(state, current, strHint);
			} else {
				current = inferPostfixSubscriptStep(state, current, suffix, depth);
			}
			if (current == creek.types.invalidType) return creek.types.invalidType;
			++index;
		} else if (text[0] == '.' || fp.string.startsWith(text, "->")) {
			size_t consumed = 1;
			immutable accessKind = text[0] == '-' ? creek.emit_ns.MemberAccessKind.arrow : creek.emit_ns.MemberAccessKind.dot;
			current = inferPostfixMemberStep(state, current, children, index, accessKind, depth, consumed);
			if (current == creek.types.invalidType) return creek.types.invalidType;
			index += consumed;
		} else if (text == "++" || text == "--") {
			immutable opRet = creek.emit_operator.inferUnaryOperatorType(state, text, current, creek.emit_operator.IncDecPosition.postfix, depth + 1);
			if (opRet != creek.types.invalidType) current = opRet;
			++index;
		} else if (fp.string.startsWith(text, "?.") || fp.string.startsWith(text, "?->")) {
			size_t consumed = 1;
			immutable accessKind = fp.string.startsWith(text, "?->") ? creek.emit_ns.MemberAccessKind.arrow : creek.emit_ns.MemberAccessKind.dot;
			current = creek.emit_error.inferOptionalMemberStep(state, current, children, index, accessKind, depth, consumed);
			if (current == creek.types.invalidType) return creek.types.invalidType;
			index += consumed;
		} else {
			++index;
		}
	}
	return current;
}

private creek.types.TypeId inferPostfixCallStep(ref creek.emit_state.EmitState state, creek.types.TypeId current, ecrs.registry.EntityId suffix, size_t depth) @trusted {
	if (creek.types.typeOf(*state.types, current).specialRecord == creek.types.SpecialRecordKind.functionRef)
		return creek.emit_lambda.inferFunctionRefCallType(state, current);
	if (creek.types.typeOf(*state.types, current).kind == creek.types.TypeKind.record)
		return creek.emit_operator.inferCallOperatorType(state, current, suffix, depth + 1);
	if (creek.types.typeOf(*state.types, current).kind == creek.types.TypeKind.pointer)
		current = creek.types.typeOf(*state.types, current).inner;
	if (creek.types.typeOf(*state.types, current).kind != creek.types.TypeKind.function_)
		return creek.types.invalidType;
	if (creek.types.isParameterizedFunction(*state.types, current))
		return creek.emit_cxx.unwrapCxxRefReturnType(*state.types, creek.emit_comptime.inferParameterizedCallType(state, current, suffix, depth + 1));
	return creek.emit_cxx.unwrapCxxRefReturnType(*state.types, creek.types.typeOf(*state.types, current).inner);
}

private creek.types.TypeId inferPostfixSubscriptStep(ref creek.emit_state.EmitState state, creek.types.TypeId current, ecrs.registry.EntityId suffix, size_t depth) @trusted {
	if (creek.types.typeOf(*state.types, current).kind == creek.types.TypeKind.slice
		|| creek.types.typeOf(*state.types, current).kind == creek.types.TypeKind.vector_)
		return creek.types.typeOf(*state.types, current).inner;
	if (creek.types.typeOf(*state.types, current).kind == creek.types.TypeKind.comptimeString)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
	if (creek.types.typeOf(*state.types, current).kind == creek.types.TypeKind.record)
		return creek.emit_operator.inferSubscriptOperatorType(state, current, suffix, depth + 1);
	immutable decayed = decayType(*state.types, current);
	if (creek.types.typeOf(*state.types, decayed).kind != creek.types.TypeKind.pointer)
		return creek.types.invalidType;
	return creek.types.typeOf(*state.types, decayed).inner;
}

private bool isVlaIdentNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const text = cstTrimmedText(state, node);
	if (text.length == 0) return false;
	const sym = creek.emit_state.lookupSymbol(state, text);
	return sym !is null && sym.isVla;
}

/// Infers the result `TypeId` of a `.member` or `->member` postfix step (including optional trailing call arguments).
package creek.types.TypeId inferPostfixMemberStep(ref creek.emit_state.EmitState state, creek.types.TypeId current, const(ecrs.registry.EntityId)[] children, size_t index, creek.emit_ns.MemberAccessKind accessKind, size_t depth, ref size_t consumedOut) @trusted {
	consumedOut = 1;
	immutable isArrow = accessKind == creek.emit_ns.MemberAccessKind.arrow;
	immutable suffix = children[index];
	creek.types.TypeId baseType = current;
	if (isArrow && creek.types.typeOf(*state.types, baseType).kind == creek.types.TypeKind.record) {
		immutable chained = creek.emit_operator.inferArrowTargetType(state, baseType, depth + 1);
		if (chained != creek.types.invalidType) baseType = chained;
	}
	immutable hasCall = index + 1 < children.length && cstTrimmedText(state, children[index + 1]).length > 0 && cstTrimmedText(state, children[index + 1])[0] == '(';
	if (hasCall && !isArrow) {
		immutable seqType = inferBuiltinSequenceMethod(state, baseType, children, index, suffix, depth);
		if (seqType != creek.types.invalidType) {
			consumedOut = 2;
			return seqType;
		}
	}
	if (hasCall) {
		immutable ufcsType = creek.emit_ns.tryInferUfcsCallType(state, baseType, suffix, children[index + 1], accessKind, depth + 1);
		if (ufcsType != creek.types.invalidType) {
			consumedOut = 2;
			return ufcsType;
		}
	}
	creek.types.TypeId recId = baseType;
	if (isArrow) {
		recId = decayType(*state.types, recId);
		if (creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.pointer) return creek.types.invalidType;
		recId = creek.types.typeOf(*state.types, recId).inner;
	}
	immutable identNode = findMemberIdent(state, suffix);
	const memberName = extractIdentifierText(state, identNode);
	immutable fieldPath = creek.types.resolvePromotedField(*state.types, recId, memberName);
	if (fieldPath.status == creek.types.FieldLookupStatus.found)
		return creek.types.typeOf(*state.types, fieldPath.leafRecordId).fields[fieldPath.leafFieldIndex].fieldType;
	return creek.types.invalidType;
}

private creek.types.TypeId inferBuiltinSequenceMethod(ref creek.emit_state.EmitState state, creek.types.TypeId baseType, const(ecrs.registry.EntityId)[] children, size_t index, ecrs.registry.EntityId suffix, size_t depth) @trusted {
	immutable sliceIdent = findDirectChild(state, suffix, state.grammar.rules.identifier);
	const methodName = extractIdentifierText(state, sliceIdent);
	immutable baseKind = creek.types.typeOf(*state.types, baseType).kind;
	if (baseKind == creek.types.TypeKind.slice && methodName == "at")
		return creek.emit_slice.instantiateCreekOption(state, creek.types.typeOf(*state.types, baseType).inner, depth + 1);
	immutable isVlaBase = index == 1 && isVlaIdentNode(state, children[0]);
	immutable isStrBase = index == 1 && cstTrimmedText(state, children[0]).length > 0 && cstTrimmedText(state, children[0])[0] == '"';
	if (methodName == "subslice") {
		if (baseKind == creek.types.TypeKind.slice || baseKind == creek.types.TypeKind.array || baseKind == creek.types.TypeKind.comptimeString || isVlaBase || isStrBase)
			return creek.emit_slice.instantiateCreekOption(state, creek.emit_slice.inferSliceRangeType(state, baseType, isStrBase ? 1 : 0), depth + 1);
	}
	if (methodName == "length") {
		if (baseKind == creek.types.TypeKind.slice || baseKind == creek.types.TypeKind.array || baseKind == creek.types.TypeKind.vector_ || baseKind == creek.types.TypeKind.comptimeString
			|| isVlaBase
			|| (baseKind == creek.types.TypeKind.pointer && creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, baseType).inner).kind == creek.types.TypeKind.char_))
			return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	}
	if (methodName == "pointer") {
		immutable origin = isVlaBase
			? creek.emit_slice.SequenceOrigin.vla
			: (isStrBase ? creek.emit_slice.SequenceOrigin.stringLiteral : creek.emit_slice.SequenceOrigin.plain);
		return creek.emit_slice.inferPointerOfType(state, baseType, origin);
	}
	return creek.types.invalidType;
}

private bool isControlTypeRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.blockExpression || rule == rules.selectionStatement
		|| rule == rules.switchExpression || rule == rules.iterationStatement
		|| rule == rules.labeledExpression || rule == rules.labeledItem;
}

// bounded: `creek.emit_state.maxEmitDepth`, dispatching Creek control-flow expression type inference
private creek.types.TypeId inferControlExprType(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (rule == rules.blockExpression) return inferBlockExprType(state, node, null, depth);
	if (rule == rules.switchExpression) return creek.emit_switch.inferSwitchExprType(state, node, depth);
	if (rule == rules.labeledExpression) return inferLabeledExprType(state, node, depth);
	if (rule == rules.labeledItem) return inferLabeledItemType(state, node, depth);
	return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

/// Registers local declaration types from a `for_init` or `declaration` CST node into the active speculative scope for expression type inference.
///
/// Params:
///   state = Emitter state with a speculative scope pushed.
///   itemNode = `for_init` or `declaration` CST entity.
///   depth = Recursion depth counter.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// registerSpeculativeInit(state, ecrs.registry.invalidEntity, 0);
/// ---
void registerSpeculativeInit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, size_t depth = 0) @trusted {
	if (itemNode == ecrs.registry.invalidEntity || state.grammar is null) return;
	registerSpeculativeDecl(state, itemNode, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, registering local declaration types in a speculative scope for type inference
private void registerSpeculativeDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable itemRule = parse.cst.syntaxNodeOf(*state.store, itemNode).ruleId;
	immutable destructNode = itemRule == rules.destructuringDeclaration
		? itemNode
		: findDirectChild(state, itemNode, rules.destructuringDeclaration);
	if (destructNode != ecrs.registry.invalidEntity) {
		creek.emit_switch.registerDestructuringInference(state, destructNode, depth + 1);
		return;
	}
	immutable declNode = (itemRule == rules.declaration || itemRule == rules.forInit)
		? itemNode
		: findDirectChild(state, itemNode, rules.declaration);
	if (declNode == ecrs.registry.invalidEntity) return;
	immutable specNode = findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return;
	immutable savedFailed = state.failed;
	immutable spec = resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!savedFailed) {
		fp.string.free(state.errorMessage);
		state.failed = false;
	}
	if (!spec.ok) return;
	registerSpeculativeInitDecls(state, declNode, spec, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, walking `init_declarator_list` in speculative scope
private void registerSpeculativeInitDecls(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref const DeclSpecResult spec, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.initDeclarator) {
			immutable declNode = findDirectChild(state, child, rules.declarator);
			if (declNode == ecrs.registry.invalidEntity) continue;
			auto resolved = resolveDeclarator(state, declNode, spec.baseType, depth + 1, specQualifiers(spec));
			scope(exit) freeDeclarator(resolved);
			if (!resolved.ok || fp.string.size(resolved.name) == 0) continue;
			creek.types.TypeId fullType = resolved.fullType;
			if (spec.isAuto && !spec.hasTypeSpec) {
				immutable initNode = findDirectChild(state, child, rules.initializer);
				if (initNode != ecrs.registry.invalidEntity)
					fullType = decayType(*state.types, inferExpressionType(state, initNode, depth + 1));
			}
			if (fullType == creek.types.invalidType) continue;
			if (spec.isTypedef) {
				cast(void) creek.emit_state.registerTypedef(state, fp.string.slice(resolved.name), fullType, resolved.topQuals);
			} else {
				creek.emit_state.SymbolEntry entry;
				const copy = fp.string.clone(fp.string.slice(resolved.name));
				if (!copy.isNull) {
					entry.name = cast(fp.string.String) copy.get;
					entry.typeId = fullType;
					entry.kind = creek.emit_state.SymbolKind.localSlot;
					cast(void) creek.emit_state.registerSymbol(state, entry);
				}
			}
		} else if (rule != rules.declarationSpecifiers && rule != rules.initializer) {
			registerSpeculativeInitDecls(state, child, spec, depth + 1);
		}
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning for `break`/`continue` targeting the current loop or block
private void scanControlJumps(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(char)[] labelName, ControlAnalysisMode mode, ref ControlBodyAnalysis analysis, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.deferStatement || rule == rules.lambdaExpression) return;
	if (rule == rules.jumpStatement || rule == rules.orJumpExpr) {
		recordTargetedJump(state, node, labelName, mode, analysis, depth + 1);
		return;
	}
	if (mode != ControlAnalysisMode.constexprBlock && (rule == rules.iterationStatement || (rule == rules.selectionStatement && fp.string.startsWith(cstTrimmedText(state, node), "switch")))) {
		if (labelName.length == 0) return;
		foreach (child; parse.cst.childrenOf(*state.store, node))
			scanControlJumpsLabeledOnly(state, child, labelName, mode, analysis, depth + 1);
		return;
	}
	if (mode != ControlAnalysisMode.constexprBlock && rule == rules.labeledItem) {
		immutable lblNode = findDirectChild(state, node, rules.label);
		immutable lblIdent = lblNode != ecrs.registry.invalidEntity ? findDirectChild(state, lblNode, rules.identifier) : ecrs.registry.invalidEntity;
		if (lblIdent != ecrs.registry.invalidEntity && labelName.length > 0 && extractIdentifierText(state, lblIdent) == labelName)
			return;
	}
	if (mode != ControlAnalysisMode.constexprBlock && rule == rules.labeledExpression) {
		const innerLabel = extractLabeledExprName(state, node);
		if (innerLabel.length > 0 && innerLabel == labelName)
			return;
		if (labelName.length == 0) return;
		foreach (child; parse.cst.childrenOf(*state.store, node))
			scanControlJumpsLabeledOnly(state, child, labelName, mode, analysis, depth + 1);
		return;
	}
	if (rule == rules.blockExpression) {
		if (!creek.emit_state.pushScope(state)) return;
		scope(exit) creek.emit_state.popScope(state);
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem)
				registerSpeculativeDecl(state, child, depth + 1);
			scanControlJumps(state, child, labelName, mode, analysis, depth + 1);
		}
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		scanControlJumps(state, child, labelName, mode, analysis, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning nested loops/switches strictly for labeled jumps matching `labelName`
private void scanControlJumpsLabeledOnly(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(char)[] labelName, ControlAnalysisMode mode, ref ControlBodyAnalysis analysis, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity || labelName.length == 0) return;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.deferStatement) return;
	if (rule == rules.labeledItem) {
		immutable lblNode = findDirectChild(state, node, rules.label);
		immutable lblIdent = lblNode != ecrs.registry.invalidEntity ? findDirectChild(state, lblNode, rules.identifier) : ecrs.registry.invalidEntity;
		if (lblIdent != ecrs.registry.invalidEntity && extractIdentifierText(state, lblIdent) == labelName)
			return;
	}
	if (rule == rules.labeledExpression) {
		const innerLabel = extractLabeledExprName(state, node);
		if (innerLabel.length > 0 && innerLabel == labelName)
			return;
	}
	if (rule == rules.jumpStatement || rule == rules.orJumpExpr) {
		const parts = resolveJumpLabelAndExpr(state, node, labelName);
		if (parts.label == labelName)
			recordTargetedJump(state, node, labelName, mode, analysis, depth + 1);
		return;
	}
	if (rule == rules.blockExpression) {
		if (!creek.emit_state.pushScope(state)) return;
		scope(exit) creek.emit_state.popScope(state);
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem)
				registerSpeculativeDecl(state, child, depth + 1);
			scanControlJumpsLabeledOnly(state, child, labelName, mode, analysis, depth + 1);
		}
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		scanControlJumpsLabeledOnly(state, child, labelName, mode, analysis, depth + 1);
}

private void recordTargetedJump(ref creek.emit_state.EmitState state, ecrs.registry.EntityId jumpNode, const(char)[] labelName, ControlAnalysisMode mode, ref ControlBodyAnalysis analysis, size_t depth) @trusted {
	const raw = cstTrimmedText(state, jumpNode);
	if (mode == ControlAnalysisMode.constexprBlock) {
		if (!fp.string.startsWith(raw, "return")) return;
		const rules = &state.grammar.rules;
		immutable retExpr = findDirectChild(state, jumpNode, rules.expression);
		immutable payload = retExpr != ecrs.registry.invalidEntity ? retExpr : findDirectChild(state, jumpNode, rules.orJumpPayload);
		if (payload != ecrs.registry.invalidEntity) {
			analysis.hasValueBreak = true;
			immutable exprType = decayType(*state.types, inferExpressionType(state, payload, depth + 1));
			if (exprType != creek.types.invalidType)
				analysis.breakType = unifyBranchTypes(*state.types, analysis.breakType, exprType);
		}
		return;
	}
	const isBreak = fp.string.startsWith(raw, "break");
	const isContinue = fp.string.startsWith(raw, "continue");
	if (!isBreak && !isContinue) return;
	if (mode == ControlAnalysisMode.blockBody && isContinue) return;

	const parts = resolveJumpLabelAndExpr(state, jumpNode, labelName);
	if (parts.label.length > 0 && parts.label != labelName) return;
	if (mode == ControlAnalysisMode.blockBody && (labelName.length == 0 || parts.label != labelName))
		return;

	immutable savedRoot = state.cstRoot;
	if (parts.exprCstRoot != ecrs.registry.invalidEntity)
		state.cstRoot = parts.exprCstRoot;
	scope(exit) state.cstRoot = savedRoot;

	if (isBreak) {
		if (parts.exprNode != ecrs.registry.invalidEntity) {
			analysis.hasValueBreak = true;
			immutable exprType = decayType(*state.types, inferExpressionType(state, parts.exprNode, depth + 1));
			if (exprType != creek.types.invalidType)
				analysis.breakType = unifyBranchTypes(*state.types, analysis.breakType, exprType);
		} else {
			analysis.hasBareBreak = true;
		}
	} else if (parts.exprNode != ecrs.registry.invalidEntity) {
		analysis.hasValueContinue = true;
		immutable exprType = decayType(*state.types, inferExpressionType(state, parts.exprNode, depth + 1));
		if (exprType != creek.types.invalidType)
			analysis.continueType = unifyBranchTypes(*state.types, analysis.continueType, exprType);
	} else {
		analysis.hasBareContinue = true;
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, block expression type inference
private creek.types.TypeId inferBlockExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, const(char)[] labelName, size_t depth) @trusted {
	immutable info = analyzeControlBody(state, blockNode, labelName, ControlAnalysisMode.blockBody, depth);
	immutable hasBreakType = info.hasValueBreak && info.breakType != creek.types.invalidType;
	return hasBreakType ? info.breakType : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

/// Infers the return type yielded by explicit `return expr;` statements inside a `constexpr { ... }` block expression.
package creek.types.TypeId inferConstexprBlockReturnType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth = 0) @trusted {
	immutable info = analyzeControlBody(state, blockNode, null, ControlAnalysisMode.constexprBlock, depth);
	immutable hasRet = info.hasValueBreak && info.breakType != creek.types.invalidType;
	return hasRet ? info.breakType : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether an expression or statement unconditionally diverges (`return`/`break`/`continue`/`goto`/`[[noreturn]]`/`__builtin_trap`)
/// Returns true when `node` unconditionally diverges via a jump, diverging block, `__builtin_trap`/`__builtin_unreachable`, or a call to a `[[noreturn]]` function.
package bool exprAlwaysDiverges(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.jumpStatement || rule == rules.orJumpExpr) return true;
	if (rule == rules.labeledExpression) return false;
	if (rule == rules.blockExpression) return blockAlwaysDiverges(state, node, depth + 1);
	if (rule == rules.postfixExpression) return isNoreturnCallPostfix(state, node);
	if (rule == rules.unlabeledStatement || rule == rules.expressionStatement || rule == rules.statement || rule == rules.blockItem) {
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (cRule == rules.attributeSpecifierSeq || cRule == rules.attributeSpecifier) continue;
			return exprAlwaysDiverges(state, child, depth + 1);
		}
		return false;
	}
	const kids = parse.cst.childrenOf(*state.store, node);
	if (kids.length == 1) return exprAlwaysDiverges(state, kids[0], depth + 1);
	return false;
}

private bool isNoreturnCallPostfix(ref creek.emit_state.EmitState state, ecrs.registry.EntityId postfixNode) @trusted {
	const kids = parse.cst.childrenOf(*state.store, postfixNode);
	if (kids.length < 2) return false;
	const lastText = cstTrimmedText(state, kids[$ - 1]);
	if (lastText.length == 0 || lastText[0] != '(') return false;
	if (kids.length == 2) {
		const calleeName = cstTrimmedText(state, kids[0]);
		const builtinLeaf = creek.emit_ns.matchCreekBuiltinLeaf(state, calleeName);
		if (calleeName == "__builtin_trap" || calleeName == "__builtin_unreachable"
			|| builtinLeaf == "unreachable" || builtinLeaf == "panic")
			return true;
		return symbolIsNoreturn(state, calleeName);
	}
	const prevText = cstTrimmedText(state, kids[$ - 2]);
	if (prevText.length > 0 && (prevText[0] == '.' || fp.string.startsWith(prevText, "->"))) {
		immutable qualNode = findDirectChild(state, kids[$ - 2], state.grammar.rules.qualifiedMemberName);
		if (qualNode != ecrs.registry.invalidEntity)
			return symbolIsNoreturn(state, extractIdentifierText(state, qualNode));
		immutable identNode = findMemberIdent(state, kids[$ - 2]);
		if (identNode != ecrs.registry.invalidEntity)
			return symbolIsNoreturn(state, extractIdentifierText(state, identNode));
	}
	return false;
}

private bool symbolIsNoreturn(ref creek.emit_state.EmitState state, const(char)[] name) {
	if (name.length == 0) return false;
	const sym = creek.emit_state.lookupSymbol(state, name);
	if (sym is null) return false;
	if (sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.templateFunction)
		return sym.isNoreturn;
	if (sym.kind == creek.emit_state.SymbolKind.overloadSet && sym.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
		const members = fp.dynarray.slice(state.overloadSets[sym.overloadSetIndex].members);
		if (members.length == 0) return false;
		foreach (ref member; members)
			if (!member.isNoreturn) return false;
		return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a block ends in a jump or `[[noreturn]]` call
/// Returns true when `blockNode` ends with an unconditional jump or `[[noreturn]]` / `__builtin_trap` call.
package bool blockAlwaysDiverges(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth = 0) @trusted {
	if (blockNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId lastItem = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockItem) lastItem = child;
	}
	if (lastItem == ecrs.registry.invalidEntity) return false;
	return exprAlwaysDiverges(state, lastItem, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, labeled expression (`blk: { ... }`) type inference
private creek.types.TypeId inferLabeledExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const labelName = extractLabeledExprName(state, node);
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.blockExpression)
			return inferBlockExprType(state, child, labelName, depth + 1);
	}
	return creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, labeled block item (`blk: { ... }`) type inference
private creek.types.TypeId inferLabeledItemType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const(char)[] labelName;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.label) {
			immutable identNode = findDirectChild(state, child, rules.identifier);
			if (identNode != ecrs.registry.invalidEntity)
				labelName = extractIdentifierText(state, identNode);
		} else if (rule == rules.unlabeledStatement || rule == rules.statement) {
			immutable inner = unwrapControlStatement(state, child);
			immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
			if (innerRule == rules.blockExpression) return inferBlockExprType(state, inner, labelName, depth + 1);
			if (innerRule == rules.switchExpression) return creek.emit_switch.inferSwitchExprType(state, inner, depth + 1);
		}
	}
	return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Type resolution handles scalar specs, nested declarators, function prototypes, structs, enums, and constant folding.
	static import creek.driver;
	static import doir.core.builders;
	static import doir.core.strings;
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

	auto parsed = creek.syntax.grammar.parseInto(grammar, store, "(-2147483647 - 1)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
	state.cstRoot = parsed.root;
	auto intMin = evaluateConstantExpr(state, parsed.root);
	scope(exit) freeConstantValue(intMin);
	assert(intMin.kind == ConstantKind.integer, "INT_MIN folds");
	assert(intMin.signedValue == int.min, "INT_MIN equals -2147483648");

	auto nullParsed = creek.syntax.grammar.parseInto(grammar, store, "((void *)0)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
	state.cstRoot = nullParsed.root;
	auto nullVal = evaluateConstantExpr(state, nullParsed.root);
	scope(exit) freeConstantValue(nullVal);
	assert(nullVal.kind == ConstantKind.nullPointer, "((void *)0) folds to nullPointer");
}
