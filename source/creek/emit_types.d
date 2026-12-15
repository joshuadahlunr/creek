/// CST-to-C23 type specifier, declarator, literal, and constant-expression resolution over `libparse` ECRS CSTs (`creek.spec.md` §3–4).
module creek.emit_types;

static import creek.comptime_eval;
static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_expr;
static import creek.emit_interop;
static import creek.emit_ns;
static import creek.emit_state;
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
	bool isInline = false; /// True if `inline` appeared in the specifiers.
	bool isConst = false; /// True if `const` appeared in the specifiers.
	bool isVolatile = false; /// True if `volatile` appeared in the specifiers.
	bool isAtomic = false; /// True if `_Atomic` appeared in the specifiers.
	bool isThreadLocal = false; /// True if `thread_local` / `_Thread_local` appeared in the specifiers.
	bool isConstexpr = false; /// True if `constexpr` appeared in the specifiers.
	bool isComptime = false; /// True if `comptime` / `_Comptime` appeared in the specifiers.
	bool isAuto = false; /// True if C23 `auto` appeared in the specifiers.
	bool hasTypeSpec = false; /// True if an explicit type specifier (scalar, typedef, record, enum, or `typeof`) appeared.
	bool ok = false; /// True when specifiers resolved cleanly.
}

/// Result of resolving a `declarator` or `abstract_declarator` CST node.
/// Release with `scope(exit) freeDeclarator(result)`.
struct DeclaratorResult {
	fp.string.String name; /// Declared identifier (empty for abstract declarators); owned.
	creek.types.TypeId fullType = creek.types.invalidType; /// Complete C23 type including pointers, arrays, and function signatures.
	fp.dynarray.DynamicArray!(fp.string.String) parameterNames; /// Parameter identifiers for function declarators; owned.
	fp.dynarray.DynamicArray!(creek.types.ParamStage) paramStages; /// Per-parameter comptime/deduced stages; owned.
	ecrs.registry.EntityId vlaLengthExpr = ecrs.registry.invalidEntity; /// Runtime array-length expression CST entity for C23 VLAs.
	creek.types.PointerQualifiers topQuals = creek.types.PointerQualifiers.none; /// Top-level `volatile`/`_Atomic` qualifiers on the declared object.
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
	fp.string.String textValue; /// Decoded string bytes when `kind == ConstantKind.stringBytes`; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical C23 type of this constant.
	ConstantKind kind = ConstantKind.invalid; /// Constant category.
	bool isUnsigned = false; /// True for unsigned integer constants.
	bool isImaginary = false; /// True for imaginary floating-point literals such as `1.0iF`.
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
	while (end < raw.length && !isSpaceByte(raw[end])) ++end;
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

	ScalarSpecAccumulator accum;
	if (!collectSpecifiers(state, specNode, result, accum, depth + 1, enumAttrHint)) return result;

	if (accum.explicitType != creek.types.invalidType) {
		result.baseType = creek.emit_attr.applyTypeUseAttributes(state, specNode, accum.explicitType, depth + 1, creek.emit_attr.TypeUseAttrMode.specOnly);
		result.hasTypeSpec = true;
		result.ok = result.baseType != creek.types.invalidType;
		return result;
	}
	result.hasTypeSpec = hasAnyScalarSpec(accum);
	result.baseType = finalizeScalarSpec(state, accum);
	if (result.baseType != creek.types.invalidType)
		result.baseType = creek.emit_attr.applyTypeUseAttributes(state, specNode, result.baseType, depth + 1, creek.emit_attr.TypeUseAttrMode.specOnly);
	result.ok = result.baseType != creek.types.invalidType;
	return result;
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
DeclaratorResult resolveDeclarator(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, creek.types.TypeId baseType, size_t depth = 0, creek.types.PointerQualifiers baseQuals = creek.types.PointerQualifiers.none) @trusted {
	DeclaratorResult result;
	if (depth >= creek.emit_state.maxEmitDepth || baseType == creek.types.invalidType) return result;

	creek.types.TypeId current = baseType;
	auto pendingQuals = baseQuals;
	ecrs.registry.EntityId directNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, declNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == state.grammar.rules.pointer) {
			current = applyPointerStars(state, child, current, pendingQuals);
			if (current == creek.types.invalidType) return result;
		} else if (rule == state.grammar.rules.directDeclarator || rule == state.grammar.rules.directAbstractDeclarator) {
			directNode = child;
		}
	}
	if (directNode == ecrs.registry.invalidEntity) {
		result.fullType = current;
		result.topQuals = pendingQuals;
		result.ok = true;
		return result;
	}
	return resolveDirectDeclarator(state, directNode, current, depth + 1, pendingQuals);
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

/// Resolves a Creek semicolon-free `standalone_type_definition` CST node (`struct`/`union`/`enum` body without `;`).
///
/// Params:
///   state = Emitter state.
///   node = `standalone_type_definition` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Resolved canonical `TypeId`, or `creek.types.invalidType` on error.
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
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// creek.emit_state.EmitState state;
/// scope(exit) creek.emit_state.free(state);
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable));
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "struct Point { int x; }");
/// state.cstRoot = parsed.root;
/// immutable ext = findDirectChild(state, parsed.root, grammar.rules.externalDeclaration);
/// immutable stdDef = findDirectChild(state, ext, grammar.rules.standaloneTypeDefinition);
/// assert(resolveStandaloneTypeDef(state, stdDef) != creek.types.invalidType);
/// ---
creek.types.TypeId resolveStandaloneTypeDef(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	creek.emit_ns.DeclAttrInfo attrs;
	scope(exit) creek.emit_ns.freeDeclAttrInfo(attrs);
	creek.emit_ns.extractDeclAttrs(state, node, attrs);
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, node, rawAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	immutable layoutHints = creek.emit_attr.extractLayoutHints(state, fp.dynarray.slice(rawAttrs));

	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.structOrUnionDefinition || childRule == rules.structOrUnionSpecifier) {
			immutable recId = resolveRecordSpecifier(state, child, depth + 1);
			if (recId == creek.types.invalidType) return creek.types.invalidType;
			if (attrs.isCxxClass) creek.types.markCxxClass(*state.types, recId);
			if (layoutHints.isPacked || layoutHints.alignBytes > 0) {
				immutable packMode = layoutHints.isPacked ? creek.types.RecordPackMode.packed : creek.types.RecordPackMode.natural;
				if (!creek.types.applyRecordLayoutModifiers(*state.types, recId, state.typesBlock, *state.strings, packMode, layoutHints.alignBytes))
					return creek.types.invalidType;
			}
			if (fp.dynarray.size(rawAttrs) > 0) {
				if (!creek.emit_attr.registerRecordAttrSpec(state, fp.dynarray.slice(rawAttrs), recId))
					return creek.types.invalidType;
				immutable recDoir = creek.types.ensureDoirType(*state.types, recId, state.typesBlock, *state.strings);
				if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(rawAttrs), creek.types.AttrTarget.type_, recDoir))
					return creek.types.invalidType;
			}
			return recId;
		}
		if (childRule == rules.enumDefinition || childRule == rules.enumSpecifier) {
			immutable enumHint = fp.dynarray.size(rawAttrs) > 0 ? EnumAttrHint.attributed : EnumAttrHint.plain;
			immutable enumId = resolveEnumSpecifier(state, child, depth + 1, enumHint);
			if (enumId != creek.types.invalidType && fp.dynarray.size(rawAttrs) > 0) {
				immutable enumDoir = creek.types.ensureDoirType(*state.types, enumId, state.typesBlock, *state.strings);
				if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(rawAttrs), creek.types.AttrTarget.type_, enumDoir))
					return creek.types.invalidType;
			}
			return enumId;
		}
	}
	return creek.types.invalidType;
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
	if (firstKind == creek.types.TypeKind.pointer && secondKind == creek.types.TypeKind.pointer) {
		if (creek.types.typeOf(types, creek.types.typeOf(types, decayedFirst).inner).kind == creek.types.TypeKind.void_)
			return decayedSecond;
		if (creek.types.typeOf(types, creek.types.typeOf(types, decayedSecond).inner).kind == creek.types.TypeKind.void_)
			return decayedFirst;
		return creek.types.typeOf(types, decayedFirst).inner == creek.types.typeOf(types, decayedSecond).inner
			? decayedFirst
			: creek.types.makePointer(types, creek.types.builtinType(types, creek.types.TypeKind.void_));
	}
	if ((creek.types.isIntegerKind(firstKind) || creek.types.isFloatKind(firstKind) || creek.types.isComplexKind(firstKind))
		&& (creek.types.isIntegerKind(secondKind) || creek.types.isFloatKind(secondKind) || creek.types.isComplexKind(secondKind)))
		return creek.types.usualArithmeticType(types, decayedFirst, decayedSecond);
	return creek.types.invalidType;
}

/// Extracts optional target label text and value expression CST entity from a `break` or `continue` `jump_statement`.
///
/// Params:
///   state = Emitter state.
///   jumpNode = `jump_statement` CST entity.
///   labelOut = Receives the label identifier slice (empty when unlabeled).
///   exprOut = Receives the optional value `expression` entity (or `invalidEntity`).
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
/// const(char)[] label;
/// ecrs.registry.EntityId expr = ecrs.registry.invalidEntity;
/// extractJumpLabelAndExpr(state, ecrs.registry.invalidEntity, label, expr);
/// assert(label.length == 0);
/// ---
void extractJumpLabelAndExpr(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId jumpNode, ref const(char)[] labelOut, ref ecrs.registry.EntityId exprOut) @trusted {
	labelOut = null;
	exprOut = ecrs.registry.invalidEntity;
	if (jumpNode == ecrs.registry.invalidEntity) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, jumpNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.identifier && labelOut.length == 0)
			labelOut = extractIdentifierText(state, child);
		else if (rule == rules.expression && exprOut == ecrs.registry.invalidEntity)
			exprOut = child;
	}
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

/// Returns the CST entity that supplies the trailing value of `blockNode` (`tail_expression`, or final value-producing braced `block_item`), or `invalidEntity` if none.
///
/// Params:
///   state = Emitter state.
///   blockNode = `block_expression` CST entity.
///
/// Returns: Trailing value CST entity, or `ecrs.registry.invalidEntity`.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "{ 1 + 2 }", creek.syntax.grammar.GrammarEntry.standaloneExpression);
/// state.cstRoot = parsed.root;
/// assert(findBlockValueTail(state, parsed.root) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId findBlockValueTail(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode) @trusted {
	if (blockNode == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId lastItem = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.tailExpression) return child;
		if (rule == rules.blockItem) lastItem = child;
	}
	if (lastItem == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	return isValueProducingBlockItem(state, lastItem) ? lastItem : ecrs.registry.invalidEntity;
}

// bounded: 6 wrapper layers, unwrapping `statement -> unlabeled_statement -> primary_block_statement -> block_expression`
/// Unwraps wrapper statement CST nodes (`statement`, `unlabeled_statement`, `primary_block_statement`, `branch_expression`) to the inner control node.
///
/// Params:
///   state = Emitter state.
///   node = Statement or branch CST entity.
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
	if (rule == rules.blockExpression || rule == rules.selectionStatement || rule == rules.iterationStatement || rule == rules.jumpStatement || rule == rules.deferStatement)
		return node;
	if (rule == rules.statement || rule == rules.unlabeledStatement || rule == rules.branchExpression) {
		foreach (kid; parse.cst.childrenOf(*state.store, node)) {
			if (parse.cst.syntaxNodeOf(*state.store, kid).ruleId != rules.attributeSpecifier)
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
		analysis.tailNode = findBlockValueTail(state, actualBody);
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
	if (depth >= creek.emit_state.maxEmitDepth || typeNameNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	immutable specNode = findDirectChild(state, typeNameNode, state.grammar.rules.specifierQualifierList);
	if (specNode == ecrs.registry.invalidEntity) return creek.types.invalidType;
	immutable spec = resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!spec.ok) return creek.types.invalidType;
	immutable absNode = findDirectChild(state, typeNameNode, state.grammar.rules.abstractDeclarator);
	if (absNode == ecrs.registry.invalidEntity) return spec.baseType;
	auto declaration = resolveDeclarator(state, absNode, spec.baseType, depth + 1, specQualifiers(spec));
	scope(exit) freeDeclarator(declaration);
	return declaration.ok ? declaration.fullType : creek.types.invalidType;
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
	if (parse.cst.syntaxNodeOf(*state.store, parent).ruleId == state.grammar.rules.stringLiteral)
		return decodeSingleQuotedString(cstTrimmedText(state, parent), output);
	bool found = false;
	foreach (child; parse.cst.childrenOf(*state.store, parent)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == state.grammar.rules.stringLiteral) {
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
ConstantValue parseIntegerLiteral(ref const creek.emit_state.EmitState state, const(char)[] text) {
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
	ulong accumulator = 0;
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
		accumulator = accumulator * radix + digit;
		++cursor;
	}
	bool hasUnsigned = false;
	uint longCount = 0;
	while (cursor < text.length) {
		immutable suffix = text[cursor++];
		if (suffix == 'u' || suffix == 'U') hasUnsigned = true;
		else if (suffix == 'l' || suffix == 'L') ++longCount;
	}
	result.signedValue = cast(long) accumulator;
	result.isUnsigned = hasUnsigned || (radix != 10 && accumulator > cast(ulong) long.max);
	result.kind = ConstantKind.integer;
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
	++cursor;
	long code = 0;
	if (text[cursor] == '\\' && cursor + 1 < text.length) {
		++cursor;
		code = decodeEscapeByte(text, cursor);
	} else {
		code = cast(ubyte) text[cursor];
	}
	result.kind = ConstantKind.integer;
	result.signedValue = code;
	result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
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
	bool isFloat32 = false;
	bool isLongDouble = false;
	bool isImaginary = false;
	size_t end = text.length;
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
	immutable kind = isLongDouble
		? creek.types.TypeKind.ldouble
		: (isFloat32 ? creek.types.TypeKind.float_ : creek.types.TypeKind.double_);
	result.typeId = creek.types.builtinType(*state.types, kind);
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
	if (rule == rules.ifExpression) return evalConstantIf(state, node, depth + 1);
	if (rule == rules.genericSelection) {
		immutable selected = selectGenericAssociation(state, node, depth + 1);
		return selected != ecrs.registry.invalidEntity ? evaluateConstantExpr(state, selected, depth + 1) : result;
	}
	if (rule == rules.conditionalExpression && children.length == 3) {
		auto cond = evaluateConstantExpr(state, children[0], depth + 1);
		scope(exit) freeConstantValue(cond);
		return cond.kind == ConstantKind.integer ? evaluateConstantExpr(state, cond.signedValue != 0 ? children[1] : children[2], depth + 1) : result;
	}
	if (rule == rules.castExpression && children.length == 2) return evalConstantCast(state, children[0], children[1], depth + 1);
	if (rule == rules.unaryExpression) return evalConstantUnary(state, node, children, depth + 1);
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
	if (rule == rules.stringLiteral || (rule == rules.primaryExpression && children.length > 1 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == rules.stringLiteral)) {
		if (!decodeAdjacentStrings(state, node, result.textValue)) return ConstantValue.init;
		result.kind = ConstantKind.stringBytes;
		result.typeId = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_));
		return result;
	}
	if (rule == rules.qualifiedIdentifier) {
		const found = creek.emit_state.lookupSymbol(state, extractIdentifierText(state, node));
		if (found !is null && (found.kind == creek.emit_state.SymbolKind.enumConstant || found.kind == creek.emit_state.SymbolKind.comptimeConstant || found.hasConstexprValue)) {
			result.typeId = found.typeId;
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
	if (state.grammar.dialect == creek.driver.Dialect.creek && fp.string.contains(cstTrimmedText(state, condNode), "doir::"))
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
	if (decodeAdjacentStrings(state, assertNode, detail) && fp.string.size(detail) > 0) {
		fp.string.String fullMsg;
		scope(exit) fp.string.free(fullMsg);
		cast(void) fp.string.append(fullMsg, "static_assert failed: ", fp.string.slice(detail));
		return creek.emit_state.failEmit(state, fp.string.slice(fullMsg));
	}
	return creek.emit_state.failEmit(state, "static_assert failed");
}

private bool emitDeferredStaticAssert(ref creek.emit_state.EmitState state, ecrs.registry.EntityId assertNode, ecrs.registry.EntityId condNode, size_t depth) @trusted {
	immutable savedBlock = state.activeBlock.block;
	immutable savedPure = state.emitPureComptime;
	immutable savedInFn = state.inFunction;
	state.activeBlock = state.inFunction ? state.activeBlock : state.rootBlock;
	state.emitPureComptime = true;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.emitPureComptime = savedPure;
		state.inFunction = savedInFn;
	}

	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth);
	if (!condVal.valid)
		return creek.emit_state.failEmit(state, "static_assert condition is not a constant expression");
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	if (flag == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory converting static_assert condition");

	fp.string.String detail;
	scope(exit) fp.string.free(detail);
	cast(void) decodeAdjacentStrings(state, assertNode, detail);
	const msgText = fp.string.size(detail) > 0 ? fp.string.slice(detail) : "static_assert failed";
	immutable msgConst = creek.emit_state.freshName(state, "_c_sa_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
	immutable msgId = doir.core.strings.intern(*state.strings, msgText);
	immutable voidType = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[2] assertArgs = [flag, msgConst];
	if (doir.core.builders.pushConstant(state.activeBlock, msgConst, cstrType, doir.core.components.ast.bytesConstant(msgId)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidType, doir.core.strings.intern(*state.strings, "std.diagnostics.assert"), assertArgs[]) == ecrs.registry.invalidEntity)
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
	if (rule == rules.genericSelection) {
		immutable selected = selectGenericAssociation(state, node, depth + 1);
		return selected != ecrs.registry.invalidEntity ? inferExpressionType(state, selected, depth + 1) : creek.types.invalidType;
	}
	if (rule == rules.compoundLiteral)
		return resolveTypeName(state, findDirectChild(state, node, rules.typeName), depth + 1);
	if (isControlTypeRule(*rules, rule)) return inferControlExprType(state, rule, node, depth + 1);
	if (rule == rules.expression && children.length > 1) return inferExpressionType(state, children[$ - 1], depth + 1);
	if (rule == rules.assignmentExpression && children.length == 3) return inferExpressionType(state, children[0], depth + 1);
	if (rule == rules.conditionalExpression && children.length == 3) return inferTernaryType(state, children[1], children[2], depth + 1);
	if (isPrattBinaryRule(*rules, rule) && children.length == 2) return inferBinaryType(state, rule, children[0], children[1], depth + 1);
	if (rule == rules.castExpression && children.length == 2) return inferCastType(state, children[0], children[1], depth + 1);
	if (rule == rules.unaryExpression) return inferUnaryType(state, node, children, depth + 1);
	if (rule == rules.postfixExpression) return inferPostfixType(state, children, depth + 1);
	if (children.length == 1) return inferExpressionType(state, children[0], depth + 1);
	return creek.types.invalidType;
}

private creek.types.TypeId inferLeafExprType(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children) @trusted {
	const rules = &state.grammar.rules;
	if (rule == rules.integerConstant) return parseIntegerLiteral(state, cstTrimmedText(state, node)).typeId;
	if (rule == rules.characterConstant) return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (rule == rules.floatingConstant) return inferFloatLiteralType(state, node);
	if (rule == rules.predefinedConstant) return evalPredefinedConstant(state, cstTrimmedText(state, node)).typeId;
	if (rule == rules.stringLiteral || (rule == rules.primaryExpression && children.length > 1 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == rules.stringLiteral))
		return inferStringLiteralType(state, node);
	if (rule == rules.typeExpression) return creek.types.builtinType(*state.types, creek.types.TypeKind.type_);
	if (rule == rules.qualifiedIdentifier) {
		const identText = extractIdentifierText(state, node);
		const sym = creek.emit_state.lookupSymbol(state, identText);
		if (sym !is null) return sym.typeId;
		return creek.emit_interop.tryInferDoirPassthroughValueType(state, identText);
	}
	return creek.types.invalidType;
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
		}
	}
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
	bool hasFloat = false;
	bool hasDouble = false;
	bool hasComplex = false;
	bool hasVaList = false;
	bool hasInt128 = false;
	bool hasTypeKeyword = false;
	uint longCount = 0;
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
		else if (word == "thread_local" || word == "_Thread_local") result.isThreadLocal = true;
		else if (word == "constexpr") { result.isConstexpr = true; result.isConst = true; }
		else if (word == "comptime" || word == "_Comptime") result.isComptime = true;
		else if (word == "auto") result.isAuto = true;
		return true;
	}
	if (rule == rules.typeQualifier) {
		const word = extractIdentifierText(state, node);
		if (word == "const" || word == "__const" || word == "__const__") result.isConst = true;
		else if (word == "volatile" || word == "__volatile" || word == "__volatile__") result.isVolatile = true;
		else if (word == "_Atomic") result.isAtomic = true;
		return true;
	}
	if (rule == rules.functionSpecifier) {
		const word = extractIdentifierText(state, node);
		if (word == "inline" || word == "__inline" || word == "__inline__")
			result.isInline = true;
		return true;
	}
	if (rule == rules.alignmentSpecifier) {
		immutable alignVal = resolveAlignmentSpecifier(state, node, depth + 1);
		if (alignVal > result.alignBytes) result.alignBytes = alignVal;
		return true;
	}
	if (rule == rules.concreteTypeSpecifier)
		return collectConcreteTypeSpec(state, node, result, accum, depth + 1, enumAttrHint);
	if (rule == rules.typedefOrTypeCall) {
		const rawText = cstTrimmedText(state, node);
		if (fp.string.contains(rawText, "(")) {
			immutable ctorType = creek.emit_comptime.resolveTypeCallNode(state, node, depth + 1);
			if (ctorType == creek.types.invalidType) return false;
			accum.explicitType = ctorType;
			return true;
		}
		const name = extractIdentifierText(state, node);
		immutable found = creek.emit_state.lookupTypedef(state, name);
		if (found == creek.types.invalidType) {
			immutable passthrough = creek.emit_ns.lookupDoirPassthroughType(state, name);
			if (passthrough != creek.types.invalidType) {
				accum.explicitType = passthrough;
				return true;
			}
			if (state.mode == creek.emit_state.EmitMode.headerModule) state.unresolvedType = true;
			return false;
		}
		immutable quals = creek.emit_state.lookupTypedefQualifiers(state, name);
		if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0) result.isVolatile = true;
		if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0) result.isAtomic = true;
		accum.explicitType = found;
		return true;
	}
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
			return creek.emit_state.failEmit(state, "arbitrary-precision _BitInt(N) integers are not yet supported");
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
		if (childRule == rules.enumSpecifier) {
			accum.explicitType = resolveEnumSpecifier(state, child, depth + 1, enumAttrHint);
			return accum.explicitType != creek.types.invalidType;
		}
	}
	const word = extractIdentifierText(state, node);
	if (word == "void") accum.hasVoid = true;
	else if (word == "bool" || word == "_Bool") accum.hasBool = true;
	else if (word == "char") accum.hasChar = true;
	else if (word == "short") accum.hasShort = true;
	else if (word == "int") accum.hasInt = true;
	else if (word == "long") ++accum.longCount;
	else if (word == "signed" || word == "__signed" || word == "__signed__") accum.hasSigned = true;
	else if (word == "unsigned") accum.hasUnsigned = true;
	else if (word == "float") accum.hasFloat = true;
	else if (word == "double" || fp.string.startsWith(word, "_Float")) accum.hasDouble = true;
	else if (word == "_Complex" || word == "__complex__" || word == "__complex") accum.hasComplex = true;
	else if (word == "__builtin_va_list") accum.hasVaList = true;
	else if (word == "__int128") accum.hasInt128 = true;
	else if (word == "type" || word == "_Type") accum.hasTypeKeyword = true;
	return true;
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
	if (accum.hasFloat) return creek.types.builtinType(*state.types, creek.types.TypeKind.float_);
	if (accum.hasDouble)
		return creek.types.builtinType(*state.types, accum.longCount >= 1 ? creek.types.TypeKind.ldouble : creek.types.TypeKind.double_);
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
	if (accum.hasInt || accum.hasSigned) return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
}

/// Bitfield packing cursor carried across consecutive members of a `struct` or `union`.
struct BitfieldPackState {
	size_t backingIndex = fp.pointer.notFound; /// Backing integer field index in `fields`, or `notFound`.
	uint storageBits = 0; /// Storage unit width in bits (`32` or `64`).
	uint usedBits = 0; /// Bits consumed so far inside the current storage unit.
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
bool emitRecordMemberNode(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId memberNode, ref BitfieldPackState packState, size_t depth = 0) @trusted {
	if (memberNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	immutable saNode = findDirectChild(state, memberNode, rules.staticAssertDeclaration);
	if (saNode != ecrs.registry.invalidEntity)
		return evaluateStaticAssert(state, saNode, depth + 1);
	immutable ctMember = findDirectChild(state, memberNode, rules.comptimeMemberItem);
	if (ctMember != ecrs.registry.invalidEntity)
		return creek.emit_comptime.emitComptimeMemberItem(state, recordId, recordKind, ctMember, packState, depth + 1);
	immutable standaloneNode = findDirectChild(state, memberNode, rules.standaloneTypeDefinition);
	if (standaloneNode != ecrs.registry.invalidEntity) {
		immutable nestedType = resolveStandaloneTypeDef(state, standaloneNode, depth + 1);
		if (nestedType == creek.types.invalidType) return false;
		const nestedInfo = creek.types.typeOf(*state.types, nestedType);
		if (nestedInfo.kind == creek.types.TypeKind.record && fp.string.size(nestedInfo.tagName) == 0) {
			packState = BitfieldPackState.init;
			if (!creek.types.addRecordField(*state.types, recordId, "", nestedType))
				return false;
		}
		return true;
	}
	return populateRecordMember(state, recordId, recordKind == creek.types.RecordKind.union_, memberNode, packState, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, nested struct/union definitions
/// Resolves a `struct_or_union_specifier` or `struct_or_union_definition` CST node into its canonical `TypeId`.
///
/// Params:
///   state = Emitter state.
///   node = `struct_or_union_specifier` / `struct_or_union_definition` CST entity.
///   depth = Recursion depth counter.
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
creek.types.TypeId resolveRecordSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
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

	creek.types.TypeId recordId = creek.types.invalidType;
	if (tagName.length > 0) recordId = creek.emit_state.lookupTag(state, tagName);
	if (recordId == creek.types.invalidType) {
		recordId = creek.types.createRecord(*state.types, kind, tagName);
		if (recordId == creek.types.invalidType) return creek.types.invalidType;
		creek.types.setRecordNamespace(*state.types, recordId, state.currentNamespace);
		if (tagName.length > 0 && !creek.emit_state.registerTag(state, tagName, recordId))
			return creek.types.invalidType;
	}
	if (attrs.isCxxClass) creek.types.markCxxClass(*state.types, recordId);
	if (layoutHints.isPacked) creek.types.markRecordPacked(*state.types, recordId);
	if (layoutHints.alignBytes > 0) creek.types.raiseRecordAlignment(*state.types, recordId, layoutHints.alignBytes);
	if (!hasBody || creek.types.typeOf(*state.types, recordId).recordComplete)
		return recordId;

	BitfieldPackState packState;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.memberDeclaration) continue;
		if (!emitRecordMemberNode(state, recordId, kind, child, packState, depth + 1))
			return creek.types.invalidType;
	}
	creek.types.markRecordComplete(*state.types, recordId);
	if (!applyRecordFieldAttributes(state, recordId, node, depth + 1))
		return creek.types.invalidType;
	if (fp.dynarray.size(rawAttrs) > 0) {
		if (!creek.emit_attr.registerRecordAttrSpec(state, fp.dynarray.slice(rawAttrs), recordId))
			return creek.types.invalidType;
		immutable recDoir = creek.types.ensureDoirType(*state.types, recordId, state.typesBlock, *state.strings);
		if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(rawAttrs), creek.types.AttrTarget.type_, recDoir))
			return creek.types.invalidType;
	}
	return recordId;
}

// bounded: `creek.emit_state.maxEmitDepth`, applying `creek::target::field` attributes after record completion
private bool applyRecordFieldAttributes(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId recordNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, recordNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.memberDeclaration) continue;
		fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) memberAttrs;
		scope(exit) creek.emit_attr.freeRawAttributes(memberAttrs);
		creek.emit_attr.collectAttributes(state, child, memberAttrs, creek.emit_attr.AttrScanMode.declaration, 0);
		immutable specNode = findDirectChild(state, child, rules.specifierQualifierList);
		creek.emit_attr.stripSpecTypeTransformers(state, specNode, memberAttrs);
		if (!applyAttrsToMemberDeclarators(state, recordId, child, fp.dynarray.slice(memberAttrs), depth))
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
		} else if (childRule != rules.specifierQualifierList && childRule != rules.attributeSpecifier && childRule != rules.standaloneTypeDefinition) {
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
private bool populateRecordMember(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, bool isUnion, ecrs.registry.EntityId memberNode, ref BitfieldPackState packState, size_t depth) @trusted {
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
			if (!addOneRecordMember(state, recordId, isUnion, spec, child, packState, depth + 1)) return false;
		} else if (childRule != rules.specifierQualifierList) {
			foreach (inner; parse.cst.childrenOf(*state.store, child)) {
				if (parse.cst.syntaxNodeOf(*state.store, inner).ruleId != rules.memberDeclarator) continue;
				sawDeclarator = true;
				if (!addOneRecordMember(state, recordId, isUnion, spec, inner, packState, depth + 1)) return false;
			}
		}
	}
	if (!sawDeclarator) {
		packState = BitfieldPackState.init;
		return creek.types.addRecordField(*state.types, recordId, "", spec.baseType);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, adding one regular or bitfield struct/union member
private bool addOneRecordMember(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, bool isUnion, ref const DeclSpecResult spec, ecrs.registry.EntityId memberDeclNode, ref BitfieldPackState packState, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable declNode = findDirectChild(state, memberDeclNode, rules.declarator);
	immutable widthNode = findDirectChild(state, memberDeclNode, rules.constantExpression);
	if (widthNode != ecrs.registry.invalidEntity) {
		auto widthVal = evaluateConstantExpr(state, widthNode, depth + 1);
		scope(exit) freeConstantValue(widthVal);
		if (widthVal.kind != ConstantKind.integer || widthVal.signedValue < 0 || widthVal.signedValue > 64)
			return creek.emit_state.failEmit(state, "invalid bitfield width");
		immutable width = cast(uint) widthVal.signedValue;
		if (width == 0) {
			packState = BitfieldPackState.init;
			return true;
		}
		creek.types.TypeId fieldType = spec.baseType;
		fp.string.String fieldName;
		scope(exit) fp.string.free(fieldName);
		if (declNode != ecrs.registry.invalidEntity) {
			auto resolved = resolveDeclarator(state, declNode, spec.baseType, depth + 1, specQualifiers(spec));
			if (!resolved.ok) {
				freeDeclarator(resolved);
				return false;
			}
			fieldType = resolved.fullType;
			fieldName = resolved.name;
			resolved.name = fp.string.String.init;
			freeDeclarator(resolved);
		}
		immutable elemBits = creek.types.scalarBits(creek.types.typeOf(*state.types, fieldType).kind);
		immutable unitBits = (elemBits > 32 || width > 32) ? 64u : 32u;
		immutable unitType = creek.types.builtinType(*state.types, unitBits == 64 ? creek.types.TypeKind.ulong_ : creek.types.TypeKind.uint_);
		if (isUnion || packState.backingIndex == fp.pointer.notFound || packState.storageBits != unitBits || packState.usedBits + width > unitBits) {
			packState.backingIndex = creek.types.addBitfieldStorage(*state.types, recordId, unitType);
			if (packState.backingIndex == fp.pointer.notFound) return false;
			packState.storageBits = unitBits;
			packState.usedBits = 0;
		}
		immutable bitOffset = isUnion ? 0u : packState.usedBits;
		if (!creek.types.addBitfieldMember(*state.types, recordId, fp.string.slice(fieldName), fieldType, packState.backingIndex, bitOffset, width))
			return false;
		if (!isUnion) packState.usedBits += width;
		return true;
	}
	if (declNode == ecrs.registry.invalidEntity) return true;
	if (!isUnion) packState = BitfieldPackState.init;
	auto resolved = resolveDeclarator(state, declNode, spec.baseType, depth + 1, specQualifiers(spec));
	scope(exit) freeDeclarator(resolved);
	if (!resolved.ok) return false;
	return creek.types.addRecordField(*state.types, recordId, fp.string.slice(resolved.name), resolved.fullType);
}

// bounded: `creek.emit_state.maxEmitDepth`, enum definitions
/// Resolves an `enum_specifier` or `enum_definition` CST node into its underlying integer `TypeId`.
///
/// Params:
///   state = Emitter state.
///   node = `enum_specifier` / `enum_definition` CST entity.
///   depth = Recursion depth counter.
///   attrHint = Whether an enclosing attribute-bearing declaration targets this `enum`.
///
/// Returns: Underlying integer `TypeId` (or distinct copy when attributed), or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(resolveEnumSpecifier(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId resolveEnumSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0, EnumAttrHint attrHint = EnumAttrHint.plain) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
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
		if (distinctEnum != creek.types.invalidType) enumType = distinctEnum;
	}

	long nextValue = 0;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule != rules.qualifiedIdentifier && childRule != rules.enumTypeSpecifier)
			collectEnumerators(state, child, underlyingType, nextValue, depth + 1);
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
private void collectEnumerators(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId enumType, ref long nextValue, size_t depth) @trusted {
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
				cast(void) creek.emit_state.registerSymbol(state, entry);
			}
		}
		++nextValue;
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectEnumerators(state, child, enumType, nextValue, depth + 1);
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
			size_t depth = 1;
			++cursor;
			while (cursor < text.length && depth > 0) {
				if (text[cursor] == '[') ++depth;
				else if (text[cursor] == ']') --depth;
				++cursor;
			}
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
			const word = text[start .. cursor];
			if (word == "volatile" || word == "__volatile" || word == "__volatile__")
				pendingQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) pendingQuals | cast(ubyte) creek.types.PointerQualifiers.volatile_);
			else if (word == "_Atomic")
				pendingQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) pendingQuals | cast(ubyte) creek.types.PointerQualifiers.atomic_);
			else if (word == "const" || word == "__const" || word == "__const__")
				pendingQuals = cast(creek.types.PointerQualifiers) (cast(ubyte) pendingQuals | cast(ubyte) creek.types.PointerQualifiers.const_);
		} else {
			++cursor;
		}
	}
	return creek.emit_attr.applyTypeUseAttributes(state, pointerNode, current, 0);
}

private bool isWordStart(char byteChar) @safe {
	return (byteChar >= 'a' && byteChar <= 'z') || (byteChar >= 'A' && byteChar <= 'Z') || byteChar == '_';
}

private bool isWordCont(char byteChar) @safe {
	return isWordStart(byteChar) || (byteChar >= '0' && byteChar <= '9');
}

// bounded: `creek.emit_state.maxEmitDepth`, direct declarator & suffix application
private DeclaratorResult resolveDirectDeclarator(ref creek.emit_state.EmitState state, ecrs.registry.EntityId directNode, creek.types.TypeId outerType, size_t depth, creek.types.PointerQualifiers topQuals) @trusted {
	DeclaratorResult result;
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId groupedInner = ecrs.registry.invalidEntity;
	const(char)[] directName;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) suffixes;
	scope(exit) fp.dynarray.free(suffixes);

	foreach (child; parse.cst.childrenOf(*state.store, directNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.declarator || childRule == rules.abstractDeclarator) {
			groupedInner = child;
		} else if (childRule == rules.qualifiedIdentifier) {
			directName = extractIdentifierText(state, child);
		} else if (childRule == rules.declaratorSuffix || childRule == rules.arrayDeclaratorSuffix || childRule == rules.functionDeclaratorSuffix) {
			if (!fp.dynarray.pushBack(suffixes, child)) return result;
		}
	}

	creek.types.TypeId wrapped = outerType;
	// Apply suffixes from right to left (`int a[2][3]` -> array of 2 arrays of 3 ints).
	for (size_t index = fp.dynarray.size(suffixes); index > 0; --index) {
		wrapped = applyDeclaratorSuffix(state, suffixes[index - 1], wrapped, index == 1 ? &result.parameterNames : null, index == 1 ? &result.paramStages : null, index == 1 ? &result.vlaLengthExpr : null, depth + 1);
		if (wrapped == creek.types.invalidType) {
			freeDeclarator(result);
			return result;
		}
	}
	if (groupedInner != ecrs.registry.invalidEntity) {
		auto inner = resolveDeclarator(state, groupedInner, wrapped, depth + 1, topQuals);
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
	result.ok = true;
	return result;
}

// bounded: `creek.emit_state.maxEmitDepth`, array and function declarator suffixes
private creek.types.TypeId applyDeclaratorSuffix(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, creek.types.TypeId innerType, fp.dynarray.DynamicArray!(fp.string.String)* parameterNames, fp.dynarray.DynamicArray!(creek.types.ParamStage)* paramStagesOut, ecrs.registry.EntityId* vlaLengthOut, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, suffixNode).ruleId;
	if (rule == rules.declaratorSuffix) {
		foreach (child; parse.cst.childrenOf(*state.store, suffixNode)) {
			immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (childRule == rules.arrayDeclaratorSuffix || childRule == rules.functionDeclaratorSuffix)
				return applyDeclaratorSuffix(state, child, innerType, parameterNames, paramStagesOut, vlaLengthOut, depth + 1);
		}
		return innerType;
	}
	if (rule == rules.arrayDeclaratorSuffix) {
		size_t count = 0;
		foreach (child; parse.cst.childrenOf(*state.store, suffixNode)) {
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.assignmentExpression) {
				auto evaluated = evaluateConstantExpr(state, child, depth + 1);
				scope(exit) freeConstantValue(evaluated);
				if (evaluated.kind == ConstantKind.integer && evaluated.signedValue > 0)
					count = cast(size_t) evaluated.signedValue;
				else if (vlaLengthOut !is null)
					*vlaLengthOut = child;
			}
		}
		return creek.types.makeArray(*state.types, innerType, count);
	}
	if (rule == rules.functionDeclaratorSuffix)
		return applyFunctionSuffix(state, suffixNode, innerType, parameterNames, paramStagesOut, depth + 1);
	return innerType;
}

// bounded: `creek.emit_state.maxEmitDepth`, function parameter list resolution
private creek.types.TypeId applyFunctionSuffix(ref creek.emit_state.EmitState state, ecrs.registry.EntityId fnSuffixNode, creek.types.TypeId returnType, fp.dynarray.DynamicArray!(fp.string.String)* parameterNames, fp.dynarray.DynamicArray!(creek.types.ParamStage)* paramStagesOut, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	fp.dynarray.DynamicArray!(creek.types.TypeId) paramTypes;
	scope(exit) fp.dynarray.free(paramTypes);
	fp.dynarray.DynamicArray!(creek.types.ParamStage) stages;
	scope(exit) fp.dynarray.free(stages);
	fp.dynarray.DynamicArray!(fp.string.String) localNames;
	scope(exit) {
		foreach (ref item; fp.dynarray.slice(localNames)) fp.string.free(item);
		fp.dynarray.free(localNames);
	}
	auto variadic = creek.types.VariadicKind.fixed;
	auto namesTarget = parameterNames !is null ? parameterNames : &localNames;

	immutable paramListNode = findDirectChild(state, fnSuffixNode, rules.parameterTypeList);
	if (paramListNode != ecrs.registry.invalidEntity) {
		if (fp.string.contains(cstTrimmedText(state, paramListNode), "..."))
			variadic = creek.types.VariadicKind.variadic;
		if (!collectFunctionParams(state, paramListNode, paramTypes, stages, namesTarget, depth + 1))
			return creek.types.invalidType;
	}
	// C23 `f(void)` is zero parameters.
	if (fp.dynarray.size(paramTypes) == 1 && creek.types.typeOf(*state.types, paramTypes[0]).kind == creek.types.TypeKind.void_) {
		fp.dynarray.clear(paramTypes);
		fp.dynarray.clear(stages);
		foreach (ref item; fp.dynarray.slice(*namesTarget)) fp.string.free(item);
		fp.dynarray.clear(*namesTarget);
	}
	bool hasParameterized = false;
	foreach (stage; fp.dynarray.slice(stages))
		if (stage != creek.types.ParamStage.runtime_) hasParameterized = true;
	if (paramStagesOut !is null) {
		foreach (stage; fp.dynarray.slice(stages))
			if (!fp.dynarray.pushBack(*paramStagesOut, stage)) return creek.types.invalidType;
	}
	if (hasParameterized)
		return creek.types.makeParameterizedFunction(*state.types, returnType, fp.dynarray.slice(paramTypes), fp.dynarray.slice(stages), fp.dynarray.slice(*namesTarget), variadic, creek.types.FunctionStage.dual);
	return creek.types.makeFunction(*state.types, returnType, fp.dynarray.slice(paramTypes), variadic);
}

// bounded: `creek.emit_state.maxEmitDepth`, walking parameter_list
private bool collectFunctionParams(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(creek.types.TypeId) paramTypes, ref fp.dynarray.DynamicArray!(creek.types.ParamStage) paramStages, fp.dynarray.DynamicArray!(fp.string.String)* parameterNames, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.parameterDeclaration) {
		immutable specNode = findDirectChild(state, node, rules.declarationSpecifiers);
		if (specNode == ecrs.registry.invalidEntity) return false;
		immutable spec = resolveDeclSpecifiers(state, specNode, depth + 1);
		if (!spec.ok) return false;
		ecrs.registry.EntityId declNode = findDirectChild(state, node, rules.declarator);
		if (declNode == ecrs.registry.invalidEntity)
			declNode = findDirectChild(state, node, rules.abstractDeclarator);
		creek.types.TypeId paramType = spec.baseType;
		fp.string.String paramName;
		if (declNode != ecrs.registry.invalidEntity) {
			auto resolved = resolveDeclarator(state, declNode, spec.baseType, depth + 1, specQualifiers(spec));
			if (!resolved.ok) {
				freeDeclarator(resolved);
				return false;
			}
			paramType = resolved.fullType;
			paramName = resolved.name;
			resolved.name = fp.string.String.init;
			freeDeclarator(resolved);
		}
		auto stage = creek.types.ParamStage.runtime_;
		immutable paramKind = creek.types.typeOf(*state.types, paramType).kind;
		if (paramKind == creek.types.TypeKind.type_) {
			stage = spec.isAuto ? creek.types.ParamStage.deducedType : creek.types.ParamStage.comptime_;
		} else if (spec.isComptime) {
			stage = creek.types.ParamStage.comptime_;
		} else if (paramKind == creek.types.TypeKind.array) {
			paramType = creek.types.makePointer(*state.types, creek.types.typeOf(*state.types, paramType).inner);
		} else if (paramKind == creek.types.TypeKind.function_ || paramKind == creek.types.TypeKind.vaList) {
			paramType = creek.types.makePointer(*state.types, paramType);
		}
		if (!fp.dynarray.pushBack(paramTypes, paramType) || !fp.dynarray.pushBack(paramStages, stage)) {
			fp.string.free(paramName);
			return false;
		}
		if (parameterNames !is null) {
			if (!fp.dynarray.pushBack(*parameterNames, paramName)) {
				fp.string.free(paramName);
				return false;
			}
		} else {
			fp.string.free(paramName);
		}
		return true;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (!collectFunctionParams(state, child, paramTypes, paramStages, parameterNames, depth + 1)) return false;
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
	++cursor;
	while (cursor < literal.length && literal[cursor] != '"') {
		char decoded = literal[cursor++];
		if (decoded == '\\' && cursor < literal.length)
			decoded = cast(char) decodeEscapeByte(literal, cursor);
		immutable char[1] single = [decoded];
		if (!fp.string.concatenate(output, single[])) return false;
	}
	return true;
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
		result.typeId = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	}
	return result;
}

// bounded: `creek.emit_state.maxEmitDepth`, constant cast folding
private ConstantValue evalConstantCast(ref creek.emit_state.EmitState state, ecrs.registry.EntityId typeNode, ecrs.registry.EntityId exprNode, size_t depth) @trusted {
	ConstantValue result;
	immutable targetType = resolveTypeName(state, typeNode, depth);
	if (targetType == creek.types.invalidType) return result;
	auto inner = evaluateConstantExpr(state, exprNode, depth);
	scope(exit) freeConstantValue(inner);
	if (inner.kind != ConstantKind.integer) return result;
	immutable targetKind = creek.types.typeOf(*state.types, targetType).kind;
	if (targetKind == creek.types.TypeKind.pointer && inner.signedValue == 0) {
		result.kind = ConstantKind.nullPointer;
		result.typeId = targetType;
		return result;
	}
	if (creek.types.isIntegerKind(targetKind)) {
		result.kind = ConstantKind.integer;
		result.signedValue = inner.signedValue;
		result.isUnsigned = !creek.types.isSignedKind(targetKind);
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
	if ((fp.string.startsWith(rawText, "comptime") || fp.string.startsWith(rawText, "_Comptime")) && children.length > 0)
		return evaluateComptimeOrFold(state, children[$ - 1], creek.types.invalidType, depth);
	if (fp.string.startsWith(rawText, "sizeof") || fp.string.startsWith(rawText, "alignof") || fp.string.startsWith(rawText, "_Alignof") || fp.string.startsWith(rawText, "__alignof"))
		return evalConstantSizeof(state, children, !fp.string.startsWith(rawText, "sizeof"), depth);
	if (children.length == 1) return evaluateConstantExpr(state, children[0], depth);
	if (children.length == 2 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == state.grammar.rules.unaryOperator) {
		const opText = cstTrimmedText(state, children[0]);
		auto operand = evaluateConstantExpr(state, children[1], depth);
		if (operand.kind == ConstantKind.integer) {
			if (opText == "-") operand.signedValue = cast(long) (0UL - cast(ulong) operand.signedValue);
			else if (opText == "~") operand.signedValue = ~operand.signedValue;
			else if (opText == "!") {
				operand.signedValue = operand.signedValue == 0 ? 1 : 0;
				operand.isUnsigned = false;
				operand.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
			} else if (opText != "+") {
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
	if (targetType == creek.types.invalidType && children.length > 0)
		targetType = inferExpressionType(state, children[$ - 1], depth + 1);
	if (targetType == creek.types.invalidType) return ConstantValue.init;
	immutable bytes = isAlignof ? creek.types.typeAlignBytes(*state.types, targetType) : creek.types.typeSizeBytes(*state.types, targetType);
	if (bytes == 0) return ConstantValue.init;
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
		|| rule == rules.opShr || rule == rules.opLe || rule == rules.opGe
		|| rule == rules.opLt || rule == rules.opGt || rule == rules.opEq
		|| rule == rules.opNe || rule == rules.opBitAnd || rule == rules.opBitXor
		|| rule == rules.opBitOr || rule == rules.opLogAnd || rule == rules.opLogOr;
}

// bounded: `creek.emit_state.maxEmitDepth`, constant binary folding
private ConstantValue evalConstantBinary(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId leftNode, ecrs.registry.EntityId rightNode, size_t depth) @trusted {
	auto left = evaluateConstantExpr(state, leftNode, depth);
	scope(exit) freeConstantValue(left);
	auto right = evaluateConstantExpr(state, rightNode, depth);
	scope(exit) freeConstantValue(right);
	if (left.kind != ConstantKind.integer || right.kind != ConstantKind.integer)
		return ConstantValue.init;

	const rules = &state.grammar.rules;
	ConstantValue result;
	result.kind = ConstantKind.integer;
	result.typeId = creek.types.usualArithmeticType(*state.types, left.typeId, right.typeId);
	result.isUnsigned = !creek.types.isSignedKind(creek.types.typeOf(*state.types, result.typeId).kind);
	immutable uLeft = cast(ulong) left.signedValue;
	immutable uRight = cast(ulong) right.signedValue;

	if (rule == rules.opAdd) result.signedValue = cast(long) (uLeft + uRight);
	else if (rule == rules.opSub) result.signedValue = cast(long) (uLeft - uRight);
	else if (rule == rules.opMul) result.signedValue = cast(long) (uLeft * uRight);
	else if (rule == rules.opBitAnd) result.signedValue = left.signedValue & right.signedValue;
	else if (rule == rules.opBitOr) result.signedValue = left.signedValue | right.signedValue;
	else if (rule == rules.opBitXor) result.signedValue = left.signedValue ^ right.signedValue;
	else if (rule == rules.opShl) result.signedValue = cast(long) (uLeft << (right.signedValue & 63));
	else if (rule == rules.opShr) result.signedValue = result.isUnsigned ? cast(long) (uLeft >> (right.signedValue & 63)) : (left.signedValue >> (right.signedValue & 63));
	else if (rule == rules.opDiv && right.signedValue != 0) result.signedValue = result.isUnsigned ? cast(long) (uLeft / uRight) : (left.signedValue / right.signedValue);
	else if (rule == rules.opRem && right.signedValue != 0) result.signedValue = result.isUnsigned ? cast(long) (uLeft % uRight) : (left.signedValue % right.signedValue);
	else if (rule == rules.opEq || rule == rules.opNe || rule == rules.opLt || rule == rules.opLe || rule == rules.opGt || rule == rules.opGe || rule == rules.opLogAnd || rule == rules.opLogOr) {
		immutable cmpUnsigned = result.isUnsigned;
		result.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		result.isUnsigned = false;
		bool truth = false;
		if (rule == rules.opEq) truth = uLeft == uRight;
		else if (rule == rules.opNe) truth = uLeft != uRight;
		else if (rule == rules.opLt) truth = cmpUnsigned ? (uLeft < uRight) : (left.signedValue < right.signedValue);
		else if (rule == rules.opLe) truth = cmpUnsigned ? (uLeft <= uRight) : (left.signedValue <= right.signedValue);
		else if (rule == rules.opGt) truth = cmpUnsigned ? (uLeft > uRight) : (left.signedValue > right.signedValue);
		else if (rule == rules.opGe) truth = cmpUnsigned ? (uLeft >= uRight) : (left.signedValue >= right.signedValue);
		else if (rule == rules.opLogAnd) truth = left.signedValue != 0 && right.signedValue != 0;
		else truth = left.signedValue != 0 || right.signedValue != 0;
		result.signedValue = truth ? 1 : 0;
	} else return ConstantValue.init;
	return result;
}

private bool hasAnyScalarSpec(ref const ScalarSpecAccumulator accum) @safe {
	return accum.hasVoid || accum.hasBool || accum.hasChar || accum.hasShort || accum.hasInt
		|| accum.hasSigned || accum.hasUnsigned || accum.hasFloat || accum.hasDouble
		|| accum.hasComplex || accum.hasVaList || accum.hasInt128 || accum.hasTypeKeyword || accum.longCount > 0;
}

private bool canRunDoirComptimeFallback(ref const creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node) @trusted {
	if (state.mode == creek.emit_state.EmitMode.headerModule || state.inParameterizedFn || state.inComptimeExpr)
		return false;
	const rules = &state.grammar.rules;
	if (rule == rules.postfixExpression || rule == rules.blockExpression || rule == rules.ifExpression || rule == rules.loopExpression)
		return true;
	const raw = cstTrimmedText(state, node);
	return fp.string.contains(raw, "(") || fp.string.contains(raw, "{") || fp.string.startsWith(raw, "comptime") || fp.string.startsWith(raw, "_Comptime");
}

// bounded: `creek.emit_state.maxEmitDepth`, folding `comptime if (c) a else b` at constant-eval time
private ConstantValue evalConstantIf(ref creek.emit_state.EmitState state, ecrs.registry.EntityId ifNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, ifNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.branchExpression || rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	if (condNode == ecrs.registry.invalidEntity || thenNode == ecrs.registry.invalidEntity || elseNode == ecrs.registry.invalidEntity)
		return ConstantValue.init;
	auto condVal = evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) freeConstantValue(condVal);
	if (condVal.kind != ConstantKind.integer) return ConstantValue.init;
	return evaluateComptimeOrFold(state, condVal.signedValue != 0 ? thenNode : elseNode, creek.types.invalidType, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving `typeof(...)` and `typeof_unqual(...)`
private bool resolveTypeofSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref DeclSpecResult result, ref ScalarSpecAccumulator accum, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable isUnqual = fp.string.startsWith(cstTrimmedText(state, node), "typeof_unqual");
	creek.types.TypeId inferred = creek.types.invalidType;
	bool fromVolatile = false;
	bool fromAtomic = false;

	immutable typeNode = findDirectChild(state, node, rules.typeName);
	if (typeNode != ecrs.registry.invalidEntity) {
		const rawInner = cstTrimmedText(state, typeNode);
		const sym = creek.emit_state.lookupSymbol(state, rawInner);
		if (creek.emit_state.lookupTypedef(state, rawInner) == creek.types.invalidType && sym !is null) {
			inferred = sym.typeId;
			fromVolatile = sym.isVolatile;
			fromAtomic = sym.isAtomic;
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
				fromVolatile = innerSpec.isVolatile;
				fromAtomic = innerSpec.isAtomic;
			} else {
				immutable savedRoot = state.cstRoot;
				auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, rawInner, creek.syntax.grammar.GrammarEntry.standaloneExpression);
				if (reparsed.ok) {
					state.cstRoot = reparsed.root;
					inferred = inferExpressionType(state, reparsed.root, depth + 1);
					state.cstRoot = savedRoot;
				}
			}
		}
	} else {
		immutable exprNode = findDirectChild(state, node, rules.expression);
		inferred = inferExpressionType(state, exprNode, depth + 1);
		const rawExpr = cstTrimmedText(state, exprNode);
		const sym = creek.emit_state.lookupSymbol(state, rawExpr);
		if (sym !is null) {
			fromVolatile = sym.isVolatile;
			fromAtomic = sym.isAtomic;
		}
	}
	if (inferred == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "cannot resolve operand of `typeof`");
	accum.explicitType = inferred;
	if (isUnqual) {
		result.isConst = false;
		result.isVolatile = false;
		result.isAtomic = false;
	} else {
		if (fromVolatile) result.isVolatile = true;
		if (fromAtomic) result.isAtomic = true;
	}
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

// bounded: `creek.emit_state.maxEmitDepth`, ternary expression type inference
private creek.types.TypeId inferTernaryType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId thenNode, ecrs.registry.EntityId elseNode, size_t depth) {
	immutable thenType = decayType(*state.types, inferExpressionType(state, thenNode, depth));
	immutable elseType = decayType(*state.types, inferExpressionType(state, elseNode, depth));
	if (thenType == creek.types.invalidType) return elseType;
	if (elseType == creek.types.invalidType) return thenType;
	if (creek.types.typeOf(*state.types, thenType).kind == creek.types.TypeKind.pointer) return thenType;
	if (creek.types.typeOf(*state.types, elseType).kind == creek.types.TypeKind.pointer) return elseType;
	return creek.types.usualArithmeticType(*state.types, thenType, elseType);
}

// bounded: `creek.emit_state.maxEmitDepth`, binary expression type inference
private creek.types.TypeId inferBinaryType(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId leftNode, ecrs.registry.EntityId rightNode, size_t depth) {
	const rules = &state.grammar.rules;
	if (rule == rules.opEq || rule == rules.opNe || rule == rules.opLt || rule == rules.opLe || rule == rules.opGt || rule == rules.opGe || rule == rules.opLogAnd || rule == rules.opLogOr)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable leftType = decayType(*state.types, inferExpressionType(state, leftNode, depth));
	immutable rightType = decayType(*state.types, inferExpressionType(state, rightNode, depth));
	if (leftType == creek.types.invalidType || rightType == creek.types.invalidType) return creek.types.invalidType;
	if (creek.types.typeOf(*state.types, leftType).kind == creek.types.TypeKind.typeParam) return leftType;
	if (creek.types.typeOf(*state.types, rightType).kind == creek.types.TypeKind.typeParam) return rightType;
	immutable leftIsPtr = creek.types.typeOf(*state.types, leftType).kind == creek.types.TypeKind.pointer;
	immutable rightIsPtr = creek.types.typeOf(*state.types, rightType).kind == creek.types.TypeKind.pointer;
	if (leftIsPtr && rightIsPtr && rule == rules.opSub)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
	if (leftIsPtr) return leftType;
	if (rightIsPtr) return rightType;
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

// bounded: `creek.emit_state.maxEmitDepth`, unary expression type inference
private creek.types.TypeId inferUnaryType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	const rawText = cstTrimmedText(state, node);
	if (fp.string.startsWith(rawText, "__extension__") && children.length > 0)
		return inferExpressionType(state, children[$ - 1], depth);
	if ((fp.string.startsWith(rawText, "comptime") || fp.string.startsWith(rawText, "_Comptime")) && children.length > 0)
		return inferExpressionType(state, children[$ - 1], depth);
	if (fp.string.startsWith(rawText, "sizeof") || fp.string.startsWith(rawText, "alignof") || fp.string.startsWith(rawText, "_Alignof") || fp.string.startsWith(rawText, "__alignof"))
		return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	if ((fp.string.startsWith(rawText, "++") || fp.string.startsWith(rawText, "--")) && children.length > 0)
		return inferExpressionType(state, children[$ - 1], depth);
	if (children.length == 2 && parse.cst.syntaxNodeOf(*state.store, children[0]).ruleId == state.grammar.rules.unaryOperator) {
		const opText = cstTrimmedText(state, children[0]);
		immutable innerType = inferExpressionType(state, children[1], depth);
		if (innerType == creek.types.invalidType) return creek.types.invalidType;
		if (opText == "&") return creek.types.makePointer(*state.types, innerType);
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

// bounded: `creek.emit_state.maxEmitDepth`, postfix chain type inference
private creek.types.TypeId inferPostfixType(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, size_t depth) @trusted {
	if (children.length == 0) return creek.types.invalidType;
	size_t index = 1;
	creek.types.TypeId current = creek.types.invalidType;
	if (children.length >= 2 && cstTrimmedText(state, children[1]).length > 0 && cstTrimmedText(state, children[1])[0] == '(') {
		const callName = cstTrimmedText(state, children[0]);
		if (callName == "creek::loop_size" || callName == "::creek::loop_size")
			return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		if (callName == "creek::free_loop_result" || callName == "::creek::free_loop_result"
			|| callName == "creek::expect" || callName == "::creek::expect"
			|| callName == "creek::expect_equal" || callName == "::creek::expect_equal")
			return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
		current = creek.emit_interop.tryInferDoirPassthroughCallType(state, children[0], children[1], depth + 1);
		if (current != creek.types.invalidType) index = 2;
	}
	if (index == 1) {
		current = inferExpressionType(state, children[0], depth);
		if (current == creek.types.invalidType) return creek.types.invalidType;
	}
	while (index < children.length) {
		immutable suffix = children[index];
		const text = cstTrimmedText(state, suffix);
		if (text.length == 0) { ++index; continue; }
		if (text[0] == '(') {
			if (creek.types.typeOf(*state.types, current).kind == creek.types.TypeKind.pointer)
				current = creek.types.typeOf(*state.types, current).inner;
			if (creek.types.typeOf(*state.types, current).kind != creek.types.TypeKind.function_)
				return creek.types.invalidType;
			if (creek.types.isParameterizedFunction(*state.types, current))
				current = creek.emit_comptime.inferParameterizedCallType(state, current, suffix, depth + 1);
			else
				current = creek.types.typeOf(*state.types, current).inner;
			++index;
		} else if (text[0] == '[') {
			current = decayType(*state.types, current);
			if (creek.types.typeOf(*state.types, current).kind != creek.types.TypeKind.pointer)
				return creek.types.invalidType;
			current = creek.types.typeOf(*state.types, current).inner;
			++index;
		} else if (text[0] == '.' || fp.string.startsWith(text, "->")) {
			if (index + 1 < children.length && cstTrimmedText(state, children[index + 1]).length > 0 && cstTrimmedText(state, children[index + 1])[0] == '(') {
				immutable accessKind = text[0] == '-' ? creek.emit_ns.MemberAccessKind.arrow : creek.emit_ns.MemberAccessKind.dot;
				immutable ufcsType = creek.emit_ns.tryInferUfcsCallType(state, current, suffix, children[index + 1], accessKind, depth + 1);
				if (ufcsType != creek.types.invalidType) {
					current = ufcsType;
					index += 2;
					continue;
				}
			}
			creek.types.TypeId recId = current;
			if (text[0] == '-') {
				recId = decayType(*state.types, recId);
				if (creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.pointer) return creek.types.invalidType;
				recId = creek.types.typeOf(*state.types, recId).inner;
			}
			immutable identNode = findDirectChild(state, suffix, state.grammar.rules.identifier);
			immutable fieldIndex = creek.types.findField(*state.types, recId, extractIdentifierText(state, identNode));
			if (fieldIndex == fp.pointer.notFound) return creek.types.invalidType;
			current = creek.types.typeOf(*state.types, recId).fields[fieldIndex].fieldType;
			++index;
		} else {
			++index;
		}
	}
	return current;
}

private bool isControlTypeRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.blockExpression || rule == rules.ifExpression || rule == rules.selectionStatement
		|| rule == rules.loopExpression || rule == rules.iterationStatement
		|| rule == rules.labeledExpression || rule == rules.labeledItem;
}

// bounded: `creek.emit_state.maxEmitDepth`, dispatching Creek control-flow expression type inference
private creek.types.TypeId inferControlExprType(ref creek.emit_state.EmitState state, parse.grammar.RuleId rule, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (rule == rules.blockExpression) return inferBlockExprType(state, node, null, depth);
	if (rule == rules.ifExpression || rule == rules.selectionStatement) return inferIfExprType(state, node, depth);
	if (rule == rules.labeledExpression) return inferLabeledExprType(state, node, depth);
	if (rule == rules.labeledItem) return inferLabeledItemType(state, node, depth);
	return inferLoopExprType(state, node, null, depth);
}

private bool isValueProducingBlockItem(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, itemNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.comptimeStatement) {
			foreach (sub; parse.cst.childrenOf(*state.store, child)) {
				immutable subRule = parse.cst.syntaxNodeOf(*state.store, sub).ruleId;
				if (subRule == rules.blockExpression) return true;
				if (subRule == rules.selectionStatement && fp.string.startsWith(cstTrimmedText(state, sub), "if")) return true;
			}
		}
		if (rule == rules.unlabeledStatement)
			return isValueProducingUnlabeledStmt(state, child);
		if (rule == rules.labeledItem) {
			foreach (sub; parse.cst.childrenOf(*state.store, child)) {
				if (parse.cst.syntaxNodeOf(*state.store, sub).ruleId == rules.unlabeledStatement)
					return isValueProducingUnlabeledStmt(state, sub);
			}
		}
	}
	return false;
}

private bool isValueProducingUnlabeledStmt(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId stmtNode) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, stmtNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockExpression || rule == rules.iterationStatement) return true;
		if (rule == rules.selectionStatement)
			return fp.string.startsWith(cstTrimmedText(state, child), "if");
		if (rule != rules.attributeSpecifier && rule != rules.jumpStatement && rule != rules.expressionStatement) {
			foreach (inner; parse.cst.childrenOf(*state.store, child)) {
				immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
				if (innerRule == rules.blockExpression || innerRule == rules.iterationStatement) return true;
				if (innerRule == rules.selectionStatement)
					return fp.string.startsWith(cstTrimmedText(state, inner), "if");
			}
		}
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, registering local declaration types in a speculative scope for type inference
private void registerSpeculativeDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable declNode = parse.cst.syntaxNodeOf(*state.store, itemNode).ruleId == rules.declaration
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
	if (rule == rules.deferStatement) return;
	if (rule == rules.jumpStatement) {
		recordTargetedJump(state, node, labelName, mode, analysis, depth + 1);
		return;
	}
	if (rule == rules.iterationStatement || rule == rules.loopExpression || (rule == rules.selectionStatement && fp.string.startsWith(cstTrimmedText(state, node), "switch"))) {
		if (labelName.length == 0) return;
		foreach (child; parse.cst.childrenOf(*state.store, node))
			scanControlJumpsLabeledOnly(state, child, labelName, mode, analysis, depth + 1);
		return;
	}
	if (rule == rules.labeledItem) {
		immutable lblNode = findDirectChild(state, node, rules.label);
		immutable lblIdent = lblNode != ecrs.registry.invalidEntity ? findDirectChild(state, lblNode, rules.identifier) : ecrs.registry.invalidEntity;
		if (lblIdent != ecrs.registry.invalidEntity && labelName.length > 0 && extractIdentifierText(state, lblIdent) == labelName)
			return;
	}
	if (rule == rules.labeledExpression) {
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
	if (rule == rules.jumpStatement) {
		const(char)[] jumpLabel;
		ecrs.registry.EntityId jumpExpr = ecrs.registry.invalidEntity;
		extractJumpLabelAndExpr(state, node, jumpLabel, jumpExpr);
		if (jumpLabel == labelName)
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
	const isBreak = fp.string.startsWith(raw, "break");
	const isContinue = fp.string.startsWith(raw, "continue");
	if (!isBreak && !isContinue) return;
	if (mode == ControlAnalysisMode.blockBody && isContinue) return;

	const(char)[] jumpLabel;
	ecrs.registry.EntityId jumpExpr = ecrs.registry.invalidEntity;
	extractJumpLabelAndExpr(state, jumpNode, jumpLabel, jumpExpr);
	if (jumpLabel.length > 0 && jumpLabel != labelName) return;
	if (mode == ControlAnalysisMode.blockBody && jumpLabel.length == 0 && jumpExpr == ecrs.registry.invalidEntity)
		return;

	if (isBreak) {
		if (jumpExpr != ecrs.registry.invalidEntity) {
			analysis.hasValueBreak = true;
			immutable exprType = decayType(*state.types, inferExpressionType(state, jumpExpr, depth + 1));
			if (exprType != creek.types.invalidType)
				analysis.breakType = unifyBranchTypes(*state.types, analysis.breakType, exprType);
		} else {
			analysis.hasBareBreak = true;
		}
	} else if (jumpExpr != ecrs.registry.invalidEntity) {
		analysis.hasValueContinue = true;
		immutable exprType = decayType(*state.types, inferExpressionType(state, jumpExpr, depth + 1));
		if (exprType != creek.types.invalidType)
			analysis.continueType = unifyBranchTypes(*state.types, analysis.continueType, exprType);
	} else {
		analysis.hasBareContinue = true;
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, block expression type inference
private creek.types.TypeId inferBlockExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, const(char)[] labelName, size_t depth) @trusted {
	immutable info = analyzeControlBody(state, blockNode, labelName, ControlAnalysisMode.blockBody, depth);
	creek.types.TypeId unified = creek.types.invalidType;
	if (info.hasTailValue) unified = unifyBranchTypes(*state.types, unified, info.tailType);
	if (info.hasValueBreak) unified = unifyBranchTypes(*state.types, unified, info.breakType);
	return unified != creek.types.invalidType ? unified : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

// bounded: `creek.emit_state.maxEmitDepth`, `if` expression type inference
private creek.types.TypeId inferIfExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (fp.string.startsWith(cstTrimmedText(state, node), "switch"))
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.branchExpression || rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	if (thenNode == ecrs.registry.invalidEntity || elseNode == ecrs.registry.invalidEntity)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable thenType = inferBranchValueType(state, thenNode, depth + 1);
	immutable elseType = inferBranchValueType(state, elseNode, depth + 1);
	if (thenType == creek.types.invalidType && elseType == creek.types.invalidType)
		return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	return unifyBranchTypes(*state.types, thenType, elseType);
}

// bounded: `creek.emit_state.maxEmitDepth`, inferring one `if`/`else` branch type (returns `invalidType` for diverging branches)
private creek.types.TypeId inferBranchValueType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId branchNode, size_t depth) @trusted {
	if (branchNode == ecrs.registry.invalidEntity) return creek.types.invalidType;
	immutable unwrapped = unwrapControlStatement(state, branchNode);
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId;
	if (rule == rules.jumpStatement) return creek.types.invalidType;
	if (rule == rules.blockExpression) {
		if (blockAlwaysDiverges(state, unwrapped)) return creek.types.invalidType;
		return inferBlockExprType(state, unwrapped, null, depth + 1);
	}
	return inferExpressionType(state, unwrapped, depth + 1);
}

private bool blockAlwaysDiverges(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId lastItem = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.tailExpression) return false;
		if (rule == rules.blockItem) lastItem = child;
	}
	if (lastItem == ecrs.registry.invalidEntity) return false;
	foreach (child; parse.cst.childrenOf(*state.store, lastItem)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.unlabeledStatement) {
			if (findDirectChild(state, child, rules.jumpStatement) != ecrs.registry.invalidEntity)
				return true;
		}
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, loop expression type inference
private creek.types.TypeId inferLoopExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId loopNode, const(char)[] labelName, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);

	const rules = &state.grammar.rules;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, loopNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.forHeader) {
			immutable initNode = findDirectChild(state, child, rules.forInit);
			if (initNode != ecrs.registry.invalidEntity)
				registerSpeculativeDecl(state, initNode, depth + 1);
		} else if (rule == rules.blockExpression || rule == rules.statement || rule == rules.branchExpression) {
			if (bodyNode == ecrs.registry.invalidEntity) bodyNode = child;
			else elseNode = child;
		}
	}
	immutable info = analyzeControlBody(state, bodyNode, labelName, ControlAnalysisMode.loopBody, depth + 1);
	immutable elseType = elseNode != ecrs.registry.invalidEntity
		? inferBranchValueType(state, elseNode, depth + 1)
		: creek.types.invalidType;
	immutable hasValueElse = elseType != creek.types.invalidType && creek.types.typeOf(*state.types, elseType).kind != creek.types.TypeKind.void_;
	if (info.hasValueBreak || hasValueElse) {
		immutable result = unifyBranchTypes(*state.types, info.breakType, hasValueElse ? elseType : creek.types.invalidType);
		return result != creek.types.invalidType ? result : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	}
	if (info.hasTailValue || info.hasValueContinue) {
		immutable elemType = unifyBranchTypes(*state.types, info.tailType, info.continueType);
		return elemType != creek.types.invalidType
			? creek.types.makePointer(*state.types, elemType)
			: creek.types.invalidType;
	}
	return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
}

// bounded: `creek.emit_state.maxEmitDepth`, labeled expression (`blk: { ... }` / `outer: for (...)`) type inference
private creek.types.TypeId inferLabeledExprType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const labelName = extractLabeledExprName(state, node);
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockExpression) return inferBlockExprType(state, child, labelName, depth + 1);
		if (rule == rules.loopExpression) return inferLoopExprType(state, child, labelName, depth + 1);
	}
	return creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, labeled block item (`outer: for (...)` / `blk: { ... }`) type inference
private creek.types.TypeId inferLabeledItemType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const(char)[] labelName;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.label) {
			immutable identNode = findDirectChild(state, child, rules.identifier);
			if (identNode != ecrs.registry.invalidEntity)
				labelName = extractIdentifierText(state, identNode);
		} else if (rule == rules.unlabeledStatement) {
			immutable inner = unwrapControlStatement(state, child);
			immutable innerRule = parse.cst.syntaxNodeOf(*state.store, inner).ruleId;
			if (innerRule == rules.blockExpression) return inferBlockExprType(state, inner, labelName, depth + 1);
			if (innerRule == rules.iterationStatement) return inferLoopExprType(state, inner, labelName, depth + 1);
			if (innerRule == rules.selectionStatement) return inferIfExprType(state, inner, depth + 1);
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
