/// Extensible custom attributes (`CK-Attr`): `[[creek::attribute(targets, policy)]]`, data/marker structs, active `comptime void` hooks, `comptime type` type-use transformers, `[[creek::ecrs(...)]]`, C23 standard attributes, and GNU `__attribute__` normalization.
module creek.emit_attr;

static import creek.driver;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_ns;
static import creek.emit_state;
static import creek.emit_types;
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Normalized C23 `[[...]]` or GNU `__attribute__((...))` attribute parsed from a CST attachment site (`CK-Attr`).
/// Release slices with `scope(exit) freeRawAttributes(list)`.
struct RawAttribute {
	fp.string.String token; /// Normalized attribute token (e.g. `"nodiscard"`, `"my::range"`, `"gnu::packed"`); owned.
	fp.string.String argsText; /// Trimmed argument text inside `(...)`, empty if no arguments; owned.
	bool hasArgs = false; /// True when an argument clause `(...)` was present.
	bool isGnu = false; /// True when normalized from legacy GNU `__attribute__((...))`.
}

/// Collection policy for `collectAttributes`.
enum AttrScanMode : ubyte {
	declaration, /// Scans direct `attribute_specifier*` and `declaration_specifiers` / `specifier_qualifier_list`, stopping at bodies/declarators.
	directOnly, /// Scans only direct `attribute_specifier_seq` / `attribute_specifier` children of `node`.
}


// --- public API: collection & layout hints -----------------------------------

/// Releases all owned strings inside `attributes`.
///
/// Params:
///   attributes = Dynamic array of `RawAttribute` entries to free.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// fp.dynarray.DynamicArray!RawAttribute list;
/// freeRawAttributes(list);
/// assert(fp.dynarray.size(list) == 0);
/// ---
void freeRawAttributes(ref fp.dynarray.DynamicArray!RawAttribute attributes) {
	foreach (ref item; fp.dynarray.slice(attributes)) {
		fp.string.free(item.token);
		fp.string.free(item.argsText);
	}
	fp.dynarray.free(attributes);
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting C23 and GNU attributes appertaining to a CST node
/// Collects normalized `RawAttribute` entries appertaining to `node` according to `scanMode`.
///
/// Params:
///   state = Emitter state.
///   node = CST entity carrying attributes.
///   output = Receives normalized `RawAttribute` entries (caller releases with `freeRawAttributes`).
///   scanMode = Whether to descend into `declaration_specifiers` or inspect only direct attribute children.
///   depth = Recursion depth counter.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// fp.dynarray.DynamicArray!RawAttribute list;
/// scope(exit) freeRawAttributes(list);
/// collectAttributes(state, ecrs.registry.invalidEntity, list);
/// assert(fp.dynarray.size(list) == 0);
/// ---
void collectAttributes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!RawAttribute output, AttrScanMode scanMode = AttrScanMode.declaration, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.attribute) {
			appendC23Attribute(state, child, output);
		} else if (childRule == rules.gnuAttributeSpecifier) {
			appendGnuAttributes(state, child, output);
		} else if (childRule == rules.attributeSpecifier) {
			collectFromAttributeSpecifier(state, child, output, depth + 1);
		} else if (shouldRecurseAttrWrapper(state, childRule, scanMode)) {
			collectAttributes(state, child, output, scanMode, depth + 1);
		}
	}
}

/// Removes any `type_use` transformer attributes that originated inside `declaration_specifiers` so entity attribute lowering does not re-process them (`CK-Attr`).
///
/// Params:
///   state = Emitter state.
///   specNode = `declaration_specifiers` or `specifier_qualifier_list` CST entity.
///   rawAttrs = Collected declaration attributes to filter in place.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// fp.dynarray.DynamicArray!RawAttribute list;
/// stripSpecTypeTransformers(state, ecrs.registry.invalidEntity, list);
/// assert(fp.dynarray.size(list) == 0);
/// ---
void stripSpecTypeTransformers(ref creek.emit_state.EmitState state, ecrs.registry.EntityId specNode, ref fp.dynarray.DynamicArray!RawAttribute rawAttrs) @trusted {
	if (specNode == ecrs.registry.invalidEntity || fp.dynarray.size(rawAttrs) == 0) return;
	fp.dynarray.DynamicArray!RawAttribute specDirect;
	scope(exit) freeRawAttributes(specDirect);
	collectAttributes(state, specNode, specDirect, AttrScanMode.declaration, 0);
	foreach (ref specAttr; fp.dynarray.slice(specDirect)) {
		const token = fp.string.slice(specAttr.token);
		if (!isTypeTransformerAttr(state, token)) continue;
		for (size_t index = 0; index < fp.dynarray.size(rawAttrs); ++index) {
			if (fp.string.slice(rawAttrs[index].token) == token && fp.string.slice(rawAttrs[index].argsText) == fp.string.slice(specAttr.argsText)) {
				fp.string.free(rawAttrs[index].token);
				fp.string.free(rawAttrs[index].argsText);
				fp.dynarray.removeAt(rawAttrs, index);
				break;
			}
		}
	}
}

/// Eager layout hints extracted from `[[gnu::packed]]` and `[[gnu::aligned(N)]]`.
struct LayoutHints {
	size_t alignBytes = 0; /// Maximum requested alignment in bytes, or `0` if unspecified.
	bool isPacked = false; /// True when `[[gnu::packed]]` / `__attribute__((packed))` was present.
}

/// Scans `rawAttrs` for eager layout hints (`[[gnu::packed]]` and `[[gnu::aligned(N)]]`).
///
/// Params:
///   state = Emitter state used to fold alignment expressions.
///   rawAttrs = Normalized attributes on a record or variable declaration.
///
/// Returns: Extracted `LayoutHints` containing alignment and packed flags.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// immutable hints = extractLayoutHints(state, null);
/// assert(hints.alignBytes == 0);
/// assert(!hints.isPacked);
/// ---
LayoutHints extractLayoutHints(ref creek.emit_state.EmitState state, const(RawAttribute)[] rawAttrs) {
	LayoutHints hints;
	foreach (ref item; rawAttrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		if (token == "gnu::packed") {
			hints.isPacked = true;
		} else if (token == "gnu::aligned") {
			immutable requested = evaluateAlignedBytes(state, fp.string.slice(item.argsText), item.hasArgs);
			if (requested > hints.alignBytes) hints.alignBytes = requested;
		}
	}
	return hints;
}


// --- public API: `[[creek::attribute(...)]]` declaration registration --------

/// Validates and registers `[[creek::attribute(targets, policy)]]` on record type `recordId` (`CK-Attr` Form A).
/// Stamps `creek.attr.spec` onto `recordId`'s DOIR type entity in ECRS.
///
/// Params:
///   state = Emitter state.
///   rawAttrs = Normalized attributes on the record declaration.
///   recordId = Completed `TypeKind.record` type id.
///
/// Returns: True on success (including when `creek::attribute` is absent), or false on validation error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(registerRecordAttrSpec(state, null, creek.types.invalidType));
/// ---
bool registerRecordAttrSpec(ref creek.emit_state.EmitState state, const(RawAttribute)[] rawAttrs, creek.types.TypeId recordId) {
	size_t attrIndex = findCreekAttributeDecl(rawAttrs);
	if (attrIndex == fp.pointer.notFound) return true;
	if (recordId == creek.types.invalidType || creek.types.typeOf(*state.types, recordId).kind != creek.types.TypeKind.record
		|| creek.types.typeOf(*state.types, recordId).recordKind != creek.types.RecordKind.struct_)
		return creek.emit_state.failEmit(state, "`[[creek::attribute]]` on a type requires a `struct` definition");

	immutable parsed = parseAttributeSpecArgs(state, fp.string.slice(rawAttrs[attrIndex].argsText), rawAttrs[attrIndex].hasArgs);
	if (!parsed.ok) return false;
	if ((parsed.targets & cast(uint) creek.types.AttrTarget.typeUse) != 0)
		return creek.emit_state.failEmit(state, "data/marker `struct` attribute cannot target `creek::target::type_use`");
	if (parsed.policy == creek.types.AttrPolicy.repeatable)
		return creek.emit_state.failEmit(state, "data/marker `struct` attribute cannot use `creek::attribute_policy::repeatable`");

	immutable spec = creek.types.AttrSpecInfo(creek.types.AttrDeclKind.dataMarker, parsed.targets, parsed.policy);
	creek.types.setTypeAttrSpec(*state.types, recordId, spec);
	immutable recDoir = creek.types.ensureDoirType(*state.types, recordId, state.typesBlock, *state.strings);
	if (recDoir == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory materializing attribute struct type");
	return emitCreekAttrSpecComponent(state, recDoir, spec);
}

/// Validates and registers `[[creek::attribute(targets, policy)]]` on function symbol `sym` (`CK-Attr` Form B active hook or Form C type transformer).
///
/// Params:
///   state = Emitter state.
///   rawAttrs = Normalized attributes on the function definition.
///   sym = Registered `SymbolEntry` (`functionDecl` or `typeConstructor`).
///   fnDoirId = Interned DOIR function identifier (`unnamed` for `typeConstructor`).
///
/// Returns: True on success (including when `creek::attribute` is absent), or false on validation error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry sym;
/// assert(registerFunctionAttrSpec(state, null, sym, doir.core.strings.unnamed));
/// ---
bool registerFunctionAttrSpec(ref creek.emit_state.EmitState state, const(RawAttribute)[] rawAttrs, ref creek.emit_state.SymbolEntry sym, doir.core.strings.StringId fnDoirId) {
	size_t attrIndex = findCreekAttributeDecl(rawAttrs);
	if (attrIndex == fp.pointer.notFound) return true;

	immutable parsed = parseAttributeSpecArgs(state, fp.string.slice(rawAttrs[attrIndex].argsText), rawAttrs[attrIndex].hasArgs);
	if (!parsed.ok) return false;

	if (sym.kind == creek.emit_state.SymbolKind.typeConstructor) {
		if (parsed.targets != cast(uint) creek.types.AttrTarget.typeUse)
			return creek.emit_state.failEmit(state, "`constexpr type` attribute transformer must target exclusively `creek::target::type_use`");
		sym.attrSpec = creek.types.AttrSpecInfo(creek.types.AttrDeclKind.typeTransformer, parsed.targets, parsed.policy);
		return true;
	}
	if (!validateActiveHookSignature(state, sym.typeId)) return false;
	if ((parsed.targets & cast(uint) creek.types.AttrTarget.typeUse) != 0)
		return creek.emit_state.failEmit(state, "active `constexpr void` attribute hook cannot target `creek::target::type_use`");

	immutable spec = creek.types.AttrSpecInfo(creek.types.AttrDeclKind.activeHook, parsed.targets, parsed.policy);
	sym.attrSpec = spec;
	if (fnDoirId != doir.core.strings.unnamed)
		return emitCreekAttrSpecComponent(state, fnDoirId, spec);
	return true;
}


// --- public API: entity & type-use attribute application ---------------------

/// Target placement mode for `applyEntityAttributes`.
enum AttrTargetForm : ubyte {
	declarationRef, /// `targetRef` names a DOIR declaration or type (passes directly to `std.attributes.*`).
	entityValue, /// `targetRef` already holds a `std.meta.entity` value (passes to `std.meta.attributes.*`).
}

/// Statement placement kind for `applyEntityAttributes` (used to validate `[[fallthrough]];`).
enum AttrStatementForm : ubyte {
	regular, /// Non-empty statement or non-statement entity.
	nullStatement, /// Empty `;` null statement (`[[fallthrough]];`).
}

/// Filter mode for `applyTypeUseAttributes`.
enum TypeUseAttrMode : ubyte {
	strict, /// Every user attribute directly on the node must be a `type_use` transformer.
	specOnly, /// Scanning `declaration_specifiers` where entity attributes also appear; ignore non-transformers.
}

/// Validates and lowers all attributes in `rawAttrs` onto an entity target (`CK-Attr`).
///
/// Params:
///   state = Emitter state.
///   rawAttrs = Normalized attributes appertaining to the target entity.
///   targetKind = Attachment target category (`AttrTarget`).
///   targetRef = Interned DOIR name of the target entity or `std.meta.entity` value.
///   targetForm = Whether `targetRef` is a declaration/type name or an already-evaluated `std.meta.entity`.
///   stmtForm = Whether `targetKind == AttrTarget.statement` is an empty `;` null statement.
///
/// Returns: True on success, or false on attribute resolution, target, policy, or argument error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(applyEntityAttributes(state, null, creek.types.AttrTarget.function_, doir.core.strings.unnamed));
/// ---
bool applyEntityAttributes(ref creek.emit_state.EmitState state, const(RawAttribute)[] rawAttrs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm = AttrTargetForm.declarationRef, AttrStatementForm stmtForm = AttrStatementForm.regular) @trusted {
	if (rawAttrs.length == 0) return true;
	fp.dynarray.DynamicArray!AppliedAttrKey applied;
	scope(exit) fp.dynarray.free(applied);
	immutable isNullStmt = stmtForm == AttrStatementForm.nullStatement;
	foreach (ref item; rawAttrs) {
		if (!applyOneEntityAttribute(state, item, targetKind, targetRef, targetForm, isNullStmt, applied))
			return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, applying `[[creek::attribute(creek::target::type_use)]]` transformers to a declarator type
/// Applies any `type_use` transformer attributes directly attached to `attrHolderNode` onto `baseType` (`CK-Attr` Form C).
/// When `mode` is `TypeUseAttrMode.specOnly` (used inside `declaration_specifiers`), non-transformer declaration attributes are left untouched for the enclosing declaration.
///
/// Params:
///   state = Emitter state.
///   attrHolderNode = CST node (`pointer`, `direct_declarator`, `declaration_specifiers`, `specifier_qualifier_list`) carrying attributes.
///   baseType = Input canonical `TypeId`.
///   depth = Recursion depth counter.
///   mode = Strictness mode (`strict` on declarator/pointer sites, `specOnly` on declaration specifiers).
///
/// Returns: Transformed canonical `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(applyTypeUseAttributes(state, ecrs.registry.invalidEntity, creek.types.invalidType) == creek.types.invalidType);
/// ---
creek.types.TypeId applyTypeUseAttributes(ref creek.emit_state.EmitState state, ecrs.registry.EntityId attrHolderNode, creek.types.TypeId baseType, size_t depth = 0, TypeUseAttrMode mode = TypeUseAttrMode.strict) @trusted {
	if (attrHolderNode == ecrs.registry.invalidEntity || baseType == creek.types.invalidType || depth >= creek.emit_state.maxEmitDepth)
		return baseType;
	fp.dynarray.DynamicArray!RawAttribute rawAttrs;
	scope(exit) freeRawAttributes(rawAttrs);
	immutable scanMode = mode == TypeUseAttrMode.specOnly ? AttrScanMode.declaration : AttrScanMode.directOnly;
	collectAttributes(state, attrHolderNode, rawAttrs, scanMode, 0);
	if (fp.dynarray.size(rawAttrs) == 0) return baseType;

	creek.types.TypeId current = baseType;
	foreach (ref item; fp.dynarray.slice(rawAttrs)) {
		if (mode == TypeUseAttrMode.specOnly && !isTypeTransformerAttr(state, fp.string.slice(item.token)))
			continue;
		current = applyOneTypeUseAttribute(state, item, current, depth + 1);
		if (current == creek.types.invalidType) return creek.types.invalidType;
	}
	return current;
}

/// Returns true if `rawToken` currently resolves in `state` to a `type_use` transformer attribute (`AttrDeclKind.typeTransformer`).
///
/// Params:
///   state = Emitter state.
///   rawToken = Normalized attribute token (e.g. `"my::nonnull"`).
///
/// Returns: True when `rawToken` names an `AttrDeclKind.typeTransformer`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!isTypeTransformerAttr(state, "nodiscard"));
/// ---
bool isTypeTransformerAttr(ref creek.emit_state.EmitState state, const(char)[] rawToken) {
	if (state.grammar is null || state.types is null) return false;
	const cleanTok = stripLeadingColons(rawToken);
	fp.string.String builtinLeaf;
	scope(exit) fp.string.free(builtinLeaf);
	if (creek.emit_cxx.normalizeBuiltinCreekAttr(state, cleanTok, builtinLeaf)) {
		const leaf = fp.string.slice(builtinLeaf);
		return leaf == "cxx::reference" || leaf == "cxx::rvalue_reference";
	}
	if (cleanTok.length == 0 || fp.string.startsWith(cleanTok, "gnu::"))
		return false;
	if (!fp.string.contains(cleanTok, "::")) {
		if (state.grammar.dialect != creek.driver.Dialect.creek || isStandardC23AttrName(stripDoubleUnderscores(cleanTok)))
			return false;
		return lookupAttrDeclUnqualified(state, cleanTok).spec.kind == creek.types.AttrDeclKind.typeTransformer;
	}
	size_t lastSep = findLastScopeSep(cleanTok);
	if (lastSep == fp.pointer.notFound) return false;
	size_t nsIndex = 0;
	fp.string.String doirDot;
	scope(exit) fp.string.free(doirDot);
	if (!creek.emit_ns.resolveKnownNamespacePrefix(state, cleanTok[0 .. lastSep], nsIndex, doirDot))
		return false;
	return lookupAttrDeclInNamespace(state, nsIndex, cleanTok[lastSep + 2 .. $]).spec.kind == creek.types.AttrDeclKind.typeTransformer;
}


// --- internal helpers: CST attribute extraction ------------------------------

private bool shouldRecurseAttrWrapper(ref const creek.emit_state.EmitState state, parse.grammar.RuleId ruleId, AttrScanMode scanMode) @safe {
	const rules = &state.grammar.rules;
	if (ruleId == rules.attributeSpecifierSeq || ruleId == rules.declPostfixSpec || ruleId == rules.typeQualifierList)
		return true;
	if (scanMode == AttrScanMode.directOnly)
		return false;
	return ruleId == rules.declarationSpecifiers || ruleId == rules.concreteDeclSpecifiers
		|| ruleId == rules.typedefDeclSpecifiers || ruleId == rules.inferredDeclSpecifiers
		|| ruleId == rules.nonTypeDeclSpecifier || ruleId == rules.specifierQualifierList
		|| ruleId == rules.nonTypeQualSpecifier;
}

// bounded: `creek.emit_state.maxEmitDepth`, descending into `attribute_specifier` (`[[...]]` or `__attribute__((...))`)
private void collectFromAttributeSpecifier(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId specNode, ref fp.dynarray.DynamicArray!RawAttribute output, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, specNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.attribute)
			appendC23Attribute(state, child, output);
		else if (rule == rules.gnuAttributeSpecifier)
			appendGnuAttributes(state, child, output);
		else
			collectFromAttributeSpecifier(state, child, output, depth + 1);
	}
}

private void appendC23Attribute(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId attrNode, ref fp.dynarray.DynamicArray!RawAttribute output) @trusted {
	const rules = &state.grammar.rules;
	immutable tokenNode = creek.emit_types.findDirectChild(state, attrNode, rules.attributeToken);
	if (tokenNode == ecrs.registry.invalidEntity) return;
	auto rawToken = compactAttrToken(creek.emit_types.cstTrimmedText(state, tokenNode));
	if (fp.string.size(rawToken) == 0) return;

	RawAttribute entry;
	entry.token = rawToken;
	immutable clauseNode = creek.emit_types.findDirectChild(state, attrNode, rules.attributeArgumentClause);
	if (clauseNode != ecrs.registry.invalidEntity) {
		entry.hasArgs = true;
		const clauseText = creek.emit_types.cstTrimmedText(state, clauseNode);
		if (clauseText.length >= 2 && clauseText[0] == '(' && clauseText[$ - 1] == ')') {
			const inner = trimAttrSpaces(clauseText[1 .. $ - 1]);
			const copy = fp.string.clone(inner);
			if (!copy.isNull) entry.argsText = cast(fp.string.String) copy.get;
		}
	}
	if (!fp.dynarray.pushBack(output, entry)) {
		fp.string.free(entry.token);
		fp.string.free(entry.argsText);
	}
}

private void appendGnuAttributes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId gnuNode, ref fp.dynarray.DynamicArray!RawAttribute output) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, gnuNode);
	size_t openPos = fp.pointer.notFound;
	foreach (index, byteChar; raw) {
		if (byteChar == '(') { openPos = index; break; }
	}
	if (openPos == fp.pointer.notFound || openPos + 2 >= raw.length) return;
	const afterFirst = trimAttrSpaces(raw[openPos + 1 .. $]);
	if (afterFirst.length < 3 || afterFirst[0] != '(' || afterFirst[$ - 1] != ')') return;
	const innerOuter = trimAttrSpaces(afterFirst[1 .. $ - 1]);
	if (innerOuter.length == 0 || innerOuter[$ - 1] != ')') return;
	const itemsText = trimAttrSpaces(innerOuter[0 .. $ - 1]);

	fp.dynarray.DynamicArray!(const(char)[]) parts;
	scope(exit) fp.dynarray.free(parts);
	splitTopLevelCommas(itemsText, parts);
	foreach (part; fp.dynarray.slice(parts)) {
		const trimmed = trimAttrSpaces(part);
		if (trimmed.length == 0) continue;
		size_t parenPos = fp.pointer.notFound;
		foreach (index, byteChar; trimmed) {
			if (byteChar == '(') { parenPos = index; break; }
		}
		const nameRaw = trimAttrSpaces(parenPos == fp.pointer.notFound ? trimmed : trimmed[0 .. parenPos]);
		const stripped = stripDoubleUnderscores(nameRaw);
		if (stripped.length == 0) continue;
		RawAttribute entry;
		entry.isGnu = true;
		if (!fp.string.append(entry.token, "gnu::", stripped)) continue;
		if (parenPos != fp.pointer.notFound && trimmed[$ - 1] == ')') {
			entry.hasArgs = true;
			const inner = trimAttrSpaces(trimmed[parenPos + 1 .. $ - 1]);
			const copy = fp.string.clone(inner);
			if (!copy.isNull) entry.argsText = cast(fp.string.String) copy.get;
		}
		if (!fp.dynarray.pushBack(output, entry)) {
			fp.string.free(entry.token);
			fp.string.free(entry.argsText);
		}
	}
}


/// Returns true when `rawAttrs` contains the built-in `[[creek::<targetLeaf>]]` attribute (honoring namespace aliases).
package bool hasBuiltinCreekAttr(ref const creek.emit_state.EmitState state, const(RawAttribute)[] rawAttrs, const(char)[] targetLeaf) @trusted {
	foreach (ref item; rawAttrs) {
		fp.string.String leaf;
		scope(exit) fp.string.free(leaf);
		if (creek.emit_cxx.normalizeBuiltinCreekAttr(state, fp.string.slice(item.token), leaf)
			&& fp.string.slice(leaf) == targetLeaf)
			return true;
	}
	return false;
}

// --- internal helpers: `[[creek::attribute(...)]]` parsing & stamping --------

private size_t findCreekAttributeDecl(const(RawAttribute)[] rawAttrs) @safe {
	foreach (index, ref item; rawAttrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		if (token == "creek::attribute") return index;
	}
	return fp.pointer.notFound;
}

private struct ParsedAttrSpec {
	uint targets = cast(uint) creek.types.AttrTarget.any;
	creek.types.AttrPolicy policy = creek.types.AttrPolicy.unique;
	bool ok = false;
}

private ParsedAttrSpec parseAttributeSpecArgs(ref creek.emit_state.EmitState state, const(char)[] argsText, bool hasArgs) @trusted {
	ParsedAttrSpec result;
	if (!hasArgs || argsText.length == 0) {
		result.ok = true;
		return result;
	}

	fp.dynarray.DynamicArray!(const(char)[]) parts;
	scope(exit) fp.dynarray.free(parts);
	splitTopLevelCommas(argsText, parts);
	const slice = fp.dynarray.slice(parts);
	if (slice.length > 2) {
		cast(void) creek.emit_state.failEmit(state, "`[[creek::attribute(...)]]` accepts at most two arguments `(targets, policy)`");
		return result;
	}

	foreach (index, rawPart; slice) {
		const part = trimAttrSpaces(rawPart);
		if (part.length == 0) continue;
		const(char)[] fieldName;
		const(char)[] exprText = part;
		if (part[0] == '.') {
			if (!splitDesignatedArg(part, fieldName, exprText)) {
				cast(void) creek.emit_state.failEmit(state, "malformed designated argument in `[[creek::attribute(...)]]`");
				return result;
			}
			if (fieldName != "targets" && fieldName != "policy") {
				cast(void) creek.emit_state.failEmit(state, "unknown parameter name in `[[creek::attribute(...)]]` (expected `.targets` or `.policy`)");
				return result;
			}
		}
		immutable folded = evalConstantIntText(state, exprText);
		if (!folded.ok) {
			cast(void) creek.emit_state.failEmit(state, "`[[creek::attribute(...)]]` arguments must be integer constant expressions");
			return result;
		}
		immutable isPolicy = fieldName == "policy" || (fieldName.length == 0 && index == 1);
		if (isPolicy) {
			if (folded.value < 0 || folded.value > 2) {
				cast(void) creek.emit_state.failEmit(state, "invalid `creek::attribute_policy` value in `[[creek::attribute(...)]]`");
				return result;
			}
			result.policy = cast(creek.types.AttrPolicy) folded.value;
		} else {
			result.targets = cast(uint) folded.value;
		}
	}
	result.ok = true;
	return result;
}

private bool validateActiveHookSignature(ref creek.emit_state.EmitState state, creek.types.TypeId fnType) {
	if (fnType == creek.types.invalidType || creek.types.typeOf(*state.types, fnType).kind != creek.types.TypeKind.function_)
		return creek.emit_state.failEmit(state, "`[[creek::attribute]]` on a function requires a `constexpr void` or `constexpr type` function");
	const info = &creek.types.typeOf(*state.types, fnType);
	if (info.fnStage != creek.types.FunctionStage.alwaysComptime)
		return creek.emit_state.failEmit(state, "active attribute hook must be declared `constexpr`");
	if (creek.types.typeOf(*state.types, info.inner).kind != creek.types.TypeKind.void_)
		return creek.emit_state.failEmit(state, "active attribute hook must return `void` (or `constexpr type` for `type_use`)");
	const parameters = fp.dynarray.slice(info.parameters);
	if (parameters.length == 0)
		return creek.emit_state.failEmit(state, "active attribute hook must take `doir::std::meta::entity` as its first parameter");
	const firstInfo = &creek.types.typeOf(*state.types, parameters[0]);
	if (firstInfo.kind != creek.types.TypeKind.doirType || fp.string.slice(firstInfo.doirName) != "std.meta.entity")
		return creek.emit_state.failEmit(state, "first parameter of active attribute hook must be `doir::std::meta::entity`");
	return true;
}

private bool emitCreekAttrSpecComponent(ref creek.emit_state.EmitState state, doir.core.strings.StringId targetDoirId, creek.types.AttrSpecInfo spec) {
	immutable targetsConst = creek.emit_state.freshName(state, "_c_at_t_");
	immutable policyConst = creek.emit_state.freshName(state, "_c_at_p_");
	immutable kindConst = creek.emit_state.freshName(state, "_c_at_k_");
	immutable valName = creek.emit_state.freshName(state, "_c_at_v_");
	immutable uintDoir = doir.core.strings.intern(*state.strings, "creek.types.c_uint");
	immutable u8Doir = doir.core.strings.intern(*state.strings, "std.u8");
	immutable specDoir = doir.core.strings.intern(*state.strings, "creek.attr.spec");

	if (doir.core.builders.pushConstant(state.rootBlock, targetsConst, uintDoir, doir.core.components.ast.integerConstant(spec.targets)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(state.rootBlock, policyConst, uintDoir, doir.core.components.ast.integerConstant(cast(ulong) spec.policy)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(state.rootBlock, kindConst, u8Doir, doir.core.components.ast.integerConstant(cast(ulong) spec.kind)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `creek.attr.spec` fields");

	immutable doir.core.strings.StringId[3] ctorArgs = [targetsConst, policyConst, kindConst];
	immutable doir.core.strings.StringId[3] setArgs = [targetDoirId, specDoir, valName];
	if (doir.core.builders.pushCall(state.rootBlock, valName, specDoir, specDoir, ctorArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, specDoir, doir.core.strings.intern(*state.strings, "std.attributes.set"), setArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory stamping `creek.attr.spec` in ECRS");
	return true;
}


// --- internal helpers: attribute resolution & dispatch -----------------------

private struct AppliedAttrKey {
	creek.types.TypeId recordType = creek.types.invalidType;
	const(creek.emit_state.SymbolEntry)* hookSym = null;
}

private struct ResolvedAttrDecl {
	creek.types.AttrSpecInfo spec;
	creek.types.TypeId recordType = creek.types.invalidType;
	const(creek.emit_state.SymbolEntry)* hookSym = null;
	bool foundUnmarked = false;
}

private bool applyOneEntityAttribute(ref creek.emit_state.EmitState state, ref const RawAttribute item, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm, bool isNullStatement, ref fp.dynarray.DynamicArray!AppliedAttrKey applied) @trusted {
	const rawTok = fp.string.slice(item.token);
	const cleanTok = stripLeadingColons(rawTok);
	const argsSlice = fp.string.slice(item.argsText);

	fp.string.String builtinLeaf;
	scope(exit) fp.string.free(builtinLeaf);
	if (creek.emit_cxx.normalizeBuiltinCreekAttr(state, cleanTok, builtinLeaf))
		return dispatchBuiltinCreekAttr(state, fp.string.slice(builtinLeaf), argsSlice, item.hasArgs, targetKind, targetRef, targetForm);
	if (fp.string.startsWith(cleanTok, "gnu::"))
		return dispatchBuiltinGnuAttr(state, cleanTok["gnu::".length .. $], argsSlice, item.hasArgs, targetKind, targetRef, targetForm);

	if (!fp.string.contains(cleanTok, "::")) {
		const bare = stripDoubleUnderscores(cleanTok);
		if (isStandardC23AttrName(bare))
			return dispatchStandardC23Attr(state, bare, argsSlice, item.hasArgs, targetKind, targetRef, targetForm, isNullStatement);
		if (state.grammar.dialect != creek.driver.Dialect.creek) return true;
		const resolved = lookupAttrDeclUnqualified(state, cleanTok);
		if (resolved.foundUnmarked)
			return failUnmarkedAttr(state, rawTok);
		if (resolved.spec.kind == creek.types.AttrDeclKind.none) return true;
		return dispatchUserAttr(state, rawTok, resolved, argsSlice, item.hasArgs, targetKind, targetRef, targetForm, applied);
	}

	return resolveAndDispatchQualifiedAttr(state, rawTok, cleanTok, argsSlice, item.hasArgs, targetKind, targetRef, targetForm, applied);
}

private bool resolveAndDispatchQualifiedAttr(ref creek.emit_state.EmitState state, const(char)[] rawTok, const(char)[] cleanTok, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm, ref fp.dynarray.DynamicArray!AppliedAttrKey applied) @trusted {
	size_t lastSep = findLastScopeSep(cleanTok);
	if (lastSep == fp.pointer.notFound) return true;
	const prefix = cleanTok[0 .. lastSep];
	const leaf = cleanTok[lastSep + 2 .. $];

	size_t nsIndex = 0;
	fp.string.String doirDotPrefix;
	scope(exit) fp.string.free(doirDotPrefix);
	if (!creek.emit_ns.resolveKnownNamespacePrefix(state, prefix, nsIndex, doirDotPrefix))
		return true; // Unknown foreign vendor namespace (e.g. `clang::`, `msvc::`, `gsl::`) — ignore per C23 §6.7.12.1.

	if (nsIndex < fp.dynarray.size(state.namespaces) && state.namespaces[nsIndex].isDoirPassthrough) {
		fp.string.String fullDoirAttr;
		scope(exit) fp.string.free(fullDoirAttr);
		if (fp.string.size(doirDotPrefix) > 0)
			cast(void) fp.string.append(fullDoirAttr, fp.string.slice(doirDotPrefix), ".", leaf);
		else
			cast(void) fp.string.concatenate(fullDoirAttr, leaf);
		return emitEcrsAttrOnTarget(state, fp.string.slice(fullDoirAttr), argsSlice, hasArgs, targetRef, targetForm);
	}

	const resolved = lookupAttrDeclInNamespace(state, nsIndex, leaf);
	if (resolved.foundUnmarked) return failUnmarkedAttr(state, rawTok);
	if (resolved.spec.kind == creek.types.AttrDeclKind.none) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		cast(void) fp.string.append(message, "unknown attribute `", rawTok, "` in namespace `", prefix, "`");
		return creek.emit_state.failEmit(state, fp.string.slice(message));
	}
	return dispatchUserAttr(state, rawTok, resolved, argsSlice, hasArgs, targetKind, targetRef, targetForm, applied);
}

private bool isBuiltinCreekFnAttr(const(char)[] leaf) @safe {
	return leaf == "cxx::method" || leaf == "cxx::static_method"
		|| leaf == "comptime_only"
		|| leaf == "export_specialization" || leaf == "instantiate"
		|| leaf == "cxx::constructor" || leaf == "cxx::copy_constructor" || leaf == "cxx::move_constructor"
		|| leaf == "cxx::destructor" || leaf == "cxx::virtual" || leaf == "cxx::noexcept" || leaf == "cxx::template";
}

private bool isBuiltinCreekRecordAttr(const(char)[] leaf) @safe {
	return leaf == "cxx::class" || leaf == "cxx::non_trivial" || leaf == "cxx::vtable";
}

private bool dispatchBuiltinCreekAttr(ref creek.emit_state.EmitState state, const(char)[] leaf, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (leaf == "attribute") {
		if (targetKind != creek.types.AttrTarget.type_ && targetKind != creek.types.AttrTarget.function_)
			return creek.emit_state.failEmit(state, "`[[creek::attribute]]` may only be applied to a `struct` or `constexpr` function definition");
		return true;
	}
	if (leaf == "ecrs")
		return dispatchCreekEcrsBridge(state, argsSlice, hasArgs, targetRef, targetForm);
	if (leaf == "comptime_only") {
		if (hasArgs)
			return creek.emit_state.failEmit(state, "`[[creek::comptime_only]]` takes no arguments");
		if (targetKind != creek.types.AttrTarget.function_)
			return creek.emit_state.failEmit(state, "`[[creek::comptime_only]]` applies only to functions");
		return true;
	}
	if (isBuiltinCreekFnAttr(leaf)) {
		if (targetKind != creek.types.AttrTarget.function_)
			return creek.emit_state.failEmit(state, "C++ function/method/special-member attribute applies only to functions");
		return true;
	}
	if (isBuiltinCreekRecordAttr(leaf)) {
		if (targetKind != creek.types.AttrTarget.type_)
			return creek.emit_state.failEmit(state, "`[[creek::cxx::class]]` / `[[creek::cxx::non_trivial]]` / `[[creek::cxx::vtable]]` apply only to struct/union definitions");
		return true;
	}
	if (leaf == "cxx::reference" || leaf == "cxx::rvalue_reference")
		return creek.emit_state.failEmit(state, "`[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]` may only annotate pointer types (`T *`)");
	if (leaf == "link_name" || leaf == "unmangled") {
		if (targetKind != creek.types.AttrTarget.function_ && targetKind != creek.types.AttrTarget.variable)
			return creek.emit_state.failEmit(state, "`[[creek::link_name]]` / `[[creek::unmangled]]` apply only to functions and variables");
		return true;
	}
	if (leaf == "lvalue") {
		if (hasArgs)
			return creek.emit_state.failEmit(state, "`[[creek::lvalue]]` takes no arguments");
		if (targetKind != creek.types.AttrTarget.function_)
			return creek.emit_state.failEmit(state, "`[[creek::lvalue]]` applies only to functions");
		return true;
	}
	if (isLaw7CreekAttr(leaf))
		return dispatchLaw7CreekAttr(state, leaf, argsSlice, hasArgs, targetKind, targetRef, targetForm);
	fp.string.String message;
	scope(exit) fp.string.free(message);
	cast(void) fp.string.append(message, "unknown attribute `creek::", leaf, "`");
	return creek.emit_state.failEmit(state, fp.string.slice(message));
}

private bool isLaw7CreekAttr(const(char)[] leaf) @safe {
	return leaf == "abi" || leaf == "mangler" || leaf == "section" || leaf == "optimize"
		|| leaf == "switch_policy" || leaf == "compile_for" || leaf == "move_only"
		|| leaf == "internal" || leaf == "panic_handler";
}

private bool dispatchLaw7CreekAttr(ref creek.emit_state.EmitState state, const(char)[] leaf, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (leaf == "section")
		return emitGnuSectionAttr(state, argsSlice, targetKind, targetRef, targetForm);
	if (leaf == "abi")
		return emitCreekAbiAttr(state, argsSlice, hasArgs, targetKind, targetRef, targetForm);
	if (leaf == "mangler")
		return emitCreekManglerAttr(state, argsSlice, hasArgs, targetKind, targetRef, targetForm);
	if (leaf == "optimize")
		return emitCreekOptimizeAttr(state, argsSlice, hasArgs, targetKind, targetRef, targetForm);
	if (leaf == "switch_policy")
		return emitCreekSwitchPolicyAttr(state, argsSlice, hasArgs, targetKind, targetRef, targetForm);
	if (leaf == "compile_for")
		return emitCreekCompileForAttr(state, argsSlice, hasArgs, targetKind, targetRef, targetForm);
	if (leaf == "move_only") {
		if (hasArgs) return creek.emit_state.failEmit(state, "`[[creek::move_only]]` takes no arguments");
		if (targetKind != creek.types.AttrTarget.type_)
			return creek.emit_state.failEmit(state, "`[[creek::move_only]]` applies only to struct/union definitions");
		return targetRef == doir.core.strings.unnamed
			|| emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.move_only"));
	}
	if (leaf == "internal") {
		if (hasArgs) return creek.emit_state.failEmit(state, "`[[creek::internal]]` takes no arguments");
		if (targetKind != creek.types.AttrTarget.function_ && targetKind != creek.types.AttrTarget.variable && targetKind != creek.types.AttrTarget.ns)
			return creek.emit_state.failEmit(state, "`[[creek::internal]]` applies only to functions, variables, or namespaces");
		return targetRef == doir.core.strings.unnamed
			|| emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.internal_linkage"));
	}
	if (hasArgs) return creek.emit_state.failEmit(state, "`[[creek::panic_handler]]` takes no arguments");
	if (targetKind != creek.types.AttrTarget.function_)
		return creek.emit_state.failEmit(state, "`[[creek::panic_handler]]` applies only to functions");
	return targetRef == doir.core.strings.unnamed
		|| emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.panic_handler"));
}

private bool emitCreekAbiAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (targetKind != creek.types.AttrTarget.function_ && targetKind != creek.types.AttrTarget.ns)
		return creek.emit_state.failEmit(state, "`[[creek::abi(...)]]` applies only to functions and namespaces");
	if (!hasArgs || argsSlice.length == 0)
		return creek.emit_state.failEmit(state, "`[[creek::abi(...)]]` requires an ABI name or DOIR ABI namespace");
	fp.string.String abiName;
	scope(exit) fp.string.free(abiName);
	immutable isQuoted = argsSlice[0] == '"';
	if (isQuoted) {
		if (!decodeStringText(state, argsSlice, abiName) || fp.string.size(abiName) == 0)
			return creek.emit_state.failEmit(state, "`[[creek::abi(...)]]` string must be non-empty");
	} else if (!creek.emit_ns.resolveDoirPassthroughPath(state, argsSlice, abiName)) {
		if (!fp.string.concatenate(abiName, argsSlice)) return false;
	}
	const abiText = fp.string.slice(abiName);
	if (targetRef != doir.core.strings.unnamed && targetForm == AttrTargetForm.declarationRef) {
		auto targetBlock = emitAttrTargetBlock(state, targetKind);
		immutable infer = doir.core.strings.intern(*state.strings, "_");
		if (abiText == "default" || abiText == "sysv") {
			immutable doir.core.strings.StringId[1] resetArgs = [targetRef];
			if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.functions.reset_abi"), resetArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory emitting `std.functions.reset_abi`");
		} else {
			const doirAbi = abiText == "preserve_xmm" ? "x86_linux_backend.abis.preserve_xmm" : abiText;
			immutable doir.core.strings.StringId[2] setArgs = [targetRef, doir.core.strings.intern(*state.strings, doirAbi)];
			if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.functions.set_abi"), setArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory emitting `std.functions.set_abi`");
		}
	}
	return targetRef == doir.core.strings.unnamed
		|| emitStringAttr(state, isQuoted ? argsSlice : abiText, targetRef, targetForm, "creek.attr.abi");
}

private bool emitCreekManglerAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (targetKind != creek.types.AttrTarget.function_ && targetKind != creek.types.AttrTarget.ns)
		return creek.emit_state.failEmit(state, "`[[creek::mangler(...)]]` applies only to functions and namespaces");
	if (!hasArgs || argsSlice.length == 0)
		return creek.emit_state.failEmit(state, "`[[creek::mangler(...)]]` requires a mangler function or DOIR mangler path");
	fp.string.String manglerPath;
	scope(exit) fp.string.free(manglerPath);
	if (argsSlice[0] == '"') {
		if (!decodeStringText(state, argsSlice, manglerPath) || fp.string.size(manglerPath) == 0)
			return creek.emit_state.failEmit(state, "`[[creek::mangler(...)]]` path must be non-empty");
	} else if (!creek.emit_ns.resolveDoirPassthroughPath(state, argsSlice, manglerPath)) {
		if (const sym = creek.emit_state.lookupSymbol(state, argsSlice)) {
			if (!fp.string.concatenate(manglerPath, fp.string.slice(sym.doirName))) return false;
		} else if (!fp.string.concatenate(manglerPath, argsSlice)) {
			return false;
		}
	}
	if (targetRef != doir.core.strings.unnamed && targetForm == AttrTargetForm.declarationRef) {
		auto targetBlock = emitAttrTargetBlock(state, targetKind);
		immutable infer = doir.core.strings.intern(*state.strings, "_");
		immutable doir.core.strings.StringId[2] mArgs = [targetRef, doir.core.strings.intern(*state.strings, fp.string.slice(manglerPath))];
		if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_mangler"), mArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting `std.symbols.set_mangler`");
	}
	return targetRef == doir.core.strings.unnamed
		|| emitStringAttr(state, fp.string.slice(manglerPath), targetRef, targetForm, "creek.attr.mangler");
}

private const(char)[] resolveOptimizePresetSchedule(const(char)[] name) @safe {
	if (name == "none") return "";
	if (name == "basic") return "sequential(std.optimize.constant_propagation, std.optimize.copy_propagation, std.optimize.simplify_control_flow, std.optimize.dead_code_elimination)";
	if (name == "standard") return "sequential(std.optimize.promote_stack_to_registers, std.optimize.inline_small_functions, std.optimize.constant_propagation, std.optimize.copy_propagation, std.optimize.common_subexpression_elimination, std.optimize.simplify_control_flow, std.optimize.dead_code_elimination)";
	if (name == "aggressive") return "sequential(std.optimize.promote_stack_to_registers, std.optimize.inline_small_functions, std.optimize.unroll_loops, std.optimize.constant_propagation, std.optimize.copy_propagation, std.optimize.common_subexpression_elimination, std.optimize.simplify_control_flow, std.optimize.dead_code_elimination)";
	if (name == "size") return "sequential(std.optimize.promote_stack_to_registers, std.optimize.constant_propagation, std.optimize.copy_propagation, std.optimize.common_subexpression_elimination, std.optimize.simplify_control_flow, std.optimize.dead_code_elimination)";
	if (name == "constant_time") return "sequential(std.optimize.promote_stack_to_registers, std.optimize.copy_propagation, std.optimize.dead_code_elimination)";
	if (name == "unroll") return "sequential(std.optimize.unroll_loops, std.optimize.constant_propagation, std.optimize.dead_code_elimination)";
	return name;
}

private bool ensureOptimizeDoirImported(ref creek.emit_state.EmitState state) @trusted {
	if (state.importedOptimizeDoir) return true;
	fp.string.String modPath;
	scope(exit) fp.string.free(modPath);
	const prelude = fp.string.slice(state.preludeDir);
	if (prelude.length > 0) {
		if (prelude[0] != '/' && prelude[0] != '\\') {
			char[4096] cwdBuf;
			immutable cwdLen = fp.io.currentDirectory(cwdBuf[]);
			if (cwdLen > 0 && cast(size_t) cwdLen < cwdBuf.length) {
				if (!fp.string.append(modPath, cwdBuf[0 .. cast(size_t) cwdLen], "/")) return false;
			}
		}
		const slash = prelude[$ - 1] == '/' ? "" : "/";
		if (!fp.string.append(modPath, prelude, slash, "std/optimize.doir")) return false;
	} else if (!fp.string.concatenate(modPath, "std/optimize.doir")) {
		return false;
	}
	immutable pathSym = creek.emit_state.freshName(state, "_c_optmod_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable pathVal = doir.core.strings.intern(*state.strings, fp.string.slice(modPath));
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	immutable doir.core.strings.StringId[1] impArgs = [pathSym];
	if (doir.core.builders.pushConstant(state.typesBlock, pathSym, cstrType, doir.core.components.ast.bytesConstant(pathVal)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.typesBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.import"), impArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory importing DOIR `std/optimize.doir`");
	state.importedOptimizeDoir = true;
	return true;
}

private bool emitCreekOptimizeAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (targetKind != creek.types.AttrTarget.function_ && targetKind != creek.types.AttrTarget.block && targetKind != creek.types.AttrTarget.ns)
		return creek.emit_state.failEmit(state, "`[[creek::optimize(...)]]` applies only to functions, blocks, or namespaces");
	fp.string.String optName;
	scope(exit) fp.string.free(optName);
	if (!hasArgs || !decodeStringText(state, argsSlice, optName))
		return creek.emit_state.failEmit(state, "`[[creek::optimize(\"...\")]]` requires a string preset or pass schedule");
	const schedule = resolveOptimizePresetSchedule(fp.string.slice(optName));
	if (fp.string.contains(schedule, "std.optimize.") && !ensureOptimizeDoirImported(state))
		return false;
	if (targetRef != doir.core.strings.unnamed && targetForm == AttrTargetForm.declarationRef) {
		auto targetBlock = emitAttrTargetBlock(state, targetKind);
		immutable litName = creek.emit_state.freshName(state, "_c_opt_");
		immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
		immutable schedId = doir.core.strings.intern(*state.strings, schedule);
		immutable infer = doir.core.strings.intern(*state.strings, "_");
		immutable doir.core.strings.StringId[2] bpArgs = [targetRef, litName];
		if (doir.core.builders.pushConstant(targetBlock, litName, cstrType, doir.core.components.ast.bytesConstant(schedId)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "creek.attr.set_block_passes"), bpArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting `[[creek::optimize]]`");
	}
	return targetRef == doir.core.strings.unnamed
		|| emitStringAttr(state, argsSlice, targetRef, targetForm, "creek.attr.optimize");
}

private bool emitCreekSwitchPolicyAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (targetKind != creek.types.AttrTarget.statement && targetKind != creek.types.AttrTarget.block && targetKind != creek.types.AttrTarget.function_)
		return creek.emit_state.failEmit(state, "`[[creek::switch_policy(\"...\")]]` applies to `switch` statements, blocks, or functions");
	fp.string.String policyStr;
	scope(exit) fp.string.free(policyStr);
	if (!hasArgs || !decodeStringText(state, argsSlice, policyStr))
		return creek.emit_state.failEmit(state, "`[[creek::switch_policy(\"...\")]]` requires a policy string (`\"jump_table\"`, `\"binary_search\"`, `\"linear\"`, `\"constant_time\"`, `\"size\"`, or `\"balanced\"`)");
	const pol = fp.string.slice(policyStr);
	if (pol == "jump_table") state.pendingSwitchPolicy = creek.emit_state.SwitchPolicyKind.jumpTable;
	else if (pol == "binary_search") state.pendingSwitchPolicy = creek.emit_state.SwitchPolicyKind.binarySearch;
	else if (pol == "linear" || pol == "constant_time" || pol == "size") state.pendingSwitchPolicy = creek.emit_state.SwitchPolicyKind.linear;
	else if (pol == "balanced") state.pendingSwitchPolicy = creek.emit_state.SwitchPolicyKind.auto_;
	else return creek.emit_state.failEmit(state, "unknown `[[creek::switch_policy]]` value (expected `jump_table`, `binary_search`, `linear`, `constant_time`, `size`, or `balanced`)");
	return targetRef == doir.core.strings.unnamed
		|| emitStringAttr(state, argsSlice, targetRef, targetForm, "creek.attr.switch_policy");
}

private bool emitCreekCompileForAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (targetKind != creek.types.AttrTarget.function_ && targetKind != creek.types.AttrTarget.ns && targetKind != creek.types.AttrTarget.type_)
		return creek.emit_state.failEmit(state, "`[[creek::compile_for(\"...\")]]` applies only to functions, namespaces, or types");
	fp.string.String targetStr;
	scope(exit) fp.string.free(targetStr);
	if (!hasArgs || !decodeStringText(state, argsSlice, targetStr) || fp.string.size(targetStr) == 0)
		return creek.emit_state.failEmit(state, "`[[creek::compile_for(\"...\")]]` requires a non-empty target name string");
	return targetRef == doir.core.strings.unnamed
		|| emitStringAttr(state, argsSlice, targetRef, targetForm, "creek.attr.compile_for");
}

private bool dispatchCreekEcrsBridge(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (!hasArgs || argsSlice.length == 0)
		return creek.emit_state.failEmit(state, "`[[creek::ecrs(DoirAttrType, ...)]]` requires a DOIR attribute type");
	fp.dynarray.DynamicArray!(const(char)[]) parts;
	scope(exit) fp.dynarray.free(parts);
	splitTopLevelCommas(argsSlice, parts);
	const slice = fp.dynarray.slice(parts);
	if (slice.length == 0)
		return creek.emit_state.failEmit(state, "`[[creek::ecrs(...)]]` requires a DOIR attribute type");

	const typeArg = trimAttrSpaces(slice[0]);
	fp.string.String resolvedDoirType;
	scope(exit) fp.string.free(resolvedDoirType);
	if (!resolveEcrsAttrTypeName(state, typeArg, resolvedDoirType))
		return creek.emit_state.failEmit(state, "unresolved DOIR attribute type in `[[creek::ecrs(...)]]`");

	if (slice.length == 1)
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, fp.string.slice(resolvedDoirType)));

	const(char)[] restArgs;
	size_t commaPos = findFirstTopLevelComma(argsSlice);
	if (commaPos != fp.pointer.notFound && commaPos + 1 < argsSlice.length)
		restArgs = trimAttrSpaces(argsSlice[commaPos + 1 .. $]);
	return emitEcrsAttrOnTarget(state, fp.string.slice(resolvedDoirType), restArgs, true, targetRef, targetForm);
}

private bool dispatchBuiltinGnuAttr(ref creek.emit_state.EmitState state, const(char)[] leaf, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (leaf == "noreturn") return dispatchStandardC23Attr(state, "noreturn", argsSlice, hasArgs, targetKind, targetRef, targetForm, false);
	if (leaf == "deprecated") return dispatchStandardC23Attr(state, "deprecated", argsSlice, hasArgs, targetKind, targetRef, targetForm, false);
	if (leaf == "unused") return dispatchStandardC23Attr(state, "maybe_unused", argsSlice, hasArgs, targetKind, targetRef, targetForm, false);
	if (leaf == "fallthrough") return dispatchStandardC23Attr(state, "fallthrough", argsSlice, hasArgs, targetKind, targetRef, targetForm, true);
	if (leaf == "warn_unused_result") return dispatchStandardC23Attr(state, "nodiscard", argsSlice, hasArgs, targetKind, targetRef, targetForm, false);
	if (leaf == "pure") return dispatchStandardC23Attr(state, "reproducible", argsSlice, hasArgs, targetKind, targetRef, targetForm, false);
	if (leaf == "const") return dispatchStandardC23Attr(state, "unsequenced", argsSlice, hasArgs, targetKind, targetRef, targetForm, false);
	if (targetRef == doir.core.strings.unnamed) return true;

	if (leaf == "packed")
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.gnu_packed"));
	if (leaf == "aligned") {
		immutable bytes = evaluateAlignedBytes(state, argsSlice, hasArgs);
		return emitU64Attr(state, targetRef, targetForm, "creek.attr.gnu_aligned", cast(ulong) bytes);
	}
	if (leaf == "weak") {
		if ((targetKind == creek.types.AttrTarget.function_ || (targetKind == creek.types.AttrTarget.variable && !state.inFunction))
			&& targetForm == AttrTargetForm.declarationRef) {
			auto targetBlock = emitAttrTargetBlock(state, targetKind);
			immutable infer = doir.core.strings.intern(*state.strings, "_");
			immutable doir.core.strings.StringId[1] weakArgs = [targetRef];
			cast(void) doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_weak"), weakArgs[]);
		}
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.gnu_weak"));
	}
	if (leaf == "visibility")
		return emitGnuVisibilityAttr(state, argsSlice, targetKind, targetRef, targetForm);
	if (leaf == "section")
		return emitGnuSectionAttr(state, argsSlice, targetKind, targetRef, targetForm);
	if (leaf == "alias")
		return emitGnuAliasAttr(state, argsSlice, targetKind, targetRef, targetForm);
	if (leaf == "used")
		return emitGnuUsedAttr(state, targetKind, targetRef, targetForm);
	if (leaf == "always_inline")
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.gnu_always_inline"));
	if (leaf == "noinline")
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.gnu_noinline"));
	if (leaf == "constructor" || leaf == "destructor")
		return emitGnuInitPrioAttr(state, leaf == "constructor", argsSlice, hasArgs, targetKind, targetRef, targetForm);
	return true; // Silently ignore unimplemented GNU attributes so glibc/system headers stay green.
}

private bool dispatchStandardC23Attr(ref creek.emit_state.EmitState state, const(char)[] name, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm, bool isNullStatement) @trusted {
	if (name == "fallthrough") {
		if (targetKind != creek.types.AttrTarget.statement || !isNullStatement)
			return creek.emit_state.failEmit(state, "`[[fallthrough]]` may only be applied to a null statement (`;`)");
		return true;
	}
	if (targetRef == doir.core.strings.unnamed) return true;
	if (name == "nodiscard")
		return emitStringAttr(state, hasArgs ? argsSlice : "", targetRef, targetForm, "creek.attr.nodiscard");
	if (name == "deprecated")
		return emitStringAttr(state, hasArgs ? argsSlice : "", targetRef, targetForm, "creek.attr.deprecated");
	if (name == "maybe_unused")
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.maybe_unused"));
	if (name == "noreturn")
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.noreturn"));
	if (name == "unsequenced")
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.unsequenced"));
	if (name == "reproducible")
		return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.reproducible"));
	return true;
}

private bool dispatchUserAttr(ref creek.emit_state.EmitState state, const(char)[] rawTok, ref const ResolvedAttrDecl resolved, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm, ref fp.dynarray.DynamicArray!AppliedAttrKey applied) @trusted {
	if (resolved.spec.kind == creek.types.AttrDeclKind.typeTransformer) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		cast(void) fp.string.append(message, "type-use attribute `", rawTok, "` cannot be applied outside a type-use position");
		return creek.emit_state.failEmit(state, fp.string.slice(message));
	}
	if ((resolved.spec.targets & cast(uint) targetKind) == 0) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		cast(void) fp.string.append(message, "attribute `", rawTok, "` is not permitted on this target");
		return creek.emit_state.failEmit(state, fp.string.slice(message));
	}
	immutable alreadyApplied = hasAppliedAttr(fp.dynarray.slice(applied), resolved.recordType, resolved.hookSym);
	if (alreadyApplied && resolved.spec.policy == creek.types.AttrPolicy.unique) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		cast(void) fp.string.append(message, "duplicate attribute `", rawTok, "` (policy is `unique`)");
		return creek.emit_state.failEmit(state, fp.string.slice(message));
	}
	if (!alreadyApplied)
		cast(void) fp.dynarray.pushBack(applied, AppliedAttrKey(resolved.recordType, resolved.hookSym));
	if (targetRef == doir.core.strings.unnamed) return true;

	if (resolved.spec.kind == creek.types.AttrDeclKind.dataMarker)
		return lowerDataMarkerAttr(state, rawTok, resolved.recordType, argsSlice, hasArgs, targetKind, targetRef, targetForm);
	if (resolved.spec.kind == creek.types.AttrDeclKind.activeHook && resolved.hookSym !is null)
		return lowerActiveHookAttr(state, *resolved.hookSym, argsSlice, hasArgs, targetKind, targetRef, targetForm);
	return true;
}

private creek.types.TypeId applyOneTypeUseAttribute(ref creek.emit_state.EmitState state, ref const RawAttribute item, creek.types.TypeId currentType, size_t depth) @trusted {
	const rawTok = fp.string.slice(item.token);
	const cleanTok = stripLeadingColons(rawTok);
	if (fp.string.startsWith(cleanTok, "gnu::") || isStandardC23AttrName(stripDoubleUnderscores(cleanTok)))
		return currentType;

	creek.types.RefKind refKind = creek.types.RefKind.pointer;
	const refArgs = item.hasArgs ? (fp.string.size(item.argsText) > 0 ? fp.string.slice(item.argsText) : " ") : "";
	immutable refOutcome = creek.emit_cxx.resolveCxxPointerRefAttr(state, rawTok, currentType, refKind, refArgs);
	if (refOutcome == creek.emit_cxx.RefAttrOutcome.failed) return creek.types.invalidType;
	if (refOutcome == creek.emit_cxx.RefAttrOutcome.matched) {
		const ptrInfo = &creek.types.typeOf(*state.types, currentType);
		return creek.types.makePointer(*state.types, ptrInfo.inner, ptrInfo.pointerQuals, refKind);
	}
	fp.string.String builtinLeaf;
	scope(exit) fp.string.free(builtinLeaf);
	if (creek.emit_cxx.normalizeBuiltinCreekAttr(state, cleanTok, builtinLeaf)) {
		cast(void) creek.emit_state.failEmit(state, "unknown type-use attribute under `creek::`");
		return creek.types.invalidType;
	}

	ResolvedAttrDecl resolved;
	if (!fp.string.contains(cleanTok, "::")) {
		if (state.grammar.dialect != creek.driver.Dialect.creek) return currentType;
		resolved = lookupAttrDeclUnqualified(state, cleanTok);
		if (resolved.foundUnmarked) {
			cast(void) failUnmarkedAttr(state, rawTok);
			return creek.types.invalidType;
		}
		if (resolved.spec.kind == creek.types.AttrDeclKind.none) return currentType;
	} else {
		size_t lastSep = findLastScopeSep(cleanTok);
		if (lastSep == fp.pointer.notFound) return currentType;
		const prefix = cleanTok[0 .. lastSep];
		const leaf = cleanTok[lastSep + 2 .. $];
		if (prefix == "creek") {
			cast(void) creek.emit_state.failEmit(state, "unknown type-use attribute under `creek::`");
			return creek.types.invalidType;
		}
		size_t nsIndex = 0;
		fp.string.String doirDotPrefix;
		scope(exit) fp.string.free(doirDotPrefix);
		if (!creek.emit_ns.resolveKnownNamespacePrefix(state, prefix, nsIndex, doirDotPrefix))
			return currentType;
		if (nsIndex < fp.dynarray.size(state.namespaces) && state.namespaces[nsIndex].isDoirPassthrough)
			return currentType;
		resolved = lookupAttrDeclInNamespace(state, nsIndex, leaf);
		if (resolved.foundUnmarked) {
			cast(void) failUnmarkedAttr(state, rawTok);
			return creek.types.invalidType;
		}
		if (resolved.spec.kind == creek.types.AttrDeclKind.none) {
			fp.string.String message;
			scope(exit) fp.string.free(message);
			cast(void) fp.string.append(message, "unknown attribute `", rawTok, "` in namespace `", prefix, "`");
			cast(void) creek.emit_state.failEmit(state, fp.string.slice(message));
			return creek.types.invalidType;
		}
	}

	if (resolved.spec.kind != creek.types.AttrDeclKind.typeTransformer || resolved.hookSym is null) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		cast(void) fp.string.append(message, "attribute `", rawTok, "` is not a `type_use` transformer");
		cast(void) creek.emit_state.failEmit(state, fp.string.slice(message));
		return creek.types.invalidType;
	}
	return invokeTypeUseTransformer(state, *resolved.hookSym, currentType, fp.string.slice(item.argsText), item.hasArgs, depth);
}

private creek.types.TypeId invokeTypeUseTransformer(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry ctorSym, creek.types.TypeId currentType, const(char)[] argsSlice, bool hasArgs, size_t depth) @trusted {
	if (!hasArgs || argsSlice.length == 0)
		return creek.emit_comptime.invokeTypeTransformer(state, ctorSym, currentType, null, ecrs.registry.invalidEntity, depth + 1);
	fp.string.String callSnippet;
	scope(exit) fp.string.free(callSnippet);
	if (!fp.string.append(callSnippet, "_a(", argsSlice, ")")) return creek.types.invalidType;
	auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, fp.string.slice(callSnippet), creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!reparsed.ok) {
		cast(void) creek.emit_state.failEmit(state, "syntax error in type-use attribute arguments");
		return creek.types.invalidType;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgExprs(state, reparsed.root, argNodes, 0);
	return creek.emit_comptime.invokeTypeTransformer(state, ctorSym, currentType, fp.dynarray.slice(argNodes), reparsed.root, depth + 1);
}


// --- internal helpers: Form A (Data/Marker) & Form B (Active Hook) lowering --

private bool lowerDataMarkerAttr(ref creek.emit_state.EmitState state, const(char)[] rawTok, creek.types.TypeId recordType, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	immutable attrDoir = creek.types.ensureDoirType(*state.types, recordType, state.typesBlock, *state.strings);
	if (attrDoir == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory materializing attribute type");
	const fields = fp.dynarray.slice(creek.types.typeOf(*state.types, recordType).fields);
	if (fields.length == 0) {
		if (hasArgs && argsSlice.length > 0) {
			fp.string.String message;
			scope(exit) fp.string.free(message);
			cast(void) fp.string.append(message, "marker attribute `", rawTok, "` takes no arguments");
			return creek.emit_state.failEmit(state, fp.string.slice(message));
		}
		return emitEcrsMark(state, targetRef, targetForm, attrDoir);
	}

	auto targetBlock = emitAttrTargetBlock(state, targetKind);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) fieldIds;
	scope(exit) fp.dynarray.free(fieldIds);
	if (!emitStructAttrFieldValues(state, targetBlock, recordType, argsSlice, hasArgs, fieldIds))
		return false;

	immutable valName = creek.emit_state.freshName(state, "_c_av_");
	if (doir.core.builders.pushCall(targetBlock, valName, attrDoir, attrDoir, fp.dynarray.slice(fieldIds)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory constructing attribute struct value");
	return emitEcrsSet(state, targetBlock, targetRef, targetForm, attrDoir, valName);
}

private bool emitStructAttrFieldValues(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, creek.types.TypeId recordType, const(char)[] argsSlice, bool hasArgs, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) fieldIdsOut) @trusted {
	const fields = fp.dynarray.slice(creek.types.typeOf(*state.types, recordType).fields);
	fp.dynarray.DynamicArray!(const(char)[]) rawParts;
	scope(exit) fp.dynarray.free(rawParts);
	if (hasArgs && argsSlice.length > 0)
		splitTopLevelCommas(argsSlice, rawParts);

	fp.dynarray.DynamicArray!(const(char)[]) fieldExprs;
	scope(exit) fp.dynarray.free(fieldExprs);
	foreach (_; 0 .. fields.length)
		if (!fp.dynarray.pushBack(fieldExprs, cast(const(char)[]) null)) return false;

	size_t nextPos = 0;
	foreach (rawPart; fp.dynarray.slice(rawParts)) {
		const part = trimAttrSpaces(rawPart);
		if (part.length == 0) continue;
		if (part[0] == '.') {
			const(char)[] designatorName;
			const(char)[] rhsText;
			if (!splitDesignatedArg(part, designatorName, rhsText))
				return creek.emit_state.failEmit(state, "malformed designated field argument in attribute");
			immutable fIdx = creek.types.findField(*state.types, recordType, designatorName);
			if (fIdx == fp.pointer.notFound)
				return creek.emit_state.failEmit(state, "attribute struct has no such field");
			fieldExprs[fIdx] = rhsText;
			nextPos = fIdx + 1;
		} else {
			if (nextPos >= fields.length)
				return creek.emit_state.failEmit(state, "too many arguments for attribute struct");
			fieldExprs[nextPos++] = part;
		}
	}

	foreach (index, ref fieldInfo; fields) {
		immutable argId = emitPureComptimeArgForType(state, targetBlock, fieldExprs[index], fieldInfo.fieldType);
		if (argId == doir.core.strings.refused || !fp.dynarray.pushBack(fieldIdsOut, argId))
			return false;
	}
	return true;
}

private bool lowerActiveHookAttr(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry hookSym, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	auto targetBlock = emitAttrTargetBlock(state, targetKind);
	const fnInfo = &creek.types.typeOf(*state.types, hookSym.typeId);
	const parameters = fp.dynarray.slice(fnInfo.parameters);
	if (parameters.length == 0) return true;

	fp.dynarray.DynamicArray!(const(char)[]) rawParts;
	scope(exit) fp.dynarray.free(rawParts);
	if (hasArgs && argsSlice.length > 0)
		splitTopLevelCommas(argsSlice, rawParts);
	if (fp.dynarray.size(rawParts) + 1 != parameters.length)
		return creek.emit_state.failEmit(state, "argument count mismatch invoking active attribute hook");

	doir.core.strings.StringId targetEntityId = targetRef;
	if (targetForm == AttrTargetForm.declarationRef) {
		targetEntityId = creek.emit_state.freshName(state, "_c_ae_");
		immutable entType = doir.core.strings.intern(*state.strings, "std.meta.entity");
		immutable doir.core.strings.StringId[1] entArgs = [targetRef];
		if (doir.core.builders.pushCall(targetBlock, targetEntityId, entType, doir.core.strings.intern(*state.strings, "std.meta.entity_of"), entArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory obtaining `std.meta.entity` for active attribute hook");
	}

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	if (!fp.dynarray.pushBack(callArgs, targetEntityId)) return false;

	foreach (index, part; fp.dynarray.slice(rawParts)) {
		immutable paramType = parameters[index + 1];
		immutable emitted = emitPureComptimeArgForType(state, targetBlock, trimAttrSpaces(part), paramType);
		if (emitted == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, emitted))
			return false;
	}

	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable calleeId = doir.core.strings.intern(*state.strings, fp.string.slice(hookSym.doirName));
	if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, voidDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory invoking active attribute hook");
	return true;
}

private doir.core.strings.StringId emitPureComptimeArgForType(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, const(char)[] exprText, creek.types.TypeId targetType) @trusted {
	immutable targetKind = creek.types.typeOf(*state.types, targetType).kind;
	if (exprText.length == 0)
		return emitZeroComptimeValue(state, targetBlock, targetType);

	if (targetKind == creek.types.TypeKind.type_) {
		auto reparsedType = creek.syntax.grammar.parseInto(*state.grammar, *state.store, exprText, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
		if (reparsedType.ok) {
			immutable savedRoot = state.cstRoot;
			state.cstRoot = reparsedType.root;
			immutable tnNode = creek.emit_types.findDirectChild(state, reparsedType.root, state.grammar.rules.typeName);
			immutable resolved = creek.emit_types.resolveTypeName(state, tnNode, 0);
			state.cstRoot = savedRoot;
			if (resolved != creek.types.invalidType)
				return creek.types.ensureDoirType(*state.types, resolved, state.typesBlock, *state.strings);
		}
		cast(void) creek.emit_state.failEmit(state, "invalid type argument in attribute");
		return doir.core.strings.refused;
	}

	if (targetKind == creek.types.TypeKind.doirType && fp.string.slice(creek.types.typeOf(*state.types, targetType).doirName) == "std.null_terminated_string") {
		fp.string.String decoded;
		scope(exit) fp.string.free(decoded);
		if (!decodeStringText(state, exprText, decoded)) {
			cast(void) creek.emit_state.failEmit(state, "expected string literal for `std.null_terminated_string` attribute argument");
			return doir.core.strings.refused;
		}
		immutable litName = creek.emit_state.freshName(state, "_c_as_");
		immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
		immutable litId = doir.core.strings.intern(*state.strings, fp.string.slice(decoded));
		if (doir.core.builders.pushConstant(targetBlock, litName, cstrType, doir.core.components.ast.bytesConstant(litId)) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return litName;
	}

	auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, exprText, creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!reparsed.ok) {
		cast(void) creek.emit_state.failEmit(state, "syntax error in attribute argument expression");
		return doir.core.strings.refused;
	}
	immutable savedRoot = state.cstRoot;
	immutable savedBlock = state.activeBlock.block;
	immutable savedPure = state.emitPureComptime;
	immutable savedInFn = state.inFunction;
	state.cstRoot = reparsed.root;
	state.activeBlock = targetBlock;
	state.emitPureComptime = true;
	state.inFunction = false;
	scope(exit) {
		state.cstRoot = savedRoot;
		state.activeBlock.block = savedBlock;
		state.emitPureComptime = savedPure;
		state.inFunction = savedInFn;
	}

	auto folded = creek.emit_types.evaluateConstantExpr(state, reparsed.root, 0);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		immutable isNeg = creek.types.isSignedKind(targetKind) && !folded.isUnsigned && folded.signedValue < 0;
		immutable ulong mag = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
		return creek.emit_state.emitRuntimeInteger(state, targetType, mag, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
	}
	if (folded.kind == creek.emit_types.ConstantKind.floating)
		return creek.emit_state.emitRuntimeFloat(state, targetType, folded.floatValue, folded.rawFloatText);
	if (folded.kind == creek.emit_types.ConstantKind.stringBytes)
		return creek.emit_state.emitRuntimeString(state, fp.string.slice(folded.textValue));

	immutable emitted = creek.emit_expr.emitRvalue(state, reparsed.root, 0);
	if (!emitted.valid) return doir.core.strings.refused;
	return creek.emit_state.emitConvertValue(state, emitted, targetType);
}

private doir.core.strings.StringId emitZeroComptimeValue(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, creek.types.TypeId targetType) {
	immutable kind = creek.types.typeOf(*state.types, targetType).kind;
	immutable savedBlock = state.activeBlock.block;
	immutable savedPure = state.emitPureComptime;
	immutable savedInFn = state.inFunction;
	state.activeBlock = targetBlock;
	state.emitPureComptime = true;
	state.inFunction = false;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.emitPureComptime = savedPure;
		state.inFunction = savedInFn;
	}
	if (kind == creek.types.TypeKind.doirType && fp.string.slice(creek.types.typeOf(*state.types, targetType).doirName) == "std.null_terminated_string") {
		immutable litName = creek.emit_state.freshName(state, "_c_as_");
		immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
		immutable emptyId = doir.core.strings.intern(*state.strings, "");
		if (doir.core.builders.pushConstant(targetBlock, litName, cstrType, doir.core.components.ast.bytesConstant(emptyId)) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return litName;
	}
	if (creek.types.isFloatKind(kind))
		return creek.emit_state.emitRuntimeFloat(state, targetType, 0.0);
	if (kind == creek.types.TypeKind.pointer) {
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
		immutable nullName = creek.emit_state.freshName(state, "_c_an_");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(targetBlock, nullName, ptrDoir, doir.core.strings.intern(*state.strings, "std.pointers.null"), emptyArgs[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return nullName;
	}
	return creek.emit_state.emitRuntimeInteger(state, targetType, 0UL, creek.emit_state.SignKind.positive);
}


// --- internal helpers: ECRS emission primitives ------------------------------

private doir.core.builders.BlockBuilder emitAttrTargetBlock(ref creek.emit_state.EmitState state, creek.types.AttrTarget targetKind) {
	if (state.inFunction && (targetKind == creek.types.AttrTarget.statement || targetKind == creek.types.AttrTarget.block
		|| targetKind == creek.types.AttrTarget.variable || targetKind == creek.types.AttrTarget.param))
		return state.activeBlock;
	return state.rootBlock;
}

private bool emitEcrsMark(ref creek.emit_state.EmitState state, doir.core.strings.StringId targetRef, AttrTargetForm targetForm, doir.core.strings.StringId attrDoirId) {
	auto targetBlock = state.inFunction ? state.activeBlock : state.rootBlock;
	immutable entType = doir.core.strings.intern(*state.strings, "std.meta.entity");
	immutable entityOfId = doir.core.strings.intern(*state.strings, "std.meta.entity_of");
	doir.core.strings.StringId targetEnt = targetRef;
	if (targetForm == AttrTargetForm.declarationRef) {
		targetEnt = creek.emit_state.freshName(state, "_c_ate_");
		immutable doir.core.strings.StringId[1] tgtArgs = [targetRef];
		if (doir.core.builders.pushCall(targetBlock, targetEnt, entType, entityOfId, tgtArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory resolving target entity for marker attribute");
	}
	immutable attrEnt = creek.emit_state.freshName(state, "_c_aet_");
	immutable doir.core.strings.StringId[1] ofArgs = [attrDoirId];
	immutable doir.core.strings.StringId[2] markArgs = [targetEnt, attrEnt];
	if (doir.core.builders.pushCall(targetBlock, attrEnt, entType, entityOfId, ofArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, entType, doir.core.strings.intern(*state.strings, "std.meta.attributes.mark"), markArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `std.meta.attributes.mark`");
	return true;
}

private bool emitEcrsSet(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, doir.core.strings.StringId targetRef, AttrTargetForm targetForm, doir.core.strings.StringId attrDoirId, doir.core.strings.StringId valName) {
	immutable entType = doir.core.strings.intern(*state.strings, "std.meta.entity");
	immutable entityOfId = doir.core.strings.intern(*state.strings, "std.meta.entity_of");
	doir.core.strings.StringId targetEnt = targetRef;
	if (targetForm == AttrTargetForm.declarationRef) {
		targetEnt = creek.emit_state.freshName(state, "_c_ate_");
		immutable doir.core.strings.StringId[1] tgtArgs = [targetRef];
		if (doir.core.builders.pushCall(targetBlock, targetEnt, entType, entityOfId, tgtArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory resolving target entity for data attribute");
	}
	immutable attrEnt = creek.emit_state.freshName(state, "_c_aet_");
	immutable doir.core.strings.StringId[1] ofArgs = [attrDoirId];
	immutable doir.core.strings.StringId[3] setArgs = [targetEnt, attrEnt, valName];
	if (doir.core.builders.pushCall(targetBlock, attrEnt, entType, entityOfId, ofArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, attrDoirId, doir.core.strings.intern(*state.strings, "std.meta.attributes.set"), setArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `std.meta.attributes.set`");
	return true;
}

private bool emitEcrsAttrOnTarget(ref creek.emit_state.EmitState state, const(char)[] doirAttrPath, const(char)[] argsSlice, bool hasArgs, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if (targetRef == doir.core.strings.unnamed) return true;
	immutable attrDoirId = doir.core.strings.intern(*state.strings, doirAttrPath);
	if (!hasArgs || argsSlice.length == 0)
		return emitEcrsMark(state, targetRef, targetForm, attrDoirId);

	auto targetBlock = state.inFunction ? state.activeBlock : state.rootBlock;
	fp.dynarray.DynamicArray!(const(char)[]) parts;
	scope(exit) fp.dynarray.free(parts);
	splitTopLevelCommas(argsSlice, parts);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds;
	scope(exit) fp.dynarray.free(argIds);
	foreach (part; fp.dynarray.slice(parts)) {
		immutable emitted = emitGenericEcrsArg(state, targetBlock, trimAttrSpaces(part));
		if (emitted == doir.core.strings.refused || !fp.dynarray.pushBack(argIds, emitted))
			return false;
	}
	immutable valName = creek.emit_state.freshName(state, "_c_ecrs_");
	if (doir.core.builders.pushCall(targetBlock, valName, attrDoirId, attrDoirId, fp.dynarray.slice(argIds)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory constructing DOIR ECRS attribute value");
	return emitEcrsSet(state, targetBlock, targetRef, targetForm, attrDoirId, valName);
}

private doir.core.strings.StringId emitGenericEcrsArg(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, const(char)[] text) @trusted {
	if (text.length >= 2 && text[0] == '"') {
		fp.string.String decoded;
		scope(exit) fp.string.free(decoded);
		if (decodeStringText(state, text, decoded)) {
			immutable litName = creek.emit_state.freshName(state, "_c_es_");
			immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
			immutable litId = doir.core.strings.intern(*state.strings, fp.string.slice(decoded));
			if (doir.core.builders.pushConstant(targetBlock, litName, cstrType, doir.core.components.ast.bytesConstant(litId)) != ecrs.registry.invalidEntity)
				return litName;
		}
	}
	return emitPureComptimeArgForType(state, targetBlock, text, creek.types.builtinType(*state.types, creek.types.TypeKind.int_));
}

private bool emitStringAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, doir.core.strings.StringId targetRef, AttrTargetForm targetForm, const(char)[] attrDoirName) @trusted {
	fp.string.String decoded;
	scope(exit) fp.string.free(decoded);
	if (argsSlice.length > 0 && !decodeStringText(state, argsSlice, decoded))
		return creek.emit_state.failEmit(state, "expected string literal argument for attribute");

	auto targetBlock = state.inFunction ? state.activeBlock : state.rootBlock;
	immutable litName = creek.emit_state.freshName(state, "_c_astr_");
	immutable valName = creek.emit_state.freshName(state, "_c_aval_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable attrDoir = doir.core.strings.intern(*state.strings, attrDoirName);
	immutable litId = doir.core.strings.intern(*state.strings, fp.string.slice(decoded));
	immutable doir.core.strings.StringId[1] ctorArgs = [litName];
	if (doir.core.builders.pushConstant(targetBlock, litName, cstrType, doir.core.components.ast.bytesConstant(litId)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(targetBlock, valName, attrDoir, attrDoir, ctorArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting string attribute");
	return emitEcrsSet(state, targetBlock, targetRef, targetForm, attrDoir, valName);
}

private bool emitU64Attr(ref creek.emit_state.EmitState state, doir.core.strings.StringId targetRef, AttrTargetForm targetForm, const(char)[] attrDoirName, ulong fieldValue) {
	auto targetBlock = state.inFunction ? state.activeBlock : state.rootBlock;
	immutable numName = creek.emit_state.freshName(state, "_c_anu_");
	immutable valName = creek.emit_state.freshName(state, "_c_aval_");
	immutable u64Type = doir.core.strings.intern(*state.strings, "creek.types.c_ulong");
	immutable attrDoir = doir.core.strings.intern(*state.strings, attrDoirName);
	immutable doir.core.strings.StringId[1] ctorArgs = [numName];
	if (doir.core.builders.pushConstant(targetBlock, numName, u64Type, doir.core.components.ast.integerConstant(fieldValue)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(targetBlock, valName, attrDoir, attrDoir, ctorArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting numeric attribute");
	return emitEcrsSet(state, targetBlock, targetRef, targetForm, attrDoir, valName);
}

private bool emitGnuVisibilityAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	fp.string.String vis;
	scope(exit) fp.string.free(vis);
	if (!decodeStringText(state, argsSlice, vis))
		return creek.emit_state.failEmit(state, "`[[gnu::visibility(...)]]` requires a string literal");
	const visSlice = fp.string.slice(vis);
	const(char)[] doirVis = null;
	if (visSlice == "hidden" || visSlice == "internal") doirVis = "std.symbols.visibility_hidden";
	else if (visSlice == "protected") doirVis = "std.symbols.visibility_protected";
	else if (visSlice == "default") doirVis = "std.symbols.visibility_default";
	else return creek.emit_state.failEmit(state, "unknown visibility value in `[[gnu::visibility(...)]]`");

	if ((targetKind == creek.types.AttrTarget.function_ || targetKind == creek.types.AttrTarget.variable) && targetForm == AttrTargetForm.declarationRef) {
		auto targetBlock = emitAttrTargetBlock(state, targetKind);
		immutable infer = doir.core.strings.intern(*state.strings, "_");
		immutable doir.core.strings.StringId[2] visArgs = [targetRef, doir.core.strings.intern(*state.strings, doirVis)];
		cast(void) doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_visibility"), visArgs[]);
	}
	return emitStringAttr(state, argsSlice, targetRef, targetForm, "creek.attr.gnu_visibility");
}

private bool emitGnuAliasAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	fp.string.String aliasName;
	scope(exit) fp.string.free(aliasName);
	if (!decodeStringText(state, argsSlice, aliasName) || fp.string.size(aliasName) == 0)
		return creek.emit_state.failEmit(state, "`[[gnu::alias(...)]]` requires a non-empty string literal");
	if ((targetKind == creek.types.AttrTarget.function_ || (targetKind == creek.types.AttrTarget.variable && !state.inFunction))
		&& targetForm == AttrTargetForm.declarationRef) {
		auto targetBlock = emitAttrTargetBlock(state, targetKind);
		immutable litName = creek.emit_state.freshName(state, "_c_al_");
		immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
		immutable aliasId = doir.core.strings.intern(*state.strings, fp.string.slice(aliasName));
		immutable infer = doir.core.strings.intern(*state.strings, "_");
		immutable doir.core.strings.StringId[2] alArgs = [targetRef, litName];
		if (doir.core.builders.pushConstant(targetBlock, litName, cstrType, doir.core.components.ast.bytesConstant(aliasId)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_alias"), alArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting `gnu::alias`");
	}
	return emitStringAttr(state, argsSlice, targetRef, targetForm, "creek.attr.gnu_alias");
}

private bool emitGnuUsedAttr(ref creek.emit_state.EmitState state, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	if ((targetKind == creek.types.AttrTarget.function_ || (targetKind == creek.types.AttrTarget.variable && !state.inFunction))
		&& targetForm == AttrTargetForm.declarationRef) {
		auto targetBlock = emitAttrTargetBlock(state, targetKind);
		immutable infer = doir.core.strings.intern(*state.strings, "_");
		immutable doir.core.strings.StringId[1] usedArgs = [targetRef];
		if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.mark_used"), usedArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting `gnu::used`");
	}
	return emitEcrsMark(state, targetRef, targetForm, doir.core.strings.intern(*state.strings, "creek.attr.gnu_used"));
}

private bool emitGnuSectionAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	fp.string.String secName;
	scope(exit) fp.string.free(secName);
	if (!decodeStringText(state, argsSlice, secName) || fp.string.size(secName) == 0)
		return creek.emit_state.failEmit(state, "`[[gnu::section(...)]]` requires a non-empty string literal");
	if ((targetKind == creek.types.AttrTarget.function_ || (targetKind == creek.types.AttrTarget.variable && !state.inFunction))
		&& targetForm == AttrTargetForm.declarationRef) {
		auto targetBlock = emitAttrTargetBlock(state, targetKind);
		immutable litName = creek.emit_state.freshName(state, "_c_sec_");
		immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
		immutable secId = doir.core.strings.intern(*state.strings, fp.string.slice(secName));
		immutable infer = doir.core.strings.intern(*state.strings, "_");
		const hook = targetKind == creek.types.AttrTarget.function_ ? "creek.symbols.set_func_section" : "creek.symbols.set_data_section";
		immutable doir.core.strings.StringId[2] secArgs = [targetRef, litName];
		if (doir.core.builders.pushConstant(targetBlock, litName, cstrType, doir.core.components.ast.bytesConstant(secId)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, hook), secArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting `gnu::section`");
	}
	return emitStringAttr(state, argsSlice, targetRef, targetForm, "creek.attr.gnu_section");
}

private bool emitGnuInitPrioAttr(ref creek.emit_state.EmitState state, bool isConstructor, const(char)[] argsSlice, bool hasArgs, creek.types.AttrTarget targetKind, doir.core.strings.StringId targetRef, AttrTargetForm targetForm) @trusted {
	long priority = 65_535;
	if (hasArgs && argsSlice.length > 0) {
		immutable folded = evalConstantIntText(state, argsSlice);
		if (!folded.ok)
			return creek.emit_state.failEmit(state, "`[[gnu::constructor]]`/`[[gnu::destructor]]` priority must be an integer constant");
		priority = folded.value;
	}
	auto targetBlock = emitAttrTargetBlock(state, targetKind);
	immutable prioName = creek.emit_state.freshName(state, "_c_aprio_");
	immutable valName = creek.emit_state.freshName(state, "_c_aval_");
	immutable i32Type = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable attrDoir = doir.core.strings.intern(*state.strings, isConstructor ? "creek.attr.gnu_constructor" : "creek.attr.gnu_destructor");
	immutable doir.core.strings.StringId[1] ctorArgs = [prioName];
	if (doir.core.builders.pushConstant(targetBlock, prioName, i32Type, doir.core.components.ast.integerConstant(cast(ulong) priority)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(targetBlock, valName, attrDoir, attrDoir, ctorArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting constructor/destructor attribute");
	if (targetKind == creek.types.AttrTarget.function_ && targetForm == AttrTargetForm.declarationRef) {
		immutable hostPrio = creek.emit_state.freshName(state, "_c_hprio_");
		immutable prioType = doir.core.strings.intern(*state.strings, "std.i32");
		immutable prioVal = isConstructor ? cast(ulong) priority : cast(ulong) priority;
		immutable constVal = isConstructor
			? doir.core.components.ast.integerConstant(prioVal)
			: doir.core.components.ast.negativeIntegerConstant(prioVal);
		if (doir.core.builders.pushConstant(targetBlock, hostPrio, prioType, constVal) != ecrs.registry.invalidEntity) {
			immutable infer = doir.core.strings.intern(*state.strings, "_");
			immutable doir.core.strings.StringId[2] initArgs = [targetRef, hostPrio];
			cast(void) doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_initialization_priority"), initArgs[]);
		}
	}
	return emitEcrsSet(state, targetBlock, targetRef, targetForm, attrDoir, valName);
}


// --- internal helpers: lexical lookup & string utilities ---------------------

private ResolvedAttrDecl lookupAttrDeclUnqualified(ref creek.emit_state.EmitState state, const(char)[] name) {
	ResolvedAttrDecl found;
	immutable tagId = creek.emit_state.lookupTag(state, name);
	if (tagId != creek.types.invalidType) {
		const spec = creek.types.typeOf(*state.types, tagId).attrSpec;
		if (spec.kind != creek.types.AttrDeclKind.none) {
			found.spec = spec;
			found.recordType = tagId;
			return found;
		}
		found.foundUnmarked = true;
	}
	immutable tdId = creek.emit_state.lookupTypedef(state, name);
	if (tdId != creek.types.invalidType) {
		const spec = creek.types.typeOf(*state.types, tdId).attrSpec;
		if (spec.kind != creek.types.AttrDeclKind.none) {
			found.spec = spec;
			found.recordType = tdId;
			found.foundUnmarked = false;
			return found;
		}
		found.foundUnmarked = true;
	}
	const sym = creek.emit_state.lookupSymbol(state, name);
	if (sym !is null) {
		if (sym.attrSpec.kind != creek.types.AttrDeclKind.none) {
			found.spec = sym.attrSpec;
			found.hookSym = sym;
			found.foundUnmarked = false;
			return found;
		}
		found.foundUnmarked = true;
	}
	return found;
}

private ResolvedAttrDecl lookupAttrDeclInNamespace(ref const creek.emit_state.EmitState state, size_t nsIndex, const(char)[] leaf) {
	ResolvedAttrDecl found;
	if (nsIndex >= fp.dynarray.size(state.namespaces)) return found;
	const ns = &fp.dynarray.slice(state.namespaces)[nsIndex];
	foreach (ref tag; fp.dynarray.slice(ns.tags)) {
		if (fp.string.slice(tag.name) != leaf) continue;
		const spec = creek.types.typeOf(*state.types, tag.typeId).attrSpec;
		if (spec.kind != creek.types.AttrDeclKind.none) {
			found.spec = spec;
			found.recordType = tag.typeId;
			return found;
		}
		found.foundUnmarked = true;
	}
	foreach (ref td; fp.dynarray.slice(ns.typedefs)) {
		if (fp.string.slice(td.name) != leaf) continue;
		const spec = creek.types.typeOf(*state.types, td.typeId).attrSpec;
		if (spec.kind != creek.types.AttrDeclKind.none) {
			found.spec = spec;
			found.recordType = td.typeId;
			found.foundUnmarked = false;
			return found;
		}
		found.foundUnmarked = true;
	}
	foreach (symIdx, ref sym; fp.dynarray.slice(ns.symbols)) {
		if (fp.string.slice(sym.name) != leaf) continue;
		if (sym.attrSpec.kind != creek.types.AttrDeclKind.none) {
			found.spec = sym.attrSpec;
			found.hookSym = &fp.dynarray.slice(ns.symbols)[symIdx];
			found.foundUnmarked = false;
			return found;
		}
		found.foundUnmarked = true;
	}
	return found;
}

private bool resolveEcrsAttrTypeName(ref creek.emit_state.EmitState state, const(char)[] text, ref fp.string.String doirPathOut) {
	if (creek.emit_ns.resolveDoirPassthroughPath(state, text, doirPathOut))
		return true;
	creek.types.TypeId foundType = creek.emit_state.lookupTypedef(state, text);
	if (foundType == creek.types.invalidType) foundType = creek.emit_state.lookupTag(state, text);
	if (foundType != creek.types.invalidType) {
		immutable doirId = creek.types.ensureDoirType(*state.types, foundType, state.typesBlock, *state.strings);
		if (doirId != doir.core.strings.refused)
			return fp.string.concatenate(doirPathOut, doir.core.strings.text(*state.strings, doirId));
	}
	const sym = creek.emit_state.lookupSymbol(state, text);
	if (sym !is null && sym.kind == creek.emit_state.SymbolKind.doirSymbol && fp.string.size(sym.doirName) > 0)
		return fp.string.concatenate(doirPathOut, fp.string.slice(sym.doirName));
	return false;
}

private bool failUnmarkedAttr(ref creek.emit_state.EmitState state, const(char)[] rawTok) {
	fp.string.String message;
	scope(exit) fp.string.free(message);
	cast(void) fp.string.append(message, "attribute `", rawTok, "` was not declared with `[[creek::attribute]]`");
	return creek.emit_state.failEmit(state, fp.string.slice(message));
}

private bool hasAppliedAttr(const(AppliedAttrKey)[] applied, creek.types.TypeId recType, const(creek.emit_state.SymbolEntry)* hookSym) @safe {
	foreach (ref item; applied) {
		if (recType != creek.types.invalidType && item.recordType == recType) return true;
		if (hookSym !is null && item.hookSym is hookSym) return true;
	}
	return false;
}

private struct FoldedInt {
	long value = 0;
	bool ok = false;
}

private size_t evaluateAlignedBytes(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs) @trusted {
	if (!hasArgs || argsSlice.length == 0) return 16; // GCC default max fundamental alignment on x86-64.
	immutable folded = evalConstantIntText(state, argsSlice);
	if (!folded.ok || folded.value <= 0) return 0;
	return cast(size_t) folded.value;
}

private FoldedInt evalConstantIntText(ref creek.emit_state.EmitState state, const(char)[] text) @trusted {
	auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, text, creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!reparsed.ok) return FoldedInt.init;
	immutable savedRoot = state.cstRoot;
	state.cstRoot = reparsed.root;
	auto folded = creek.emit_types.evaluateConstantExpr(state, reparsed.root, 0);
	state.cstRoot = savedRoot;
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind != creek.emit_types.ConstantKind.integer) return FoldedInt.init;
	return FoldedInt(folded.signedValue, true);
}

private bool decodeStringText(ref creek.emit_state.EmitState state, const(char)[] text, ref fp.string.String output) @trusted {
	auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, text, creek.syntax.grammar.GrammarEntry.standaloneExpression);
	if (!reparsed.ok) return false;
	immutable savedRoot = state.cstRoot;
	state.cstRoot = reparsed.root;
	immutable ok = creek.emit_types.decodeAdjacentStrings(state, reparsed.root, output);
	state.cstRoot = savedRoot;
	return ok;
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting reparsed `argument_expression` CST nodes
private void collectArgExprs(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.argumentExpression) {
		cast(void) fp.dynarray.pushBack(output, node);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectArgExprs(state, child, output, depth + 1);
}

/// Returns true when `attrs` contains a C23 `[[noreturn]]`, `[[_Noreturn]]`, or GNU `[[gnu::noreturn]]` attribute.
package bool hasNoreturnAttr(const(RawAttribute)[] attrs) @safe {
	foreach (ref item; attrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		const bare = stripDoubleUnderscores(token);
		if (bare == "noreturn" || bare == "_Noreturn") return true;
		if (fp.string.startsWith(token, "gnu::")) {
			const gnuLeaf = stripDoubleUnderscores(token[5 .. $]);
			if (gnuLeaf == "noreturn") return true;
		}
	}
	return false;
}

/// Returns true when `attrs` contains a GNU `[[gnu::alias(...)]]` attribute.
package bool hasGnuAliasAttr(const(RawAttribute)[] attrs) @safe {
	foreach (ref item; attrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		if (fp.string.startsWith(token, "gnu::") && stripDoubleUnderscores(token[5 .. $]) == "alias")
			return true;
		if (stripDoubleUnderscores(token) == "alias")
			return true;
	}
	return false;
}

/// Returns true when `attrs` contains a C23 `[[nodiscard]]` or GNU `[[gnu::warn_unused_result]]` attribute.
package bool hasNodiscardAttr(const(RawAttribute)[] attrs) @safe {
	foreach (ref item; attrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		const bare = stripDoubleUnderscores(token);
		if (bare == "nodiscard") return true;
		if (fp.string.startsWith(token, "gnu::") && stripDoubleUnderscores(token[5 .. $]) == "warn_unused_result")
			return true;
	}
	return false;
}

/// Returns true when `attrs` contains a C23 `[[deprecated]]` or GNU `[[gnu::deprecated]]` attribute.
package bool hasDeprecatedAttr(const(RawAttribute)[] attrs) @safe {
	foreach (ref item; attrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		const bare = stripDoubleUnderscores(token);
		if (bare == "deprecated") return true;
		if (fp.string.startsWith(token, "gnu::") && stripDoubleUnderscores(token[5 .. $]) == "deprecated")
			return true;
	}
	return false;
}

/// Returns true when `attrs` contains `[[maybe_unused]]` or `[[gnu::unused]]`.
package bool hasMaybeUnusedAttr(const(RawAttribute)[] attrs) @safe {
	foreach (ref item; attrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		const bare = stripDoubleUnderscores(token);
		if (bare == "maybe_unused") return true;
		if (fp.string.startsWith(token, "gnu::") && stripDoubleUnderscores(token[5 .. $]) == "unused")
			return true;
	}
	return false;
}

/// Returns true when `attrs` contains `[[gnu::always_inline]]`.
package bool hasAlwaysInlineAttr(const(RawAttribute)[] attrs) @safe {
	foreach (ref item; attrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		if (fp.string.startsWith(token, "gnu::") && stripDoubleUnderscores(token[5 .. $]) == "always_inline")
			return true;
	}
	return false;
}

/// Returns true when `attrs` contains `[[gnu::noinline]]`.
package bool hasNoinlineAttr(const(RawAttribute)[] attrs) @safe {
	foreach (ref item; attrs) {
		const token = stripLeadingColons(fp.string.slice(item.token));
		if (fp.string.startsWith(token, "gnu::") && stripDoubleUnderscores(token[5 .. $]) == "noinline")
			return true;
	}
	return false;
}

private bool isStandardC23AttrName(const(char)[] name) @safe {
	return name == "nodiscard" || name == "deprecated" || name == "fallthrough"
		|| name == "maybe_unused" || name == "noreturn" || name == "_Noreturn"
		|| name == "unsequenced" || name == "reproducible";
}

private fp.string.String compactAttrToken(const(char)[] raw) {
	fp.string.String output;
	foreach (byteChar; raw) {
		if (byteChar == ' ' || byteChar == '\t' || byteChar == '\r' || byteChar == '\n') continue;
		immutable char[1] one = [byteChar];
		if (!fp.string.concatenate(output, one[])) {
			fp.string.free(output);
			return fp.string.String.init;
		}
	}
	return output;
}

private const(char)[] stripLeadingColons(const(char)[] text) @safe {
	return fp.string.startsWith(text, "::") ? text[2 .. $] : text;
}

private const(char)[] stripDoubleUnderscores(const(char)[] text) @safe {
	if (text.length > 4 && text[0] == '_' && text[1] == '_' && text[$ - 1] == '_' && text[$ - 2] == '_')
		return text[2 .. $ - 2];
	return text;
}

private const(char)[] trimAttrSpaces(const(char)[] text) @safe {
	size_t start = 0;
	while (start < text.length && (text[start] == ' ' || text[start] == '\t' || text[start] == '\r' || text[start] == '\n')) ++start;
	size_t end = text.length;
	while (end > start && (text[end - 1] == ' ' || text[end - 1] == '\t' || text[end - 1] == '\r' || text[end - 1] == '\n')) --end;
	return text[start .. end];
}

private size_t findLastScopeSep(const(char)[] text) @safe {
	size_t found = fp.pointer.notFound;
	for (size_t index = 0; index + 1 < text.length; ++index)
		if (text[index] == ':' && text[index + 1] == ':') found = index;
	return found;
}

private size_t findFirstTopLevelComma(const(char)[] text) @safe {
	size_t depth = 0;
	char quote = '\0';
	for (size_t index = 0; index < text.length; ++index) {
		immutable byteChar = text[index];
		if (quote != '\0') {
			if (byteChar == '\\' && index + 1 < text.length) ++index;
			else if (byteChar == quote) quote = '\0';
			continue;
		}
		if (byteChar == '"' || byteChar == '\'') quote = byteChar;
		else if (byteChar == '(' || byteChar == '[' || byteChar == '{') ++depth;
		else if ((byteChar == ')' || byteChar == ']' || byteChar == '}') && depth > 0) --depth;
		else if (byteChar == ',' && depth == 0) return index;
	}
	return fp.pointer.notFound;
}

private void splitTopLevelCommas(const(char)[] text, ref fp.dynarray.DynamicArray!(const(char)[]) output) {
	size_t start = 0;
	size_t depth = 0;
	char quote = '\0';
	for (size_t index = 0; index < text.length; ++index) {
		immutable byteChar = text[index];
		if (quote != '\0') {
			if (byteChar == '\\' && index + 1 < text.length) ++index;
			else if (byteChar == quote) quote = '\0';
			continue;
		}
		if (byteChar == '"' || byteChar == '\'') quote = byteChar;
		else if (byteChar == '(' || byteChar == '[' || byteChar == '{') ++depth;
		else if ((byteChar == ')' || byteChar == ']' || byteChar == '}') && depth > 0) --depth;
		else if (byteChar == ',' && depth == 0) {
			cast(void) fp.dynarray.pushBack(output, text[start .. index]);
			start = index + 1;
		}
	}
	if (start <= text.length)
		cast(void) fp.dynarray.pushBack(output, text[start .. $]);
}

private bool splitDesignatedArg(const(char)[] part, ref const(char)[] fieldNameOut, ref const(char)[] exprTextOut) @safe {
	if (part.length < 3 || part[0] != '.') return false;
	size_t eqPos = fp.pointer.notFound;
	for (size_t index = 1; index < part.length; ++index) {
		if (part[index] == '=') { eqPos = index; break; }
	}
	if (eqPos == fp.pointer.notFound) return false;
	fieldNameOut = trimAttrSpaces(part[1 .. eqPos]);
	exprTextOut = trimAttrSpaces(part[eqPos + 1 .. $]);
	return fieldNameOut.length > 0 && exprTextOut.length > 0;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// C23 `[[...]]` and GNU `__attribute__((...))` normalize cleanly into `RawAttribute` entries.
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek), "grammar loads");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "types initialize");
	auto root = doir.core.builders.createRoot(store);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "state initializes");

	const snippet = "[[my::range(.min = 1, .max = 99)]] __attribute__((__packed__, __aligned__(16))) struct S { int x; };";
	auto parsed = creek.syntax.grammar.parseInto(grammar, store, snippet);
	assert(parsed.ok, "attributed struct parses");
	state.cstRoot = parsed.root;
	immutable ext = creek.emit_types.findDirectChild(state, parsed.root, grammar.rules.externalDeclaration);
	immutable declaration = creek.emit_types.findDirectChild(state, ext, grammar.rules.declaration);
	fp.dynarray.DynamicArray!RawAttribute raw;
	scope(exit) freeRawAttributes(raw);
	collectAttributes(state, declaration, raw);
	assert(fp.dynarray.size(raw) == 3, "collected C23 + 2 normalized GNU attributes");
	assert(fp.string.slice(raw[0].token) == "my::range", "C23 qualified attribute token preserved");
	assert(fp.string.slice(raw[1].token) == "gnu::packed", "GNU __packed__ normalized");
	assert(fp.string.slice(raw[2].token) == "gnu::aligned", "GNU __aligned__ normalized");
	immutable hints = extractLayoutHints(state, fp.dynarray.slice(raw));
	assert(hints.isPacked, "packed layout hint extracted from GNU attributes");
	assert(hints.alignBytes == 16, "alignment layout hint extracted from GNU attributes");
}
