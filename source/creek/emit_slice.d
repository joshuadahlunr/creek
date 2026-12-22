/// Creek `enum union` tagged sum types, embedded `creek::Option`/`creek::Result` prelude, first-class runtime slices `T[]`, and runtime range-based `for` loops (`CK-EnumUnion`, `CK-Slice`, `CK-RangeFor`).
module creek.emit_slice;

static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_init;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_operator;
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
static import fp.string.numbers;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public types & constants ------------------------------------------------

/// Embedded Creek stdlib defining `creek::Option(T)` and `creek::Result(T, E)` in pure Creek.
enum string creekStdlibSource = import("creek_stdlib.ck");

/// Whether a runtime slice comparison computes `==` or `!=` (`CK-Slice`).
enum SliceCompareKind : ubyte {
	equal = 0, /// Element-wise equality (`a == b`).
	notEqual = 1, /// Element-wise inequality (`a != b`).
}


// --- embedded stdlib (`creek::Option`, `creek::Result`) ----------------------

/// Lazily parses and lowers embedded `doir/creek_stdlib.ck` (`creek::Option`, `creek::Result`) into `state` once.
///
/// Params:
///   state = Emitter state.
///
/// Returns: True on success, or false on parse or lowering failure.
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
/// assert(ensureCreekStdlibLoaded(state));
/// ---
private struct StdlibMountGuard {
	ecrs.registry.EntityId cstRoot;
	size_t currentNamespace;
	bool inFunction;
	bool inTypeBody;
	bool inExportedScope;
	ecrs.registry.EntityId activeBlock;
	bool blockTerminated;
	bool deducingReturnType;
	bool inComptimeExpr;
	bool emitPureComptime;
	bool inParameterizedFn;
	size_t comptimeScopeFloor;
	creek.types.TypeId expectedTargetType;
}

private StdlibMountGuard beginStdlibMount(ref creek.emit_state.EmitState state, ecrs.registry.EntityId stdlibRoot) {
	immutable saved = StdlibMountGuard(
		state.cstRoot, state.currentNamespace, state.inFunction, state.inTypeBody, state.inExportedScope,
		state.activeBlock.block, state.blockTerminated, state.deducingReturnType, state.inComptimeExpr,
		state.emitPureComptime, state.inParameterizedFn, state.comptimeScopeFloor, state.expectedTargetType,
	);
	state.cstRoot = stdlibRoot;
	state.currentNamespace = 0;
	state.inFunction = false;
	state.inTypeBody = false;
	state.inExportedScope = false;
	state.activeBlock = state.rootBlock;
	state.blockTerminated = false;
	state.deducingReturnType = false;
	state.inComptimeExpr = false;
	state.emitPureComptime = false;
	state.inParameterizedFn = false;
	state.comptimeScopeFloor = 0;
	state.expectedTargetType = creek.types.invalidType;
	return saved;
}

private void endStdlibMount(ref creek.emit_state.EmitState state, ref const StdlibMountGuard saved) {
	state.cstRoot = saved.cstRoot;
	state.currentNamespace = saved.currentNamespace;
	state.inFunction = saved.inFunction;
	state.inTypeBody = saved.inTypeBody;
	state.inExportedScope = saved.inExportedScope;
	state.activeBlock.block = saved.activeBlock;
	state.blockTerminated = saved.blockTerminated;
	state.deducingReturnType = saved.deducingReturnType;
	state.inComptimeExpr = saved.inComptimeExpr;
	state.emitPureComptime = saved.emitPureComptime;
	state.inParameterizedFn = saved.inParameterizedFn;
	state.comptimeScopeFloor = saved.comptimeScopeFloor;
	state.expectedTargetType = saved.expectedTargetType;
}

/// Lazily parses and emits the embedded `creek_stdlib.ck` prelude once per emit session.
///
/// Params:
///   state = Emitter state.
///
/// Returns: `true` if `creek::Option`, `creek::Result`, and slice helpers are mounted in `state`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!ensureCreekStdlibLoaded(state));
/// ---
bool ensureCreekStdlibLoaded(ref creek.emit_state.EmitState state) @trusted {
	if (state.stdlibLoaded) return true;
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek) return false;
	state.stdlibLoaded = true;
	auto parsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, creekStdlibSource);
	if (!parsed.ok) {
		state.stdlibLoaded = false;
		return creek.emit_state.failEmit(state, "internal error parsing embedded creek_stdlib.ck");
	}
	state.stdlibCstRoot = parsed.root;
	state.programBytes += creekStdlibSource.length;
	fp.dynarray.DynamicArray!(creek.emit_state.ScopeFrame) stashedScopes;
	scope(exit) fp.dynarray.free(stashedScopes);
	while (fp.dynarray.size(state.scopes) > 1) {
		immutable topIndex = fp.dynarray.size(state.scopes) - 1;
		if (!fp.dynarray.pushBack(stashedScopes, state.scopes[topIndex])) {
			state.stdlibLoaded = false;
			return creek.emit_state.failEmit(state, "out of memory stashing scopes for creek stdlib");
		}
		state.scopes[topIndex] = creek.emit_state.ScopeFrame.init;
		fp.dynarray.removeAt(state.scopes, topIndex);
	}
	immutable saved = beginStdlibMount(state, parsed.root);
	scope(exit) {
		while (fp.dynarray.size(stashedScopes) > 0) {
			immutable stashTop = fp.dynarray.size(stashedScopes) - 1;
			cast(void) fp.dynarray.pushBack(state.scopes, stashedScopes[stashTop]);
			stashedScopes[stashTop] = creek.emit_state.ScopeFrame.init;
			fp.dynarray.removeAt(stashedScopes, stashTop);
		}
		endStdlibMount(state, saved);
	}
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, parsed.root)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.externalDeclaration) {
			if (!creek.emit_stmt.emitExternalDeclarationNode(state, child)) return false;
		}
	}
	return true;
}

/// Instantiates `creek::Option(elemType)` using the lazily loaded pure-Creek `creek_stdlib.ck` prelude.
///
/// Params:
///   state = Emitter state.
///   elemType = Concrete element `TypeId`.
///   depth = Recursion depth counter.
///
/// Returns: Canonical `TypeId` for `creek::Option(elemType)`, or `invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(instantiateCreekOption(state, creek.types.invalidType) == creek.types.invalidType);
/// ---
creek.types.TypeId instantiateCreekOption(ref creek.emit_state.EmitState state, creek.types.TypeId elemType, size_t depth = 0) @trusted {
	if (elemType == creek.types.invalidType || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	if (!ensureCreekStdlibLoaded(state)) return creek.types.invalidType;
	return creek.emit_comptime.instantiateUnaryTypeConstructor(state, "creek::Option", elemType, depth + 1);
}

/// Instantiates `creek::Result(okType, errType)` using the lazily loaded pure-Creek `creek_stdlib.ck` prelude.
package creek.types.TypeId instantiateCreekResult(ref creek.emit_state.EmitState state, creek.types.TypeId okType, creek.types.TypeId errType, size_t depth = 0) @trusted {
	if (okType == creek.types.invalidType || errType == creek.types.invalidType || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	if (!ensureCreekStdlibLoaded(state)) return creek.types.invalidType;
	immutable creek.types.TypeId[2] argTypes = [okType, errType];
	return creek.emit_comptime.instantiateTypeConstructorWithTypes(state, "creek::Result", argTypes[], depth + 1);
}


// --- `enum union` tagged sum types (`CK-EnumUnion`) --------------------------

// bounded: `creek.emit_state.maxEmitDepth`, lowering `enum union` definitions & methods
/// Resolves a Creek `enum_union_specifier` or `enum_union_definition` CST node into a tagged-union `TypeKind.record` `TypeId` (`CK-EnumUnion`).
///
/// Params:
///   state = Emitter state.
///   node = `enum_union_specifier` or `enum_union_definition` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Canonical `TypeId` of the tagged union, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(resolveEnumUnionSpecifier(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId resolveEnumUnionSpecifier(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek) {
		cast(void) creek.emit_state.failEmit(state, "`enum union` requires Creek dialect (CK-EnumUnion)");
		return creek.types.invalidType;
	}
	const rules = &state.grammar.rules;
	immutable hasBody = fp.string.contains(creek.emit_types.cstTrimmedText(state, node), "{");
	const tagName = extractEnumUnionTagName(state, node);
	if (!hasBody && tagName.length > 0) {
		immutable existing = creek.emit_state.lookupTag(state, tagName);
		if (existing != creek.types.invalidType) return existing;
	}

	creek.types.TypeId tagType = creek.types.invalidType;
	immutable typeSpecNode = creek.emit_types.findDirectChild(state, node, rules.enumTypeSpecifier);
	if (typeSpecNode != ecrs.registry.invalidEntity) {
		immutable specList = creek.emit_types.findDirectChild(state, typeSpecNode, rules.specifierQualifierList);
		if (specList != ecrs.registry.invalidEntity) {
			immutable resolvedSpec = creek.emit_types.resolveDeclSpecifiers(state, specList, depth + 1);
			if (!resolvedSpec.ok || !creek.types.isIntegerKind(creek.types.typeOf(*state.types, resolvedSpec.baseType).kind)) {
				cast(void) creek.emit_state.failEmit(state, "`enum union` underlying tag type must be an integer type");
				return creek.types.invalidType;
			}
			tagType = resolvedSpec.baseType;
		}
	}

	creek.types.TypeId recordId = creek.types.invalidType;
	bool newlyCreated = false;
	if (tagName.length > 0) {
		immutable existing = creek.emit_state.lookupTag(state, tagName);
		if (existing != creek.types.invalidType && !creek.types.typeOf(*state.types, existing).recordComplete)
			recordId = existing;
	}
	if (recordId == creek.types.invalidType) {
		recordId = creek.types.createRecord(*state.types, creek.types.RecordKind.struct_, tagName);
		if (recordId == creek.types.invalidType) return creek.types.invalidType;
		newlyCreated = true;
		creek.types.setRecordNamespace(*state.types, recordId, state.currentNamespace);
		creek.types.markTaggedUnion(*state.types, recordId, tagType);
		if (tagName.length > 0 && !creek.emit_state.registerTag(state, tagName, recordId))
			return creek.types.invalidType;
	} else {
		immutable existingTag = creek.types.typeOf(*state.types, recordId).tagEnumType;
		immutable effectiveTag = tagType != creek.types.invalidType ? tagType : existingTag;
		creek.types.markTaggedUnion(*state.types, recordId, effectiveTag);
	}
	if (state.hasPendingCxxTemplate && ((newlyCreated && tagName.length == 0) || state.pendingCxxTemplateExplicit)) {
		state.hasPendingCxxTemplate = false;
		if (!creek.types.setRecordCxxTemplate(*state.types, recordId, fp.string.slice(state.pendingCxxTemplateName), state.pendingCxxTemplateNs, fp.dynarray.slice(state.pendingCxxTemplateArgs)))
			return creek.types.invalidType;
	}
	if (!hasBody) return recordId;

	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) rawAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(rawAttrs);
	creek.emit_attr.collectAttributes(state, node, rawAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	if (!lowerEnumUnionBody(state, recordId, tagName, node, fp.dynarray.slice(rawAttrs), depth + 1))
		return creek.types.invalidType;
	return recordId;
}

/// Lowers a unit variant constructor value such as `Shape::Point` or `Option(int)::None` (`CK-EnumUnion`).
///
/// Params:
///   state = Emitter state.
///   unionType = Tagged-union `TypeId`.
///   variantIndex = Zero-based index into `typeOf(types, unionType).variants`.
///
/// Returns: Rvalue `EmittedValue` of type `unionType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(!emitTaggedVariantValue(state, creek.types.invalidType, 0).valid);
/// ---
creek.emit_state.EmittedValue emitTaggedVariantValue(ref creek.emit_state.EmitState state, creek.types.TypeId unionType, size_t variantIndex) @trusted {
	if (unionType == creek.types.invalidType || state.types is null)
		return creek.emit_state.EmittedValue.init;
	const info = &creek.types.typeOf(*state.types, unionType);
	if (!info.isTaggedUnion || variantIndex >= fp.dynarray.size(info.variants))
		return creek.emit_state.EmittedValue.init;
	const variant = &info.variants[variantIndex];
	if (variant.hasPayload) {
		cast(void) creek.emit_state.failEmit(state, "payload variant constructor requires a payload argument");
		return creek.emit_state.EmittedValue.init;
	}
	return buildTaggedUnionRvalue(state, unionType, variantIndex, doir.core.strings.unnamed);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `Variant(payload)` constructor call
/// Lowers a payload variant constructor call such as `Option(int)::Some(42)` or `Shape::Circle(2.5)` (`CK-EnumUnion`).
///
/// Params:
///   state = Emitter state.
///   unionType = Tagged-union `TypeId`.
///   variantIndex = Zero-based index into `typeOf(types, unionType).variants`.
///   argNodes = Call argument CST nodes (must have length 1).
///   depth = Recursion depth counter.
///
/// Returns: Rvalue `EmittedValue` of type `unionType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(!emitTaggedVariantCall(state, creek.types.invalidType, 0, null).valid);
/// ---
creek.emit_state.EmittedValue emitTaggedVariantCall(ref creek.emit_state.EmitState state, creek.types.TypeId unionType, size_t variantIndex, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (unionType == creek.types.invalidType || state.types is null || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	const info = &creek.types.typeOf(*state.types, unionType);
	if (!info.isTaggedUnion || variantIndex >= fp.dynarray.size(info.variants))
		return creek.emit_state.EmittedValue.init;
	immutable hasPay = info.variants[variantIndex].hasPayload;
	immutable payType = info.variants[variantIndex].payloadType;
	immutable isTuple = info.variants[variantIndex].isTuplePayload;
	immutable isVoidPay = info.variants[variantIndex].isVoidPayload;
	if (!hasPay) {
		if (isVoidPay && argNodes.length == 0)
			return buildTaggedUnionRvalue(state, unionType, variantIndex, doir.core.strings.unnamed);
		if (isVoidPay && argNodes.length == 1) {
			immutable voidArg = creek.emit_expr.emitExpression(state, argNodes[0], depth + 1);
			if (!voidArg.valid) return creek.emit_state.EmittedValue.init;
			if (!voidArg.isVoid && creek.types.typeOf(*state.types, voidArg.typeId).kind != creek.types.TypeKind.void_) {
				cast(void) creek.emit_state.failEmit(state, "`void`-payload variant constructor argument must have type `void`");
				return creek.emit_state.EmittedValue.init;
			}
			return buildTaggedUnionRvalue(state, unionType, variantIndex, doir.core.strings.unnamed);
		}
		cast(void) creek.emit_state.failEmit(state, "unit variant does not take a payload argument");
		return creek.emit_state.EmittedValue.init;
	}
	if (isTuple) {
		cast(void) creek.emit_state.failEmit(state, "inline-struct `enum union` variant requires braced syntax (e.g. `.Rect { .w = 3, .h = 4 }` or `Shape::Rect { .w = 3, .h = 4 }`)");
		return creek.emit_state.EmittedValue.init;
	}
	if (argNodes.length != 1) {
		cast(void) creek.emit_state.failEmit(state, "variant constructor expects exactly one payload argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable convertedPayload = emitTargetTypedVariantArg(state, payType, argNodes[0], depth + 1);
	if (convertedPayload == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	return buildTaggedUnionRvalue(state, unionType, variantIndex, convertedPayload);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering qualified `Shape::Rect { .w = 3, .h = 4 }` inline-struct variant constructors
/// Lowers a qualified inline-struct `enum union` variant constructor such as `Shape::Rect { .w = 3, .h = 4 }` (`CK-EnumUnion`).
///
/// Params:
///   state = Emitter state.
///   node = `qualified_variant_braced_expr` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Rvalue `EmittedValue` of the owning `enum union` type, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitQualifiedVariantBracedExpr(state, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitQualifiedVariantBracedExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || state.types is null || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	const rules = &state.grammar.rules;
	immutable bracedNode = creek.emit_types.findDirectChild(state, node, rules.bracedInitializer);
	if (bracedNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "malformed qualified braced variant constructor");
		return creek.emit_state.EmittedValue.init;
	}
	immutable nodeSpan = parse.cst.spanOf(*state.store, node);
	immutable bracedSpan = parse.cst.spanOf(*state.store, bracedNode);
	const fullText = parse.cst.textOf(*state.store, state.cstRoot, node);
	immutable prefixLen = bracedSpan.startByte > nodeSpan.startByte ? bracedSpan.startByte - nodeSpan.startByte : 0;
	if (prefixLen == 0 || prefixLen > fullText.length) {
		cast(void) creek.emit_state.failEmit(state, "malformed qualified braced variant constructor");
		return creek.emit_state.EmittedValue.init;
	}
	size_t start = 0;
	size_t end = prefixLen;
	while (start < end && (fullText[start] == ' ' || fullText[start] == '\t' || fullText[start] == '\n' || fullText[start] == '\r')) ++start;
	while (end > start && (fullText[end - 1] == ' ' || fullText[end - 1] == '\t' || fullText[end - 1] == '\n' || fullText[end - 1] == '\r')) --end;
	const qualName = fullText[start .. end];
	const sym = creek.emit_state.lookupSymbol(state, qualName);
	if (sym is null || sym.kind != creek.emit_state.SymbolKind.taggedVariantCtor) {
		cast(void) creek.emit_state.failEmit(state, "qualified braced constructor requires an inline-struct `enum union` variant (e.g. `Shape::Rect { .w = 3, .h = 4 }`)");
		return creek.emit_state.EmittedValue.init;
	}
	return emitTaggedVariantBraced(state, sym.typeId, cast(size_t) sym.constantValue, bracedNode, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering target-typed `.Variant` / `.Variant(arg)` / `.Variant { ... }` / `.ENUMERATOR` shorthand
/// Lowers leading-dot shorthand `.Variant`, `.Variant(arg)`, `.Variant { .f = v }`, or `.ENUMERATOR` using `state.expectedTargetType` (`CK-EnumUnion`).
///
/// Params:
///   state = Emitter state whose `expectedTargetType` supplies the target `enum` or `enum union`.
///   node = `target_variant_expr` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Rvalue `EmittedValue` of the target type, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitTargetVariantExpr(state, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitTargetVariantExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || state.types is null || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	immutable targetType = state.expectedTargetType;
	if (targetType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "leading-dot shorthand `.Name` requires a known target `enum` or `enum union` type");
		return creek.emit_state.EmittedValue.init;
	}
	const rules = &state.grammar.rules;
	immutable identNode = creek.emit_types.findDirectChild(state, node, rules.identifier);
	const memberName = creek.emit_types.extractIdentifierText(state, identNode);
	immutable bracedNode = creek.emit_types.findDirectChild(state, node, rules.bracedInitializer);
	const rawText = creek.emit_types.cstTrimmedText(state, node);
	immutable hasParens = bracedNode == ecrs.registry.invalidEntity && fp.string.contains(rawText, "(");

	const targetInfo = &creek.types.typeOf(*state.types, targetType);
	if (targetInfo.isTaggedUnion) {
		immutable variantIdx = creek.types.findTaggedVariant(*state.types, targetType, memberName);
		if (variantIdx == fp.pointer.notFound) {
			cast(void) creek.emit_state.failEmit(state, "unknown variant in leading-dot `enum union` shorthand");
			return creek.emit_state.EmittedValue.init;
		}
		if (bracedNode != ecrs.registry.invalidEntity)
			return emitTaggedVariantBraced(state, targetType, variantIdx, bracedNode, depth + 1);
		if (!hasParens)
			return emitTaggedVariantValue(state, targetType, variantIdx);
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
		scope(exit) fp.dynarray.free(argNodes);
		collectArgNodesLocal(state, node, argNodes, 0);
		return emitTaggedVariantCall(state, targetType, variantIdx, fp.dynarray.slice(argNodes), depth + 1);
	}
	if (fp.dynarray.size(targetInfo.enumMembers) > 0) {
		if (hasParens || bracedNode != ecrs.registry.invalidEntity) {
			cast(void) creek.emit_state.failEmit(state, "enum enumerator shorthand cannot be called with arguments or braces");
			return creek.emit_state.EmittedValue.init;
		}
		foreach (ref member; fp.dynarray.slice(targetInfo.enumMembers)) {
			if (fp.string.slice(member.name) != memberName) continue;
			immutable isNeg = creek.types.isSignedKind(targetInfo.kind) && member.value < 0;
			immutable mag = isNeg ? (0UL - cast(ulong) member.value) : cast(ulong) member.value;
			immutable lit = creek.emit_state.emitRuntimeInteger(state, targetType, mag, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
			return creek.emit_state.EmittedValue(lit, targetType, false, false, lit != doir.core.strings.refused);
		}
		cast(void) creek.emit_state.failEmit(state, "unknown enumerator in leading-dot `enum` shorthand");
		return creek.emit_state.EmittedValue.init;
	}
	cast(void) creek.emit_state.failEmit(state, "leading-dot shorthand `.Name` requires a target `enum` or `enum union` type");
	return creek.emit_state.EmittedValue.init;
}

private doir.core.strings.StringId emitTargetTypedVariantArg(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	immutable savedExpected = state.expectedTargetType;
	state.expectedTargetType = targetType;
	scope(exit) state.expectedTargetType = savedExpected;
	immutable bracedNode = creek.emit_init.findTargetBracedNode(state, argNode);
	creek.emit_state.EmittedValue rawPayload;
	if (bracedNode != ecrs.registry.invalidEntity)
		rawPayload = creek.emit_init.emitTargetBracedValue(state, targetType, bracedNode, depth + 1);
	else
		rawPayload = creek.emit_expr.emitExpression(state, argNode, depth + 1);
	if (!rawPayload.valid) return doir.core.strings.refused;
	return creek.emit_lambda.convertArgPreservingFnRef(state, rawPayload, targetType, argNode);
}

private creek.emit_state.EmittedValue emitTaggedVariantBraced(ref creek.emit_state.EmitState state, creek.types.TypeId unionType, size_t variantIndex, ecrs.registry.EntityId bracedNode, size_t depth) @trusted {
	const info = &creek.types.typeOf(*state.types, unionType);
	if (!info.isTaggedUnion || variantIndex >= fp.dynarray.size(info.variants))
		return creek.emit_state.EmittedValue.init;
	const variant = &info.variants[variantIndex];
	if (!variant.hasPayload || !variant.isTuplePayload) {
		cast(void) creek.emit_state.failEmit(state, "braced variant constructor `{ ... }` requires an inline-struct `enum union` variant");
		return creek.emit_state.EmittedValue.init;
	}
	immutable payloadVal = creek.emit_init.emitTargetBracedValue(state, variant.payloadType, bracedNode, depth + 1);
	if (!payloadVal.valid) return creek.emit_state.EmittedValue.init;
	immutable payloadRval = creek.emit_expr.toRvalue(state, payloadVal);
	if (!payloadRval.valid) return creek.emit_state.EmittedValue.init;
	return buildTaggedUnionRvalue(state, unionType, variantIndex, payloadRval.doirName);
}


// --- first-class runtime slices `T[]` (`CK-Slice`) ---------------------------

/// Converts `rawVal` (`T[]`, `T[N]`, string literal, or `constexpr char[]`) to target slice type `sliceType` (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   rawVal = Un-decayed emitted expression value.
///   sliceType = Destination `TypeKind.slice` `TypeId`.
///
/// Returns: Interned DOIR SSA binding name of type `sliceType`, or `doir.core.strings.refused` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue invalid;
/// assert(convertValueToSlice(state, invalid, creek.types.invalidType) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId convertValueToSlice(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawVal, creek.types.TypeId sliceType) @trusted {
	if (!rawVal.valid || sliceType == creek.types.invalidType) return doir.core.strings.refused;
	const dstInfo = creek.types.typeOf(*state.types, sliceType);
	if (dstInfo.kind != creek.types.TypeKind.slice) return doir.core.strings.refused;
	const srcInfo = creek.types.typeOf(*state.types, rawVal.typeId);

	if (srcInfo.kind == creek.types.TypeKind.slice) {
		immutable rval = creek.emit_expr.toRvalue(state, rawVal);
		if (!rval.valid) return doir.core.strings.refused;
		return creek.emit_state.emitConvert(state, rval.doirName, rval.typeId, sliceType);
	}
	if (srcInfo.kind == creek.types.TypeKind.array) {
		if (srcInfo.inner != dstInfo.inner) {
			cast(void) creek.emit_state.failEmit(state, "array element type does not match slice element type");
			return doir.core.strings.refused;
		}
		immutable srcConst = srcInfo.arrayConstElements || rawVal.isConst;
		if (srcConst && !dstInfo.arrayConstElements) {
			cast(void) creek.emit_state.failEmit(state, "cannot convert `const` array to mutable slice");
			return doir.core.strings.refused;
		}
		if (!rawVal.isLvalue) {
			cast(void) creek.emit_state.failEmit(state, "array slice conversion requires an addressable array");
			return doir.core.strings.refused;
		}
		immutable ptrFieldType = creek.types.typeOf(*state.types, sliceType).fields[0].fieldType;
		immutable ptrDoir = creek.emit_state.emitTypeName(state, ptrFieldType);
		immutable ptrVal = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.reinterpret_bits", rawVal.doirName);
		immutable lenVal = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_), cast(ulong) srcInfo.arraySize, creek.emit_state.SignKind.positive);
		immutable built = emitSliceBuildFromPtrLen(state, sliceType, ptrVal, lenVal);
		return built.valid ? built.doirName : doir.core.strings.refused;
	}
	if (srcInfo.kind == creek.types.TypeKind.pointer && rawVal.vlaCountName != doir.core.strings.unnamed) {
		if (srcInfo.inner != dstInfo.inner) {
			cast(void) creek.emit_state.failEmit(state, "VLA element type does not match slice element type");
			return doir.core.strings.refused;
		}
		immutable srcConst = (cast(ubyte) srcInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (srcConst && !dstInfo.arrayConstElements) {
			cast(void) creek.emit_state.failEmit(state, "cannot convert `const` VLA to mutable slice");
			return doir.core.strings.refused;
		}
		immutable rval = creek.emit_expr.toRvalue(state, rawVal);
		if (!rval.valid) return doir.core.strings.refused;
		immutable ptrFieldType = creek.types.typeOf(*state.types, sliceType).fields[0].fieldType;
		immutable ptrDoir = creek.emit_state.emitTypeName(state, ptrFieldType);
		immutable ptrVal = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.reinterpret_bits", rval.doirName);
		immutable built = emitSliceBuildFromPtrLen(state, sliceType, ptrVal, rawVal.vlaCountName);
		return built.valid ? built.doirName : doir.core.strings.refused;
	}
	if (srcInfo.kind == creek.types.TypeKind.comptimeString || rawVal.isStringLiteral) {
		if (creek.types.typeOf(*state.types, dstInfo.inner).kind != creek.types.TypeKind.char_) {
			cast(void) creek.emit_state.failEmit(state, "string literal can only convert to `const char[]`");
			return doir.core.strings.refused;
		}
		if (!dstInfo.arrayConstElements) {
			cast(void) creek.emit_state.failEmit(state, "cannot convert string literal to mutable `char[]`; use `const char[]`");
			return doir.core.strings.refused;
		}
		immutable ptrFieldType = creek.types.typeOf(*state.types, sliceType).fields[0].fieldType;
		immutable ptrDoir = creek.emit_state.emitTypeName(state, ptrFieldType);
		immutable ptrVal = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.reinterpret_bits", rawVal.doirName);
		immutable lenVal = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_), cast(ulong) rawVal.comptimeStringLen, creek.emit_state.SignKind.positive);
		immutable built = emitSliceBuildFromPtrLen(state, sliceType, ptrVal, lenVal);
		return built.valid ? built.doirName : doir.core.strings.refused;
	}
	cast(void) creek.emit_state.failEmit(state, "cannot implicitly convert expression to slice type");
	return doir.core.strings.refused;
}

private bool postfixSuffixPreservesLocal(ref const creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] children, ref size_t index) @trusted {
	if (parse.cst.syntaxNodeOf(*state.store, children[index]).ruleId == state.grammar.rules.sliceSuffix) {
		++index;
		return true;
	}
	const suffixText = creek.emit_types.cstTrimmedText(state, children[index]);
	if (suffixText.length > 0 && suffixText[0] == '[') {
		++index;
		return true;
	}
	if (suffixText.length == 0 || suffixText[0] != '.') return false;
	if (index + 1 < children.length) {
		const nextText = creek.emit_types.cstTrimmedText(state, children[index + 1]);
		if (nextText.length > 0 && nextText[0] == '(') {
			if (suffixText != ".subslice") return false;
			index += 2;
			return true;
		}
	}
	++index;
	return true;
}

private bool primaryIdentBacksLocal(ref creek.emit_state.EmitState state, ecrs.registry.EntityId primaryNode) @trusted {
	const identText = creek.emit_types.extractIdentifierText(state, primaryNode);
	if (identText.length == 0) return false;
	const sym = creek.emit_state.lookupSymbol(state, identText);
	if (sym is null || sym.kind != creek.emit_state.SymbolKind.localSlot || sym.isStatic)
		return false;
	if (sym.isVla) return true;
	immutable symKind = creek.types.typeOf(*state.types, sym.typeId).kind;
	if (symKind == creek.types.TypeKind.array || symKind == creek.types.TypeKind.record)
		return true;
	return symKind == creek.types.TypeKind.slice && sym.sliceBacksLocal;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a slice or array expression refers to local stack or VLA storage
/// Returns true when `exprNode` evaluates to a slice or array backed by local stack or VLA storage (`CK-Slice`).
package bool exprBacksLocalSliceStorage(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode, size_t depth = 0) @trusted {
	if (exprNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth || state.grammar is null)
		return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, exprNode).ruleId;
	if (rule == rules.bracedInitializer || rule == rules.targetBracedInitializer
		|| rule == rules.designatedBracedInitializer)
		return true;
	if (rule == rules.compoundLiteral) {
		foreach (child; parse.cst.childrenOf(*state.store, exprNode)) {
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.storageClassSpecifier) continue;
			const specText = creek.emit_types.cstTrimmedText(state, child);
			if (specText == "static" || specText == "constexpr") return false;
		}
		return true;
	}
	const children = parse.cst.childrenOf(*state.store, exprNode);
	if (rule == rules.conditionalExpression && children.length >= 3)
		return exprBacksLocalSliceStorage(state, children[$ - 2], depth + 1)
			|| exprBacksLocalSliceStorage(state, children[$ - 1], depth + 1);
	if (rule == rules.postfixExpression && children.length >= 2) {
		size_t index = 1;
		while (index < children.length) {
			if (!postfixSuffixPreservesLocal(state, children, index)) return false;
		}
		return exprBacksLocalSliceStorage(state, children[0], depth + 1);
	}
	if (rule == rules.primaryExpression) {
		immutable innerExpr = creek.emit_types.findDirectChild(state, exprNode, rules.expression);
		if (innerExpr != ecrs.registry.invalidEntity)
			return exprBacksLocalSliceStorage(state, innerExpr, depth + 1);
		return primaryIdentBacksLocal(state, exprNode);
	}
	if (children.length == 1)
		return exprBacksLocalSliceStorage(state, children[0], depth + 1);
	return false;
}

/// Constructs a slice value `{ .ptr = ptrVal, .len = lenVal }` of canonical type `sliceType` (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   sliceType = Canonical `TypeKind.slice` `TypeId`.
///   ptrVal = Interned DOIR pointer value matching field 0 of `sliceType`.
///   lenVal = Interned DOIR `size_t` value matching field 1 of `sliceType`.
///
/// Returns: Rvalue `EmittedValue` of type `sliceType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(!emitSliceBuildFromPtrLen(state, creek.types.invalidType, doir.core.strings.refused, doir.core.strings.refused).valid);
/// ---
creek.emit_state.EmittedValue emitSliceBuildFromPtrLen(ref creek.emit_state.EmitState state, creek.types.TypeId sliceType, doir.core.strings.StringId ptrVal, doir.core.strings.StringId lenVal) @trusted {
	if (sliceType == creek.types.invalidType || ptrVal == doir.core.strings.refused || lenVal == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	immutable sliceDoir = creek.emit_state.emitTypeName(state, sliceType);
	immutable slicePtrType = creek.types.makePointer(*state.types, sliceType);
	immutable slicePtrDoir = creek.emit_state.emitTypeName(state, slicePtrType);
	immutable slot = creek.emit_state.emitUnaryCall(state, slicePtrDoir, "std.stack.allocate", sliceDoir);
	if (slot == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;

	immutable ptrFieldType = creek.types.typeOf(*state.types, sliceType).fields[0].fieldType;
	immutable lenFieldType = creek.types.typeOf(*state.types, sliceType).fields[1].fieldType;
	immutable ptrFieldDoir = creek.emit_state.emitTypeName(state, ptrFieldType);
	immutable lenFieldDoir = creek.emit_state.emitTypeName(state, lenFieldType);
	immutable ptrFieldAddr = emitFieldPtrHandlingErased(state, slot, sliceType, 0);
	immutable lenFieldAddr = emitFieldPtrHandlingErased(state, slot, sliceType, 1);
	if (ptrFieldAddr == doir.core.strings.refused || lenFieldAddr == doir.core.strings.refused
		|| creek.emit_state.emitBinaryCall(state, ptrFieldDoir, "std.pointers.store", ptrFieldAddr, ptrVal) == doir.core.strings.refused
		|| creek.emit_state.emitBinaryCall(state, lenFieldDoir, "std.pointers.store", lenFieldAddr, lenVal) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	immutable loaded = creek.emit_state.emitUnaryCall(state, sliceDoir, "std.pointers.load", slot);
	return creek.emit_state.EmittedValue(loaded, sliceType, false, false, loaded != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, unchecked slice indexing `s[i]`
/// Lowers unchecked slice indexing `s[index]` into an addressable element lvalue preserving slice element constness (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   sliceBase = Slice `EmittedValue` (`TypeKind.slice`).
///   indexNode = Index `expression` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Lvalue `EmittedValue` of the slice element type.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitSliceSubscript(state, empty, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitSliceSubscript(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue sliceBase, ecrs.registry.EntityId indexNode, size_t depth = 0) @trusted {
	if (!sliceBase.valid || indexNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	const sliceInfo = creek.types.typeOf(*state.types, sliceBase.typeId);
	if (sliceInfo.kind != creek.types.TypeKind.slice) return creek.emit_state.EmittedValue.init;

	immutable basePtr = loadSliceField(state, sliceBase, 0);
	if (!basePtr.valid) return creek.emit_state.EmittedValue.init;
	immutable indexVal = creek.emit_expr.emitRvalue(state, indexNode, depth + 1);
	if (!indexVal.valid) return creek.emit_state.EmittedValue.init;
	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable scaledIndex = creek.emit_state.emitConvert(state, indexVal.doirName, indexVal.typeId, sizeType);
	immutable ptrDoir = creek.emit_state.emitTypeName(state, basePtr.typeId);
	immutable elemAddr = creek.emit_state.emitBinaryCall(state, ptrDoir, "std.pointers.element_pointer", basePtr.doirName, scaledIndex);
	auto subVal = creek.emit_state.EmittedValue(elemAddr, sliceInfo.inner, true, false, elemAddr != doir.core.strings.refused);
	subVal.isConst = sliceInfo.arrayConstElements;
	return subVal;
}

// bounded: `creek.emit_state.maxEmitDepth`, slicing `x[lo..<hi]`, `x[lo..=hi]`, `x[lo..]`, `x[..<hi]`, `x[..]`
/// Lowers a Creek slice range expression `base[lo..<hi]` / `base[lo..=hi]` / `base[lo..]` / `base[..]` (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   base = Receiver `EmittedValue` (slice, array, pointer, string literal, or `constexpr char[]`).
///   sliceSuffixNode = `slice_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Rvalue `EmittedValue` of the resulting `TypeKind.slice` type.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitSliceRangeOp(state, empty, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitSliceRangeOp(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, ecrs.registry.EntityId sliceSuffixNode, size_t depth = 0) @trusted {
	if (!base.valid || sliceSuffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek) {
		cast(void) creek.emit_state.failEmit(state, "slice range syntax requires Creek dialect (CK-Slice)");
		return creek.emit_state.EmittedValue.init;
	}
	SliceRangeParts rangeParts = extractSliceRangeParts(state, sliceSuffixNode);
	if (rangeParts.opText == ".." && rangeParts.highNode != ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "ambiguous slice range `..`; use `..<` (half-open) or `..=` (inclusive)");
		return creek.emit_state.EmittedValue.init;
	}

	SliceBaseParts baseParts;
	if (!decomposeSliceBase(state, base, baseParts)) return creek.emit_state.EmittedValue.init;
	if (!baseParts.hasKnownLen && rangeParts.highNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "slicing a raw pointer requires an explicit upper bound");
		return creek.emit_state.EmittedValue.init;
	}

	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable sizeDoir = creek.emit_state.emitTypeName(state, sizeType);
	doir.core.strings.StringId lowId = creek.emit_state.emitRuntimeInteger(state, sizeType, 0UL, creek.emit_state.SignKind.positive);
	if (rangeParts.lowNode != ecrs.registry.invalidEntity) {
		immutable lowVal = creek.emit_expr.emitRvalue(state, rangeParts.lowNode, depth + 1);
		if (!lowVal.valid) return creek.emit_state.EmittedValue.init;
		lowId = creek.emit_state.emitConvert(state, lowVal.doirName, lowVal.typeId, sizeType);
	}
	doir.core.strings.StringId highId = baseParts.lenId;
	if (rangeParts.highNode != ecrs.registry.invalidEntity) {
		immutable highVal = creek.emit_expr.emitRvalue(state, rangeParts.highNode, depth + 1);
		if (!highVal.valid) return creek.emit_state.EmittedValue.init;
		highId = creek.emit_state.emitConvert(state, highVal.doirName, highVal.typeId, sizeType);
	}

	immutable elemMut = baseParts.elemIsConst ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
	immutable resSliceType = creek.types.makeSlice(*state.types, baseParts.elemType, elemMut);
	immutable resPtrType = creek.types.typeOf(*state.types, resSliceType).fields[0].fieldType;
	immutable resPtrDoir = creek.emit_state.emitTypeName(state, resPtrType);
	immutable typedBasePtr = creek.emit_state.emitUnaryCall(state, resPtrDoir, "std.reinterpret_bits", baseParts.ptrId);
	immutable shiftedPtr = creek.emit_state.emitBinaryCall(state, resPtrDoir, "std.pointers.element_pointer", typedBasePtr, lowId);
	immutable diffLen = creek.emit_state.emitBinaryCall(state, sizeDoir, "std.integer.subtract", highId, lowId);
	doir.core.strings.StringId finalLen = diffLen;
	if (rangeParts.opText == "..=") {
		immutable oneId = creek.emit_state.emitRuntimeInteger(state, sizeType, 1UL, creek.emit_state.SignKind.positive);
		finalLen = creek.emit_state.emitBinaryCall(state, sizeDoir, "std.integer.add", diffLen, oneId);
	}
	return emitSliceBuildFromPtrLen(state, resSliceType, shiftedPtr, finalLen);
}

/// Infers the resulting `TypeKind.slice` `TypeId` of a slice range expression `base[...]` without emitting IR (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   baseType = Inferred base `TypeId` (before decay).
///   baseConstHint = Non-zero when the base expression is inherently `const` (such as a string literal).
///
/// Returns: Canonical slice `TypeId`, or `creek.types.invalidType` if not sliceable.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(inferSliceRangeType(state, creek.types.invalidType, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferSliceRangeType(ref creek.emit_state.EmitState state, creek.types.TypeId baseType, ubyte baseConstHint) {
	if (baseType == creek.types.invalidType || state.types is null) return creek.types.invalidType;
	const info = creek.types.typeOf(*state.types, baseType);
	if (info.kind == creek.types.TypeKind.slice)
		return baseType;
	if (info.kind == creek.types.TypeKind.array) {
		immutable elemMut = (info.arrayConstElements || baseConstHint != 0)
			? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
		return creek.types.makeSlice(*state.types, info.inner, elemMut);
	}
	if (info.kind == creek.types.TypeKind.comptimeString)
		return creek.types.makeSlice(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), creek.types.ArrayElementMutability.constant_);
	if (info.kind == creek.types.TypeKind.pointer) {
		immutable isConst = ((cast(ubyte) info.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0) || baseConstHint != 0;
		return creek.types.makeSlice(*state.types, info.inner, isConst ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_);
	}
	return creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, bounds-checked `s.at(i)` returning `creek::Option(T)`
/// Lowers bounds-checked slice lookup `s.at(index)` returning `creek::Option(T)` (`CK-Slice`, `CK-EnumUnion`).
///
/// Params:
///   state = Emitter state.
///   sliceBase = Receiver slice `EmittedValue`.
///   callSuffix = `(index)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Rvalue `EmittedValue` of type `creek::Option(T)`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitSliceAtCall(state, empty, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitSliceAtCall(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue sliceBase, ecrs.registry.EntityId callSuffix, size_t depth = 0) @trusted {
	if (!sliceBase.valid || callSuffix == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	const sliceInfo = creek.types.typeOf(*state.types, sliceBase.typeId);
	if (sliceInfo.kind != creek.types.TypeKind.slice) return creek.emit_state.EmittedValue.init;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodesLocal(state, callSuffix, argNodes, 0);
	if (fp.dynarray.size(argNodes) != 1) {
		cast(void) creek.emit_state.failEmit(state, "slice `.at(index)` expects exactly one index argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable elemType = sliceInfo.inner;
	immutable optType = instantiateCreekOption(state, elemType, depth + 1);
	if (optType == creek.types.invalidType) return creek.emit_state.EmittedValue.init;
	immutable noneIdx = creek.types.findTaggedVariant(*state.types, optType, "None");
	immutable someIdx = creek.types.findTaggedVariant(*state.types, optType, "Value");
	if (noneIdx == fp.pointer.notFound || someIdx == fp.pointer.notFound) return creek.emit_state.EmittedValue.init;

	immutable basePtr = loadSliceField(state, sliceBase, 0);
	immutable baseLen = loadSliceField(state, sliceBase, 1);
	immutable indexVal = creek.emit_expr.emitRvalue(state, argNodes[0], depth + 1);
	if (!basePtr.valid || !baseLen.valid || !indexVal.valid) return creek.emit_state.EmittedValue.init;

	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable indexU64 = creek.emit_state.emitConvert(state, indexVal.doirName, indexVal.typeId, sizeType);
	doir.core.strings.StringId inBounds = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_less", indexU64, baseLen.doirName);
	if (creek.types.isSignedKind(creek.types.typeOf(*state.types, indexVal.typeId).kind)) {
		immutable zeroIdx = creek.emit_state.emitRuntimeInteger(state, indexVal.typeId, 0UL, creek.emit_state.SignKind.positive);
		immutable nonNeg = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_greater_equal", indexVal.doirName, zeroIdx);
		inBounds = creek.emit_state.emitBinaryCall(state, u1Doir, "std.logical_and", nonNeg, inBounds);
	}

	immutable optDoir = creek.emit_state.emitTypeName(state, optType);
	immutable optPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, optType));
	immutable resSlot = creek.emit_state.emitUnaryCall(state, optPtrDoir, "std.stack.allocate", optDoir);
	immutable okLbl = creek.emit_state.freshName(state, "_at_ok_");
	immutable endLbl = creek.emit_state.freshName(state, "_at_end_");
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", inBounds, okLbl);

	immutable noneVal = buildTaggedUnionRvalue(state, optType, noneIdx, doir.core.strings.unnamed);
	if (!noneVal.valid || creek.emit_state.emitBinaryCall(state, optDoir, "std.pointers.store", resSlot, noneVal.doirName) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	emitJumpLabelLocal(state, endLbl);

	emitPlaceLabelLocal(state, okLbl);
	immutable elemPtrDoir = creek.emit_state.emitTypeName(state, basePtr.typeId);
	immutable elemDoir = creek.emit_state.emitTypeName(state, elemType);
	immutable elemAddr = creek.emit_state.emitBinaryCall(state, elemPtrDoir, "std.pointers.element_pointer", basePtr.doirName, indexU64);
	immutable elemVal = creek.emit_state.emitUnaryCall(state, elemDoir, "std.pointers.load", elemAddr);
	immutable someVal = buildTaggedUnionRvalue(state, optType, someIdx, elemVal);
	if (!someVal.valid || creek.emit_state.emitBinaryCall(state, optDoir, "std.pointers.store", resSlot, someVal.doirName) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	emitPlaceLabelLocal(state, endLbl);
	immutable loaded = creek.emit_state.emitUnaryCall(state, optDoir, "std.pointers.load", resSlot);
	return creek.emit_state.EmittedValue(loaded, optType, false, false, loaded != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, bounds-checked `s.subslice(lo, hi)` returning `creek::Option(T[])`
/// Lowers bounds-checked slice range lookup `s.subslice(lo, hi)` returning `creek::Option(T[])` (`CK-Slice`, `CK-EnumUnion`).
///
/// Params:
///   state = Emitter state.
///   receiver = Receiver slice, fixed array, VLA, or string `EmittedValue`.
///   callSuffix = `(lo, hi)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Rvalue `EmittedValue` of type `creek::Option(T[])`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitSliceSubsliceCall(state, empty, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitSliceSubsliceCall(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, ecrs.registry.EntityId callSuffix, size_t depth = 0) @trusted {
	if (!receiver.valid || callSuffix == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodesLocal(state, callSuffix, argNodes, 0);
	if (fp.dynarray.size(argNodes) != 2) {
		cast(void) creek.emit_state.failEmit(state, "slice `.subslice(lo, hi)` expects exactly two arguments");
		return creek.emit_state.EmittedValue.init;
	}
	SliceBaseParts baseParts;
	if (!decomposeSliceBase(state, receiver, baseParts) || !baseParts.hasKnownLen)
		return creek.emit_state.EmittedValue.init;
	immutable elemMut = baseParts.elemIsConst ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
	immutable sliceType = creek.types.makeSlice(*state.types, baseParts.elemType, elemMut);
	immutable optType = instantiateCreekOption(state, sliceType, depth + 1);
	if (optType == creek.types.invalidType) return creek.emit_state.EmittedValue.init;
	immutable noneIdx = creek.types.findTaggedVariant(*state.types, optType, "None");
	immutable someIdx = creek.types.findTaggedVariant(*state.types, optType, "Value");
	if (noneIdx == fp.pointer.notFound || someIdx == fp.pointer.notFound) return creek.emit_state.EmittedValue.init;

	immutable lowVal = creek.emit_expr.emitRvalue(state, argNodes[0], depth + 1);
	immutable highVal = creek.emit_expr.emitRvalue(state, argNodes[1], depth + 1);
	if (!lowVal.valid || !highVal.valid) return creek.emit_state.EmittedValue.init;
	return emitCheckedSubsliceBody(state, baseParts, sliceType, optType, noneIdx, someIdx, lowVal, highVal);
}

private creek.emit_state.EmittedValue emitCheckedSubsliceBody(ref creek.emit_state.EmitState state, ref const SliceBaseParts baseParts, creek.types.TypeId sliceType, creek.types.TypeId optType, size_t noneIdx, size_t someIdx, const creek.emit_state.EmittedValue lowVal, const creek.emit_state.EmittedValue highVal) @trusted {
	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable sizeDoir = creek.emit_state.emitTypeName(state, sizeType);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable lowU64 = creek.emit_state.emitConvert(state, lowVal.doirName, lowVal.typeId, sizeType);
	immutable highU64 = creek.emit_state.emitConvert(state, highVal.doirName, highVal.typeId, sizeType);

	doir.core.strings.StringId inBounds = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_less_equal", lowU64, highU64);
	immutable hiLeLen = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_less_equal", highU64, baseParts.lenId);
	inBounds = creek.emit_state.emitBinaryCall(state, u1Doir, "std.logical_and", inBounds, hiLeLen);
	if (creek.types.isSignedKind(creek.types.typeOf(*state.types, lowVal.typeId).kind)) {
		immutable zeroLow = creek.emit_state.emitRuntimeInteger(state, lowVal.typeId, 0UL, creek.emit_state.SignKind.positive);
		immutable lowNonNeg = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_greater_equal", lowVal.doirName, zeroLow);
		inBounds = creek.emit_state.emitBinaryCall(state, u1Doir, "std.logical_and", inBounds, lowNonNeg);
	}
	if (creek.types.isSignedKind(creek.types.typeOf(*state.types, highVal.typeId).kind)) {
		immutable zeroHigh = creek.emit_state.emitRuntimeInteger(state, highVal.typeId, 0UL, creek.emit_state.SignKind.positive);
		immutable highNonNeg = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_greater_equal", highVal.doirName, zeroHigh);
		inBounds = creek.emit_state.emitBinaryCall(state, u1Doir, "std.logical_and", inBounds, highNonNeg);
	}

	immutable optDoir = creek.emit_state.emitTypeName(state, optType);
	immutable optPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, optType));
	immutable resSlot = creek.emit_state.emitUnaryCall(state, optPtrDoir, "std.stack.allocate", optDoir);
	immutable okLbl = creek.emit_state.freshName(state, "_sub_ok_");
	immutable endLbl = creek.emit_state.freshName(state, "_sub_end_");
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", inBounds, okLbl);

	immutable noneVal = buildTaggedUnionRvalue(state, optType, noneIdx, doir.core.strings.unnamed);
	if (!noneVal.valid || creek.emit_state.emitBinaryCall(state, optDoir, "std.pointers.store", resSlot, noneVal.doirName) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	emitJumpLabelLocal(state, endLbl);

	emitPlaceLabelLocal(state, okLbl);
	immutable resPtrType = creek.types.typeOf(*state.types, sliceType).fields[0].fieldType;
	immutable resPtrDoir = creek.emit_state.emitTypeName(state, resPtrType);
	immutable typedBasePtr = creek.emit_state.emitUnaryCall(state, resPtrDoir, "std.reinterpret_bits", baseParts.ptrId);
	immutable shiftedPtr = creek.emit_state.emitBinaryCall(state, resPtrDoir, "std.pointers.element_pointer", typedBasePtr, lowU64);
	immutable subLen = creek.emit_state.emitBinaryCall(state, sizeDoir, "std.integer.subtract", highU64, lowU64);
	immutable builtSlice = emitSliceBuildFromPtrLen(state, sliceType, shiftedPtr, subLen);
	immutable someVal = builtSlice.valid ? buildTaggedUnionRvalue(state, optType, someIdx, builtSlice.doirName) : creek.emit_state.EmittedValue.init;
	if (!someVal.valid || creek.emit_state.emitBinaryCall(state, optDoir, "std.pointers.store", resSlot, someVal.doirName) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	emitPlaceLabelLocal(state, endLbl);
	immutable loaded = creek.emit_state.emitUnaryCall(state, optDoir, "std.pointers.load", resSlot);
	return creek.emit_state.EmittedValue(loaded, optType, false, false, loaded != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, runtime element-wise slice `==` / `!=` (supports nested slices and `const char[] == "lit"`)
/// Lowers runtime element-wise slice comparison `a == b` or `a != b` (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   compareKind = Whether to return `1` on equality (`equal`) or inequality (`notEqual`).
///   leftRaw = Left-hand `EmittedValue` (slice, array, VLA, or string).
///   rightRaw = Right-hand `EmittedValue` (slice, array, VLA, or string).
///   depth = Recursion depth counter for nested slices.
///
/// Returns: Rvalue `EmittedValue` of type `int` (`0` or `1`), or invalid on type mismatch.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitSliceEquality(state, SliceCompareKind.equal, empty, empty).valid);
/// ---
creek.emit_state.EmittedValue emitSliceEquality(ref creek.emit_state.EmitState state, SliceCompareKind compareKind, const creek.emit_state.EmittedValue leftRaw, const creek.emit_state.EmittedValue rightRaw, size_t depth = 0) @trusted {
	if (!leftRaw.valid || !rightRaw.valid || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	SliceBaseParts leftParts;
	SliceBaseParts rightParts;
	if (!decomposeSliceBase(state, leftRaw, leftParts) || !leftParts.hasKnownLen
		|| !decomposeSliceBase(state, rightRaw, rightParts) || !rightParts.hasKnownLen) {
		cast(void) creek.emit_state.failEmit(state, "slice equality requires two slices, arrays, VLAs, or strings with known length");
		return creek.emit_state.EmittedValue.init;
	}
	if (leftParts.elemType != rightParts.elemType) {
		cast(void) creek.emit_state.failEmit(state, "cannot compare slices with different element types");
		return creek.emit_state.EmittedValue.init;
	}
	return emitSliceEqLoop(state, compareKind, leftParts, rightParts, depth + 1);
}

private creek.emit_state.EmittedValue emitSliceEqLoop(ref creek.emit_state.EmitState state, SliceCompareKind compareKind, ref const SliceBaseParts leftParts, ref const SliceBaseParts rightParts, size_t depth) @trusted {
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable u1PtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.bool_)));
	immutable boolDoir = doir.core.strings.intern(*state.strings, "creek.types.c_bool");
	immutable resSlot = creek.emit_state.emitUnaryCall(state, u1PtrDoir, "std.stack.allocate", boolDoir);
	immutable zeroByte = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.bool_), 0UL, creek.emit_state.SignKind.positive);
	immutable oneByte = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.bool_), 1UL, creek.emit_state.SignKind.positive);
	if (resSlot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", resSlot, zeroByte) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	immutable lenEq = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_equal", leftParts.lenId, rightParts.lenId);
	immutable lenDiff = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", lenEq);
	immutable doneLbl = creek.emit_state.freshName(state, "_seq_done_");
	immutable loopLbl = creek.emit_state.freshName(state, "_seq_loop_");
	immutable matchLbl = creek.emit_state.freshName(state, "_seq_ok_");
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", lenDiff, doneLbl);

	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable sizeDoir = creek.emit_state.emitTypeName(state, sizeType);
	immutable idxSlot = allocZeroSizeSlot(state);
	immutable elemPtrType = creek.types.makePointer(*state.types, leftParts.elemType, creek.types.PointerQualifiers.const_);
	immutable elemPtrDoir = creek.emit_state.emitTypeName(state, elemPtrType);
	immutable leftBase = creek.emit_state.emitUnaryCall(state, elemPtrDoir, "std.reinterpret_bits", leftParts.ptrId);
	immutable rightBase = creek.emit_state.emitUnaryCall(state, elemPtrDoir, "std.reinterpret_bits", rightParts.ptrId);

	emitPlaceLabelLocal(state, loopLbl);
	immutable curIdx = creek.emit_state.emitUnaryCall(state, sizeDoir, "std.pointers.load", idxSlot);
	immutable atEnd = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_greater_equal", curIdx, leftParts.lenId);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", atEnd, matchLbl);

	immutable leftElemAddr = creek.emit_state.emitBinaryCall(state, elemPtrDoir, "std.pointers.element_pointer", leftBase, curIdx);
	immutable rightElemAddr = creek.emit_state.emitBinaryCall(state, elemPtrDoir, "std.pointers.element_pointer", rightBase, curIdx);
	immutable leftElem = creek.emit_state.EmittedValue(leftElemAddr, leftParts.elemType, true, false, true);
	immutable rightElem = creek.emit_state.EmittedValue(rightElemAddr, rightParts.elemType, true, false, true);
	immutable elemEq = emitSliceElementEqualU1(state, leftParts.elemType, leftElem, rightElem, depth + 1);
	if (elemEq == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable elemDiff = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", elemEq);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", elemDiff, doneLbl);

	immutable oneIdx = creek.emit_state.emitRuntimeInteger(state, sizeType, 1UL, creek.emit_state.SignKind.positive);
	immutable nextIdx = creek.emit_state.emitBinaryCall(state, sizeDoir, "std.integer.add", curIdx, oneIdx);
	if (creek.emit_state.emitBinaryCall(state, sizeDoir, "std.pointers.store", idxSlot, nextIdx) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	emitJumpLabelLocal(state, loopLbl);

	emitPlaceLabelLocal(state, matchLbl);
	cast(void) creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", resSlot, oneByte);

	emitPlaceLabelLocal(state, doneLbl);
	immutable loadedByte = creek.emit_state.emitUnaryCall(state, boolDoir, "std.pointers.load", resSlot);
	doir.core.strings.StringId flagU1 = creek.emit_state.emitToU1(state, loadedByte, creek.types.builtinType(*state.types, creek.types.TypeKind.bool_));
	if (compareKind == SliceCompareKind.notEqual)
		flagU1 = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", flagU1);
	immutable intType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable intDoir = creek.emit_state.emitTypeName(state, intType);
	immutable intRes = creek.emit_state.emitUnaryCall(state, intDoir, "std.numbers.widen", flagU1);
	return creek.emit_state.EmittedValue(intRes, intType, false, false, intRes != doir.core.strings.refused);
}

// bounded: `creek.emit_state.maxEmitDepth`, element equality inside `emitSliceEqLoop`
private doir.core.strings.StringId emitSliceElementEqualU1(ref creek.emit_state.EmitState state, creek.types.TypeId elemType, const creek.emit_state.EmittedValue leftElem, const creek.emit_state.EmittedValue rightElem, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return doir.core.strings.refused;
	immutable elemKind = creek.types.typeOf(*state.types, elemType).kind;
	if (elemKind == creek.types.TypeKind.slice || elemKind == creek.types.TypeKind.array) {
		immutable nested = emitSliceEquality(state, SliceCompareKind.equal, leftElem, rightElem, depth + 1);
		return nested.valid ? creek.emit_state.emitToU1(state, nested.doirName, nested.typeId) : doir.core.strings.refused;
	}
	if (elemKind == creek.types.TypeKind.record) {
		immutable rightRval = creek.emit_expr.toRvalue(state, rightElem);
		if (!rightRval.valid) return doir.core.strings.refused;
		creek.emit_state.EmittedValue opRes;
		immutable opOut = creek.emit_operator.tryEmitBinaryOperator(state, "==", leftElem, rightRval, depth + 1, opRes);
		if (opOut == creek.emit_operator.OperatorOutcome.matched)
			return creek.emit_state.emitToU1(state, opRes.doirName, opRes.typeId);
		if (opOut == creek.emit_operator.OperatorOutcome.failed)
			return doir.core.strings.refused;
		const recInfo = &creek.types.typeOf(*state.types, elemType);
		if (recInfo.isTaggedUnion) {
			immutable tuEq = emitTaggedUnionEquality(state, SliceCompareKind.equal, leftElem, rightElem, depth + 1);
			return tuEq.valid ? creek.emit_state.emitToU1(state, tuEq.doirName, tuEq.typeId) : doir.core.strings.refused;
		}
		if (recInfo.recordKind == creek.types.RecordKind.struct_) {
			immutable stEq = emitStructEquality(state, SliceCompareKind.equal, leftElem, rightElem, depth + 1);
			return stEq.valid ? creek.emit_state.emitToU1(state, stEq.doirName, stEq.typeId) : doir.core.strings.refused;
		}
		cast(void) creek.emit_state.failEmit(state, "cannot compare `union` values without `operator==`");
		return doir.core.strings.refused;
	}
	immutable leftRval = creek.emit_expr.toRvalue(state, leftElem);
	immutable rightRval = creek.emit_expr.toRvalue(state, rightElem);
	if (!leftRval.valid || !rightRval.valid) return doir.core.strings.refused;
	immutable cmpVal = creek.emit_expr.emitComparison(state, state.grammar.rules.opEq, leftRval, rightRval);
	return cmpVal.valid ? creek.emit_state.emitToU1(state, cmpVal.doirName, cmpVal.typeId) : doir.core.strings.refused;
}

// bounded: `creek.emit_state.maxEmitDepth`, structural `==` / `!=` for `enum union` values (tag + active payload)
/// Lowers structural equality (`a == b` or `a != b`) between two values of the same `enum union` type (`CK-EnumUnion`).
package creek.emit_state.EmittedValue emitTaggedUnionEquality(ref creek.emit_state.EmitState state, SliceCompareKind compareKind, const creek.emit_state.EmittedValue leftRaw, const creek.emit_state.EmittedValue rightRaw, size_t depth = 0) @trusted {
	if (!leftRaw.valid || !rightRaw.valid || leftRaw.typeId != rightRaw.typeId || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	immutable unionType = leftRaw.typeId;
	if (!creek.types.typeOf(*state.types, unionType).isTaggedUnion)
		return creek.emit_state.EmittedValue.init;

	immutable leftSlot = materializeRecordSlot(state, leftRaw);
	immutable rightSlot = materializeRecordSlot(state, rightRaw);
	if (!leftSlot.valid || !rightSlot.valid) return creek.emit_state.EmittedValue.init;

	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable boolDoir = doir.core.strings.intern(*state.strings, "creek.types.c_bool");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable resSlot = creek.emit_state.emitUnaryCall(state, creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, boolType)), "std.stack.allocate", boolDoir);
	immutable zeroByte = creek.emit_state.emitRuntimeInteger(state, boolType, 0UL, creek.emit_state.SignKind.positive);
	immutable oneByte = creek.emit_state.emitRuntimeInteger(state, boolType, 1UL, creek.emit_state.SignKind.positive);
	if (resSlot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", resSlot, zeroByte) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	immutable tagType = creek.types.typeOf(*state.types, unionType).fields[0].fieldType;
	immutable tagDoir = creek.emit_state.emitTypeName(state, tagType);
	immutable tagPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, tagType));
	immutable tagEnt = creek.emit_state.ensureFieldEntity(state, unionType, 0);
	immutable leftTag = creek.emit_state.emitUnaryCall(state, tagDoir, "std.pointers.load", creek.emit_state.emitBinaryCall(state, tagPtrDoir, "std.types.field_pointer", leftSlot.doirName, tagEnt));
	immutable rightTag = creek.emit_state.emitUnaryCall(state, tagDoir, "std.pointers.load", creek.emit_state.emitBinaryCall(state, tagPtrDoir, "std.types.field_pointer", rightSlot.doirName, tagEnt));
	immutable matchLbl = creek.emit_state.freshName(state, "_tueq_ok_");
	immutable doneLbl = creek.emit_state.freshName(state, "_tueq_done_");
	immutable tagDiff = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_not_equal", leftTag, rightTag);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", tagDiff, doneLbl);

	immutable variantCount = fp.dynarray.size(creek.types.typeOf(*state.types, unionType).variants);
	foreach (vIdx; 0 .. variantCount) {
		if (!emitTaggedVariantEqBranch(state, unionType, vIdx, leftSlot.doirName, rightSlot.doirName, leftTag, matchLbl, doneLbl, depth + 1))
			return creek.emit_state.EmittedValue.init;
	}
	emitJumpLabelLocal(state, doneLbl);

	emitPlaceLabelLocal(state, matchLbl);
	cast(void) creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", resSlot, oneByte);
	emitPlaceLabelLocal(state, doneLbl);
	immutable loaded = creek.emit_state.emitUnaryCall(state, boolDoir, "std.pointers.load", resSlot);
	doir.core.strings.StringId flagU1 = creek.emit_state.emitToU1(state, loaded, boolType);
	if (compareKind == SliceCompareKind.notEqual)
		flagU1 = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", flagU1);
	immutable intType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable intRes = creek.emit_state.emitUnaryCall(state, creek.emit_state.emitTypeName(state, intType), "std.numbers.widen", flagU1);
	return creek.emit_state.EmittedValue(intRes, intType, false, false, intRes != doir.core.strings.refused);
}

private bool emitTaggedVariantEqBranch(ref creek.emit_state.EmitState state, creek.types.TypeId unionType, size_t vIdx, doir.core.strings.StringId leftSlot, doir.core.strings.StringId rightSlot, doir.core.strings.StringId leftTag, doir.core.strings.StringId matchLbl, doir.core.strings.StringId doneLbl, size_t depth) @trusted {
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable tagType = creek.types.typeOf(*state.types, unionType).fields[0].fieldType;
	immutable tagVal = creek.types.typeOf(*state.types, unionType).variants[vIdx].tagValue;
	immutable hasPay = creek.types.typeOf(*state.types, unionType).variants[vIdx].hasPayload;
	immutable isNeg = tagVal < 0 && creek.types.isSignedKind(creek.types.typeOf(*state.types, tagType).kind);
	immutable tagConst = creek.emit_state.emitRuntimeInteger(state, tagType, isNeg ? (0UL - cast(ulong) tagVal) : cast(ulong) tagVal, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
	immutable nextLbl = creek.emit_state.freshName(state, "_tueq_nv_");
	immutable notThis = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_not_equal", leftTag, tagConst);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", notThis, nextLbl);

	if (hasPay) {
		immutable payUnionType = creek.types.typeOf(*state.types, unionType).payloadUnionType;
		immutable payType = creek.types.typeOf(*state.types, unionType).variants[vIdx].payloadType;
		const fieldName = fp.string.slice(creek.types.typeOf(*state.types, unionType).variants[vIdx].payloadFieldName);
		immutable payFieldIdx = creek.types.findField(*state.types, payUnionType, fieldName);
		immutable payUnionPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, payUnionType));
		immutable payUnionEnt = creek.emit_state.ensureFieldEntity(state, unionType, 1);
		immutable lPay = emitFieldPtrHandlingErased(state, creek.emit_state.emitBinaryCall(state, payUnionPtrDoir, "std.types.field_pointer", leftSlot, payUnionEnt), payUnionType, payFieldIdx);
		immutable rPay = emitFieldPtrHandlingErased(state, creek.emit_state.emitBinaryCall(state, payUnionPtrDoir, "std.types.field_pointer", rightSlot, payUnionEnt), payUnionType, payFieldIdx);
		immutable eqU1 = emitSliceElementEqualU1(state, payType, creek.emit_state.EmittedValue(lPay, payType, true, false, true), creek.emit_state.EmittedValue(rPay, payType, true, false, true), depth + 1);
		if (eqU1 == doir.core.strings.refused) return false;
		cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", eqU1), doneLbl);
	}
	emitJumpLabelLocal(state, matchLbl);
	emitPlaceLabelLocal(state, nextLbl);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, structural field-by-field `==` / `!=` for plain `struct` values
/// Lowers structural field-by-field equality (`a == b` or `a != b`) between two values of the same plain `struct` type.
package creek.emit_state.EmittedValue emitStructEquality(ref creek.emit_state.EmitState state, SliceCompareKind compareKind, const creek.emit_state.EmittedValue leftRaw, const creek.emit_state.EmittedValue rightRaw, size_t depth = 0) @trusted {
	if (!leftRaw.valid || !rightRaw.valid || leftRaw.typeId != rightRaw.typeId || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	immutable recType = leftRaw.typeId;
	const recInfo = &creek.types.typeOf(*state.types, recType);
	if (recInfo.kind != creek.types.TypeKind.record || recInfo.recordKind != creek.types.RecordKind.struct_ || recInfo.isTaggedUnion)
		return creek.emit_state.EmittedValue.init;

	immutable leftSlot = materializeRecordSlot(state, leftRaw);
	immutable rightSlot = materializeRecordSlot(state, rightRaw);
	if (!leftSlot.valid || !rightSlot.valid) return creek.emit_state.EmittedValue.init;

	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	immutable boolDoir = doir.core.strings.intern(*state.strings, "creek.types.c_bool");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable resSlot = creek.emit_state.emitUnaryCall(state, creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, boolType)), "std.stack.allocate", boolDoir);
	immutable zeroByte = creek.emit_state.emitRuntimeInteger(state, boolType, 0UL, creek.emit_state.SignKind.positive);
	immutable oneByte = creek.emit_state.emitRuntimeInteger(state, boolType, 1UL, creek.emit_state.SignKind.positive);
	if (resSlot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", resSlot, zeroByte) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	immutable doneLbl = creek.emit_state.freshName(state, "_steq_done_");
	immutable fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, recType).fields);
	foreach (fIdx; 0 .. fieldCount) {
		if (!emitStructFieldEqCheck(state, recType, fIdx, leftSlot.doirName, rightSlot.doirName, doneLbl, depth + 1))
			return creek.emit_state.EmittedValue.init;
	}
	cast(void) creek.emit_state.emitBinaryCall(state, boolDoir, "std.pointers.store", resSlot, oneByte);
	emitPlaceLabelLocal(state, doneLbl);
	immutable loaded = creek.emit_state.emitUnaryCall(state, boolDoir, "std.pointers.load", resSlot);
	doir.core.strings.StringId flagU1 = creek.emit_state.emitToU1(state, loaded, boolType);
	if (compareKind == SliceCompareKind.notEqual)
		flagU1 = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", flagU1);
	immutable intType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable intRes = creek.emit_state.emitUnaryCall(state, creek.emit_state.emitTypeName(state, intType), "std.numbers.widen", flagU1);
	return creek.emit_state.EmittedValue(intRes, intType, false, false, intRes != doir.core.strings.refused);
}

private bool emitStructFieldEqCheck(ref creek.emit_state.EmitState state, creek.types.TypeId recType, size_t fIdx, doir.core.strings.StringId leftSlot, doir.core.strings.StringId rightSlot, doir.core.strings.StringId doneLbl, size_t depth) @trusted {
	const field = creek.types.typeOf(*state.types, recType).fields[fIdx];
	if (field.isBackingStorage) return true;
	if (field.bitWidth > 0 && fp.string.size(field.name) == 0) return true;
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	creek.emit_state.EmittedValue leftField;
	creek.emit_state.EmittedValue rightField;
	if (field.bitWidth > 0) {
		immutable backType = creek.types.typeOf(*state.types, recType).fields[field.backingFieldIndex].fieldType;
		immutable backPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, backType));
		immutable backEnt = creek.emit_state.ensureFieldEntity(state, recType, field.backingFieldIndex);
		leftField = creek.emit_state.EmittedValue(creek.emit_state.emitBinaryCall(state, backPtrDoir, "std.types.field_pointer", leftSlot, backEnt), field.fieldType, true, false, true);
		rightField = creek.emit_state.EmittedValue(creek.emit_state.emitBinaryCall(state, backPtrDoir, "std.types.field_pointer", rightSlot, backEnt), field.fieldType, true, false, true);
		leftField.isBitfield = true;
		leftField.bitfieldStorageType = backType;
		leftField.bitOffset = field.bitOffset;
		leftField.bitWidth = field.bitWidth;
		rightField.isBitfield = true;
		rightField.bitfieldStorageType = backType;
		rightField.bitOffset = field.bitOffset;
		rightField.bitWidth = field.bitWidth;
	} else {
		leftField = creek.emit_state.EmittedValue(emitFieldPtrHandlingErased(state, leftSlot, recType, fIdx), field.fieldType, true, false, true);
		rightField = creek.emit_state.EmittedValue(emitFieldPtrHandlingErased(state, rightSlot, recType, fIdx), field.fieldType, true, false, true);
	}
	immutable eqU1 = emitSliceElementEqualU1(state, field.fieldType, leftField, rightField, depth + 1);
	if (eqU1 == doir.core.strings.refused) return false;
	immutable diff = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", eqU1);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", diff, doneLbl);
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `creek::length(x)` / `x.length()` for slices, fixed arrays, VLAs, and strings
/// Lowers `creek::length(x)` returning `size_t` for slices `T[]`, fixed arrays `T[N]`, VLAs, string literals, and `constexpr char[]` (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   argNodes = Argument CST nodes (must have length 1).
///   depth = Recursion depth counter.
///
/// Returns: Rvalue `EmittedValue` of type `size_t`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!emitCreekLenCall(state, null).valid);
/// ---
creek.emit_state.EmittedValue emitCreekLenCall(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (argNodes.length != 1 || depth >= creek.emit_state.maxEmitDepth) {
		cast(void) creek.emit_state.failEmit(state, "`creek::length` expects exactly one argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable emittedVal = creek.emit_expr.emitExpression(state, argNodes[0], depth + 1);
	if (!emittedVal.valid) return creek.emit_state.EmittedValue.init;
	return emitLengthOfEmittedValue(state, emittedVal);
}

/// Lowers `x.length()` / `creek::length(x)` from an already-emitted sequence value (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   emittedVal = Emitted slice, fixed array, string literal, or `constexpr char[]` value.
///
/// Returns: Rvalue `EmittedValue` of type `size_t`, or invalid on unsupported receiver.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue empty;
/// assert(!emitLengthOfEmittedValue(state, empty).valid);
/// ---
creek.emit_state.EmittedValue emitLengthOfEmittedValue(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue emittedVal) @trusted {
	if (!emittedVal.valid || state.types is null) return creek.emit_state.EmittedValue.init;
	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	const info = creek.types.typeOf(*state.types, emittedVal.typeId);
	if (info.kind == creek.types.TypeKind.slice)
		return loadSliceField(state, emittedVal, 1);
	if (emittedVal.vlaCountName != doir.core.strings.unnamed)
		return creek.emit_state.EmittedValue(emittedVal.vlaCountName, sizeType, false, false, true);
	if ((info.kind == creek.types.TypeKind.array || info.kind == creek.types.TypeKind.vector_) && info.arraySize > 0) {
		immutable lenId = creek.emit_state.emitRuntimeInteger(state, sizeType, cast(ulong) info.arraySize, creek.emit_state.SignKind.positive);
		return creek.emit_state.EmittedValue(lenId, sizeType, false, false, lenId != doir.core.strings.refused);
	}
	if (info.kind == creek.types.TypeKind.comptimeString || emittedVal.isStringLiteral) {
		immutable lenId = creek.emit_state.emitRuntimeInteger(state, sizeType, cast(ulong) emittedVal.comptimeStringLen, creek.emit_state.SignKind.positive);
		return creek.emit_state.EmittedValue(lenId, sizeType, false, false, lenId != doir.core.strings.refused);
	}
	cast(void) creek.emit_state.failEmit(state, "`creek::length` requires a slice `T[]`, fixed array `T[N]`, VLA, or string");
	return creek.emit_state.EmittedValue.init;
}

/// Returns true when `emittedVal` is a built-in sequence type eligible for UFCS `.length()` / `.pointer()` (`T[]`, `T[N]`, string literal, `constexpr char[]`).
package bool isBuiltinLengthReceiver(ref const creek.emit_state.EmitState state, const creek.emit_state.EmittedValue emittedVal) {
	if (!emittedVal.valid || state.types is null) return false;
	const info = creek.types.typeOf(*state.types, emittedVal.typeId);
	return info.kind == creek.types.TypeKind.slice
		|| emittedVal.vlaCountName != doir.core.strings.unnamed
		|| ((info.kind == creek.types.TypeKind.array || info.kind == creek.types.TypeKind.vector_) && info.arraySize > 0)
		|| info.kind == creek.types.TypeKind.comptimeString
		|| emittedVal.isStringLiteral;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `creek::pointer(x)` / `x.pointer()` for slices, fixed arrays, VLAs, and strings
/// Lowers `creek::pointer(x)` returning the element pointer (`T *` or `const T *`) for slices, fixed arrays, VLAs, and strings (`CK-Slice`).
package creek.emit_state.EmittedValue emitCreekPointerCall(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (argNodes.length != 1 || depth >= creek.emit_state.maxEmitDepth) {
		cast(void) creek.emit_state.failEmit(state, "`creek::pointer` expects exactly one argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable emittedVal = creek.emit_expr.emitExpression(state, argNodes[0], depth + 1);
	if (!emittedVal.valid) return creek.emit_state.EmittedValue.init;
	return emitPointerOfEmittedValue(state, emittedVal);
}

/// Lowers `x.pointer()` / `creek::pointer(x)` from an already-emitted sequence value (`CK-Slice`).
package creek.emit_state.EmittedValue emitPointerOfEmittedValue(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue emittedVal) @trusted {
	if (!emittedVal.valid || state.types is null) return creek.emit_state.EmittedValue.init;
	const info = creek.types.typeOf(*state.types, emittedVal.typeId);
	if (info.kind == creek.types.TypeKind.slice)
		return loadSliceField(state, emittedVal, 0);
	if (emittedVal.vlaCountName != doir.core.strings.unnamed || (info.kind == creek.types.TypeKind.array && info.arraySize > 0))
		return creek.emit_expr.toRvalue(state, emittedVal);
	if (info.kind == creek.types.TypeKind.comptimeString || emittedVal.isStringLiteral) {
		immutable charPtrType = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), creek.types.PointerQualifiers.const_);
		immutable charPtrDoir = creek.emit_state.emitTypeName(state, charPtrType);
		immutable ptrVal = creek.emit_state.emitUnaryCall(state, charPtrDoir, "std.reinterpret_bits", emittedVal.doirName);
		return creek.emit_state.EmittedValue(ptrVal, charPtrType, false, false, ptrVal != doir.core.strings.refused);
	}
	cast(void) creek.emit_state.failEmit(state, "`creek::pointer` requires a slice `T[]`, fixed array `T[N]`, VLA, or string");
	return creek.emit_state.EmittedValue.init;
}

/// Extra receiver classification for `inferPointerOfType` (`CK-Slice`).
package enum SequenceOrigin : ubyte {
	plain = 0, /// Regular slice, array, or `constexpr char[]` type.
	vla = 1, /// Local variable-length array pointer.
	stringLiteral = 2, /// String literal expression.
}

/// Infers the pointer `TypeId` returned by `x.pointer()` / `creek::pointer(x)` for a sequence type (`CK-Slice`).
package creek.types.TypeId inferPointerOfType(ref creek.emit_state.EmitState state, creek.types.TypeId baseType, SequenceOrigin origin = SequenceOrigin.plain) {
	if (baseType == creek.types.invalidType || state.types is null) return creek.types.invalidType;
	const info = creek.types.typeOf(*state.types, baseType);
	if (info.kind == creek.types.TypeKind.slice)
		return info.fields[0].fieldType;
	if (origin == SequenceOrigin.vla && info.kind == creek.types.TypeKind.pointer)
		return baseType;
	if (info.kind == creek.types.TypeKind.array) {
		immutable quals = info.arrayConstElements ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none;
		return creek.types.makePointer(*state.types, info.inner, quals);
	}
	if (info.kind == creek.types.TypeKind.comptimeString || origin == SequenceOrigin.stringLiteral)
		return creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), creek.types.PointerQualifiers.const_);
	return creek.types.invalidType;
}

/// Evaluates `creek::length(x)` as a compile-time integer constant for fixed arrays `T[N]`, string literals, and `constexpr char[]` (`CK-Slice`).
///
/// Params:
///   state = Emitter state.
///   argNode = Single argument CST node.
///   depth = Recursion depth counter.
///
/// Returns: Constant integer `ConstantValue`, or invalid if `x` is a runtime slice.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(evalCreekLenConstant(state, ecrs.registry.invalidEntity).kind == creek.emit_types.ConstantKind.invalid);
/// ---
creek.emit_types.ConstantValue evalCreekLenConstant(ref creek.emit_state.EmitState state, ecrs.registry.EntityId argNode, size_t depth = 0) @trusted {
	creek.emit_types.ConstantValue result;
	if (argNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return result;
	auto strConst = creek.emit_types.evaluateConstantExpr(state, argNode, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(strConst);
	if (strConst.kind == creek.emit_types.ConstantKind.stringBytes) {
		result.kind = creek.emit_types.ConstantKind.integer;
		result.signedValue = cast(long) fp.string.size(strConst.textValue);
		result.isUnsigned = true;
		return result;
	}
	immutable inferred = creek.emit_types.inferExpressionType(state, argNode, depth + 1);
	if (inferred != creek.types.invalidType && creek.types.typeOf(*state.types, inferred).kind == creek.types.TypeKind.array) {
		result.kind = creek.emit_types.ConstantKind.integer;
		result.signedValue = cast(long) creek.types.typeOf(*state.types, inferred).arraySize;
		result.isUnsigned = true;
	}
	return result;
}


// --- runtime range-based `for` (`CK-RangeFor`) -------------------------------

/// Registers the loop variable of a `for_range_header` speculatively in the active scope for loop type inference & body analysis (`CK-RangeFor`).
///
/// Params:
///   state = Emitter state (caller pushed a temporary scope frame).
///   rangeHeader = `for_range_header` CST entity.
///   depth = Recursion depth counter.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// registerSpeculativeRangeForVar(state, ecrs.registry.invalidEntity);
/// ---
void registerSpeculativeRangeForVar(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, size_t depth = 0) @trusted {
	if (rangeHeader == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	RangeHeaderParts parts = extractRangeHeaderParts(state, rangeHeader);
	if (parts.structPatNode != ecrs.registry.invalidEntity) {
		immutable inferred = inferRangeElementType(state, parts, depth + 1);
		if (inferred.elemType != creek.types.invalidType)
			creek.emit_switch.registerStructPatternInferencePublic(state, parts.structPatNode, inferred.elemType, depth + 1);
		return;
	}
	if (parts.specNode == ecrs.registry.invalidEntity || parts.declNode == ecrs.registry.invalidEntity) return;
	immutable savedFailed = state.failed;
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, parts.specNode, depth + 1);
	state.failed = savedFailed;
	if (!spec.ok) return;
	auto resolved = creek.emit_types.resolveDeclarator(state, parts.declNode, spec.baseType, depth + 1, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok || fp.string.size(resolved.name) == 0) return;

	immutable inferred = inferRangeElementType(state, parts, depth + 1);
	immutable varType = computeRangeVarType(state, spec, resolved, inferred.elemType, inferred.isCustomIter);
	if (varType == creek.types.invalidType) return;
	creek.emit_state.SymbolEntry entry;
	const copy = fp.string.clone(fp.string.slice(resolved.name));
	if (!copy.isNull) {
		entry.name = cast(fp.string.String) copy.get;
		entry.typeId = varType;
		entry.kind = creek.emit_state.SymbolKind.localSlot;
		cast(void) creek.emit_state.registerSymbol(state, entry);
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering runtime range-based `for` statements
/// Lowers a runtime range-based `for (Decl : iterable)` loop statement (`CK-RangeFor`).
///
/// Params:
///   state = Emitter state.
///   rangeHeader = `for_range_header` CST entity.
///   bodyNode = Loop body statement/block CST entity.
///   labelName = Optional loop label name.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitRangeForCore(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, null));
/// ---
bool emitRangeForCore(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, ecrs.registry.EntityId bodyNode, const(char)[] labelName, size_t depth = 0) @trusted {
	if (rangeHeader == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return false;
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	RangeHeaderParts parts = extractRangeHeaderParts(state, rangeHeader);
	if (parts.isAmbiguousDotDot)
		return creek.emit_state.failEmit(state, "ambiguous range `..`; use `..<` (half-open) or `..=` (inclusive)");
	creek.emit_types.DeclSpecResult spec;
	creek.emit_types.DeclaratorResult resolved;
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (parts.structPatNode == ecrs.registry.invalidEntity) {
		spec = creek.emit_types.resolveDeclSpecifiers(state, parts.specNode, depth + 1);
		if (!spec.ok) return creek.emit_state.failEmit(state, "invalid range-`for` variable declaration specifiers");
		resolved = creek.emit_types.resolveDeclarator(state, parts.declNode, spec.baseType, depth + 1, creek.emit_types.specQualifiers(spec));
		if (!resolved.ok || fp.string.size(resolved.name) == 0)
			return creek.emit_state.failEmit(state, "invalid range-`for` loop variable declarator");
	} else if (parts.isIntRange) {
		return creek.emit_state.failEmit(state, "struct destructuring in range-`for` requires a struct or union element type");
	}

	RangeLoopSink sink;
	sink.bodyNode = bodyNode;
	sink.labelName = labelName;
	if (parts.isIntRange)
		return emitIntRangeLoop(state, parts, spec, resolved, sink, depth + 1);
	return emitIterableRangeLoop(state, rangeHeader, parts, spec, resolved, sink, depth + 1);
}


// --- internal helpers: `enum union` lowering ---------------------------------

private const(char)[] extractEnumUnionTagName(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.qualifiedIdentifier)
			return creek.emit_types.extractIdentifierText(state, child);
	}
	return null;
}

private bool lowerEnumUnionBody(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, const(char)[] tagName, ecrs.registry.EntityId node, const(creek.emit_attr.RawAttribute)[] rawAttrs, size_t depth) @trusted {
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

	fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember) deferredMembers;
	scope(exit) fp.dynarray.free(deferredMembers);
	long nextTagValue = 0;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.enumUnionMember) continue;
		if (!collectOneEnumUnionMember(state, recordId, child, nextTagValue, deferredMembers, depth + 1))
			return false;
	}

	if (!creek.types.finalizeTaggedUnionLayout(*state.types, recordId))
		return creek.emit_state.failEmit(state, "out of memory finalizing `enum union` layout");
	immutable recDoir = creek.types.ensureDoirType(*state.types, recordId, state.typesBlock, *state.strings);
	if (recDoir == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory materializing `enum union` DOIR type");
	immutable aggBlockEnt = creek.types.typeOf(*state.types, recordId).doirBlock;
	if (!creek.emit_ns.bindTypeNamespaceDoirBlock(state, typeNs, aggBlockEnt, doir.core.strings.text(*state.strings, recDoir)))
		return false;
	if (!creek.emit_types.exposeRecordAliasInEnclosingNs(state, enclosingNs, tagName, recDoir)) return false;
	if (rawAttrs.length > 0) {
		if (!creek.emit_attr.registerRecordAttrSpec(state, rawAttrs, recordId)) return false;
		if (!creek.emit_attr.applyEntityAttributes(state, rawAttrs, creek.types.AttrTarget.type_, recDoir))
			return false;
	}
	return creek.emit_types.runRecordPhase2(state, fp.dynarray.slice(deferredMembers), depth + 1);
}

/// Collects one `enum_union_member` CST node (variant, method, static assert, or `constexpr` splice) into `recordId`.
package bool collectOneEnumUnionMember(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId memberNode, ref long nextTagValue, ref fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember) deferredMembers, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, memberNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.staticAssertDeclaration)
			return creek.emit_types.evaluateStaticAssert(state, child, depth + 1);
		if (rule == rules.comptimeEnumUnionItem)
			return creek.emit_comptime.emitComptimeEnumUnionItem(state, recordId, child, nextTagValue, deferredMembers, depth + 1);
		if (rule == rules.creekMemberItem)
			return creek.emit_types.handleCreekMemberItem(state, child, &deferredMembers, depth + 1);
		if (rule == rules.creekMemberStorageDecl)
			return creek.emit_types.handleCreekMemberStorageDecl(state, child, &deferredMembers);
		if (rule == rules.enumUnionVariant)
			return registerOneEnumUnionVariant(state, recordId, child, nextTagValue, depth + 1);
	}
	return true;
}

private creek.types.TypeId synthesizeInlineVariantStruct(ref creek.emit_state.EmitState state, ecrs.registry.EntityId inlineStructNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable inlineRec = creek.types.createRecord(*state.types, creek.types.RecordKind.struct_, "");
	if (inlineRec == creek.types.invalidType) return creek.types.invalidType;
	creek.emit_types.BitfieldPackState packState;
	foreach (child; parse.cst.childrenOf(*state.store, inlineStructNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.memberDeclaration) continue;
		if (!creek.emit_types.emitRecordMemberNode(state, inlineRec, creek.types.RecordKind.struct_, child, packState, depth + 1, null))
			return creek.types.invalidType;
	}
	creek.types.markRecordComplete(*state.types, inlineRec);
	return inlineRec;
}

private bool registerOneEnumUnionVariant(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId variantNode, ref long nextTagValue, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const(char)[] variantName;
	ecrs.registry.EntityId inlineStructNode = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) paramNodes;
	scope(exit) fp.dynarray.free(paramNodes);
	foreach (child; parse.cst.childrenOf(*state.store, variantNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.identifier && variantName.length == 0) {
			variantName = creek.emit_types.extractIdentifierText(state, child);
		} else if (rule == rules.enumUnionInlineStruct) {
			inlineStructNode = child;
		} else if (rule == rules.enumUnionParam) {
			if (!fp.dynarray.pushBack(paramNodes, child)) return false;
		} else if (rule == rules.constantExpression) {
			auto folded = creek.emit_types.evaluateConstantExpr(state, child, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer)
				return creek.emit_state.failEmit(state, "`enum union` discriminant must be a compile-time integer");
			nextTagValue = folded.signedValue;
		}
	}
	if (variantName.length == 0) return true;
	if (creek.types.findTaggedVariant(*state.types, recordId, variantName) != fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "duplicate variant name in `enum union`");

	creek.types.TypeId payloadType = creek.types.invalidType;
	auto payloadShape = creek.types.VariantPayloadShape.single;
	const pSlice = fp.dynarray.slice(paramNodes);
	if (inlineStructNode != ecrs.registry.invalidEntity) {
		payloadType = synthesizeInlineVariantStruct(state, inlineStructNode, depth + 1);
		if (payloadType == creek.types.invalidType) return false;
		payloadShape = creek.types.VariantPayloadShape.positionalTuple;
	} else if (pSlice.length == 1) {
		immutable tnNode = creek.emit_types.findDirectChild(state, pSlice[0], rules.typeName);
		payloadType = creek.emit_types.resolveTypeName(state, tnNode, depth + 1);
		if (payloadType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "unresolved payload type in `enum union` variant");
		if (creek.types.typeOf(*state.types, payloadType).kind == creek.types.TypeKind.void_)
			payloadShape = creek.types.VariantPayloadShape.voidUnit;
		else if (creek.types.isIncompleteValueType(*state.types, payloadType))
			return creek.emit_state.failEmit(state, "`enum union` variant payload has incomplete or recursive value type; use a pointer or slice for recursive types");
	} else if (pSlice.length > 1) {
		return creek.emit_state.failEmit(state, "multi-field `enum union` variant uses inline struct syntax (e.g. `Rect { int w; int h; };`)");
	}
	immutable variantIdx = creek.types.addTaggedVariant(*state.types, recordId, variantName, nextTagValue++, payloadType, payloadShape);
	if (variantIdx == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "out of memory registering `enum union` variant");

	creek.emit_state.SymbolEntry sym;
	const nameCopy = fp.string.clone(variantName);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning variant name");
	sym.name = cast(fp.string.String) nameCopy.get;
	sym.typeId = recordId;
	sym.kind = creek.emit_state.SymbolKind.taggedVariantCtor;
	sym.constantValue = cast(long) variantIdx;
	sym.ownerNamespace = state.currentNamespace;
	sym.isDefined = true;
	sym.doirMaterialized = true;
	sym.isExported = state.inExportedScope;
	return creek.emit_state.registerSymbol(state, sym) !is null;
}

/// Builds a tagged-union rvalue of `unionType` for variant `variantIndex` with optional payload SSA value `payloadValId`.
package creek.emit_state.EmittedValue buildTaggedUnionRvalue(ref creek.emit_state.EmitState state, creek.types.TypeId unionType, size_t variantIndex, doir.core.strings.StringId payloadValId) @trusted {
	immutable unionDoir = creek.emit_state.emitTypeName(state, unionType);
	immutable unionPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, unionType));
	immutable slot = creek.emit_state.emitUnaryCall(state, unionPtrDoir, "std.stack.allocate", unionDoir);
	if (slot == doir.core.strings.refused || !creek.emit_init.zeroInitializeLocalSlot(state, slot, unionType))
		return creek.emit_state.EmittedValue.init;

	const info = &creek.types.typeOf(*state.types, unionType);
	immutable tagType = info.fields[0].fieldType;
	immutable tagValue = info.variants[variantIndex].tagValue;
	immutable isNeg = creek.types.isSignedKind(creek.types.typeOf(*state.types, tagType).kind) && tagValue < 0;
	immutable mag = isNeg ? (0UL - cast(ulong) tagValue) : cast(ulong) tagValue;
	immutable tagConst = creek.emit_state.emitRuntimeInteger(state, tagType, mag, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
	immutable tagDoir = creek.emit_state.emitTypeName(state, tagType);
	immutable tagPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, tagType));
	immutable tagFieldEnt = creek.emit_state.ensureFieldEntity(state, unionType, 0);
	immutable tagAddr = creek.emit_state.emitBinaryCall(state, tagPtrDoir, "std.types.field_pointer", slot, tagFieldEnt);
	if (creek.emit_state.emitBinaryCall(state, tagDoir, "std.pointers.store", tagAddr, tagConst) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;

	if (payloadValId != doir.core.strings.unnamed) {
		immutable payUnionType = info.payloadUnionType;
		const payFieldName = fp.string.slice(info.variants[variantIndex].payloadFieldName);
		immutable payFieldIdx = creek.types.findField(*state.types, payUnionType, payFieldName);
		if (payFieldIdx == fp.pointer.notFound) return creek.emit_state.EmittedValue.init;
		immutable payType = info.variants[variantIndex].payloadType;
		immutable payUnionPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, payUnionType));
		immutable payOuterEnt = creek.emit_state.ensureFieldEntity(state, unionType, 1);
		immutable payUnionAddr = creek.emit_state.emitBinaryCall(state, payUnionPtrDoir, "std.types.field_pointer", slot, payOuterEnt);
		immutable payDoir = creek.emit_state.emitTypeName(state, payType);
		immutable payAddr = emitFieldPtrHandlingErased(state, payUnionAddr, payUnionType, payFieldIdx);
		if (payAddr == doir.core.strings.refused
			|| creek.emit_state.emitBinaryCall(state, payDoir, "std.pointers.store", payAddr, payloadValId) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
	}
	immutable loaded = creek.emit_state.emitUnaryCall(state, unionDoir, "std.pointers.load", slot);
	return creek.emit_state.EmittedValue(loaded, unionType, false, false, loaded != doir.core.strings.refused);
}


// --- internal helpers: slice operations --------------------------------------

private struct SliceRangeParts {
	ecrs.registry.EntityId lowNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId highNode = ecrs.registry.invalidEntity;
	const(char)[] opText;
}

private SliceRangeParts extractSliceRangeParts(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode) @trusted {
	SliceRangeParts parts;
	const rules = &state.grammar.rules;
	bool sawOp = false;
	foreach (child; parse.cst.childrenOf(*state.store, suffixNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.sliceRangeOp) {
			parts.opText = creek.emit_types.cstTrimmedText(state, child);
			sawOp = true;
		} else if (rule == rules.sliceBound) {
			if (!sawOp) parts.lowNode = child;
			else parts.highNode = child;
		}
	}
	return parts;
}

private struct SliceBaseParts {
	doir.core.strings.StringId ptrId = doir.core.strings.refused;
	doir.core.strings.StringId lenId = doir.core.strings.refused;
	creek.types.TypeId elemType = creek.types.invalidType;
	bool elemIsConst = false;
	bool hasKnownLen = false;
}

private bool decomposeSliceBase(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue base, ref SliceBaseParts output) @trusted {
	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	const info = creek.types.typeOf(*state.types, base.typeId);
	if (info.kind == creek.types.TypeKind.slice) {
		immutable pVal = loadSliceField(state, base, 0);
		immutable lVal = loadSliceField(state, base, 1);
		if (!pVal.valid || !lVal.valid) return false;
		output = SliceBaseParts(pVal.doirName, lVal.doirName, info.inner, info.arrayConstElements, true);
		return true;
	}
	if (info.kind == creek.types.TypeKind.array) {
		if (!base.isLvalue) return creek.emit_state.failEmit(state, "cannot slice a non-addressable array value");
		output.elemType = info.inner;
		output.elemIsConst = info.arrayConstElements || base.isConst;
		output.ptrId = base.doirName;
		output.lenId = creek.emit_state.emitRuntimeInteger(state, sizeType, cast(ulong) info.arraySize, creek.emit_state.SignKind.positive);
		output.hasKnownLen = true;
		return output.lenId != doir.core.strings.refused;
	}
	if (info.kind == creek.types.TypeKind.comptimeString || base.isStringLiteral) {
		output.elemType = creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
		output.elemIsConst = true;
		output.ptrId = base.doirName;
		output.lenId = creek.emit_state.emitRuntimeInteger(state, sizeType, cast(ulong) base.comptimeStringLen, creek.emit_state.SignKind.positive);
		output.hasKnownLen = true;
		return output.lenId != doir.core.strings.refused;
	}
	immutable rval = creek.emit_expr.toRvalue(state, base);
	if (!rval.valid || creek.types.typeOf(*state.types, rval.typeId).kind != creek.types.TypeKind.pointer)
		return creek.emit_state.failEmit(state, "slice range expression requires a slice, array, string, or pointer");
	const ptrInfo = creek.types.typeOf(*state.types, rval.typeId);
	output.elemType = ptrInfo.inner;
	output.elemIsConst = (cast(ubyte) ptrInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	output.ptrId = rval.doirName;
	if (base.vlaCountName != doir.core.strings.unnamed) {
		output.lenId = base.vlaCountName;
		output.hasKnownLen = true;
	} else {
		output.hasKnownLen = false;
	}
	return true;
}

/// Loads field `fieldIndex` (`0` = pointer, `1` = length) from a slice `EmittedValue`.
package creek.emit_state.EmittedValue loadSliceField(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue sliceVal, size_t fieldIndex) @trusted {
	immutable sliceType = sliceVal.typeId;
	immutable fieldType = creek.types.typeOf(*state.types, sliceType).fields[fieldIndex].fieldType;
	immutable fieldDoir = creek.emit_state.emitTypeName(state, fieldType);

	doir.core.strings.StringId sliceAddr = sliceVal.doirName;
	if (!sliceVal.isLvalue) {
		immutable sliceDoir = creek.emit_state.emitTypeName(state, sliceType);
		immutable slicePtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, sliceType));
		sliceAddr = creek.emit_state.emitUnaryCall(state, slicePtrDoir, "std.stack.allocate", sliceDoir);
		if (sliceAddr == doir.core.strings.refused
			|| creek.emit_state.emitBinaryCall(state, sliceDoir, "std.pointers.store", sliceAddr, sliceVal.doirName) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
	}
	immutable fAddr = emitFieldPtrHandlingErased(state, sliceAddr, sliceType, fieldIndex);
	if (fAddr == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable loaded = creek.emit_state.emitUnaryCall(state, fieldDoir, "std.pointers.load", fAddr);
	return creek.emit_state.EmittedValue(loaded, fieldType, false, false, loaded != doir.core.strings.refused);
}

/// Emits a typed pointer to `recordType.fields[fieldIndex]` inside `recordAddr`, bitcasting `std.byte_pointer*` when the field uses pointer erasure for recursive types.
package doir.core.strings.StringId emitFieldPtrHandlingErased(ref creek.emit_state.EmitState state, doir.core.strings.StringId recordAddr, creek.types.TypeId recordType, size_t fieldIndex) @trusted {
	if (recordAddr == doir.core.strings.refused || recordType == creek.types.invalidType)
		return doir.core.strings.refused;
	const fieldInfo = &creek.types.typeOf(*state.types, recordType).fields[fieldIndex];
	immutable fieldType = fieldInfo.fieldType;
	immutable isErased = fieldInfo.erasedPointer;
	immutable fieldPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, fieldType));
	immutable fieldEnt = creek.emit_state.ensureFieldEntity(state, recordType, fieldIndex);
	if (isErased) {
		immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
		immutable voidPtrPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, voidPtr));
		immutable rawAddr = creek.emit_state.emitBinaryCall(state, voidPtrPtrDoir, "std.types.field_pointer", recordAddr, fieldEnt);
		return creek.emit_state.emitUnaryCall(state, fieldPtrDoir, "std.reinterpret_bits", rawAddr);
	}
	return creek.emit_state.emitBinaryCall(state, fieldPtrDoir, "std.types.field_pointer", recordAddr, fieldEnt);
}


// --- internal helpers: runtime range-based `for` -----------------------------

private struct RangeHeaderParts {
	ecrs.registry.EntityId specNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId declNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId structPatNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId iterableExpr = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId lowNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId highNode = ecrs.registry.invalidEntity;
	bool isIntRange = false;
	bool isInclusive = false;
	bool isAmbiguousDotDot = false;
}

private RangeHeaderParts extractRangeHeaderParts(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader) @trusted {
	RangeHeaderParts parts;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, rangeHeader)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.declarationSpecifiers) parts.specNode = child;
		else if (rule == rules.declarator) parts.declNode = child;
		else if (rule == rules.structPattern) parts.structPatNode = child;
		else if (rule == rules.rangeIterable) {
			foreach (sub; parse.cst.childrenOf(*state.store, child)) {
				immutable subRule = parse.cst.syntaxNodeOf(*state.store, sub).ruleId;
				if (subRule == rules.rangeForOp) {
					const opTxt = creek.emit_types.cstTrimmedText(state, sub);
					parts.isIntRange = true;
					parts.isInclusive = opTxt == "..=";
					parts.isAmbiguousDotDot = opTxt == "..";
				} else if (subRule == rules.assignmentExpression) {
					if (parts.lowNode == ecrs.registry.invalidEntity) parts.lowNode = sub;
					else parts.highNode = sub;
				} else if (subRule == rules.expression) {
					parts.iterableExpr = sub;
				}
			}
		}
	}
	return parts;
}

private struct InferredRangeElem {
	creek.types.TypeId elemType = creek.types.invalidType;
	bool isCustomIter = false;
}

private InferredRangeElem inferRangeElementType(ref creek.emit_state.EmitState state, ref const RangeHeaderParts parts, size_t depth) @trusted {
	if (parts.isIntRange) {
		immutable lowT = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, parts.lowNode, depth));
		immutable highT = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, parts.highNode, depth));
		immutable unified = creek.emit_types.unifyBranchTypes(*state.types, lowT, highT);
		return InferredRangeElem(unified != creek.types.invalidType ? unified : creek.types.builtinType(*state.types, creek.types.TypeKind.int_), false);
	}
	immutable iterType = creek.emit_types.inferExpressionType(state, parts.iterableExpr, depth);
	if (iterType == creek.types.invalidType) return InferredRangeElem.init;
	const info = creek.types.typeOf(*state.types, iterType);
	if (info.kind == creek.types.TypeKind.array || info.kind == creek.types.TypeKind.slice)
		return InferredRangeElem(info.inner, false);
	if (info.kind == creek.types.TypeKind.pointer) {
		const rawIterText = creek.emit_types.cstTrimmedText(state, parts.iterableExpr);
		const vlaSym = rawIterText.length > 0 ? creek.emit_state.lookupSymbol(state, rawIterText) : null;
		if (vlaSym !is null && vlaSym.isVla) return InferredRangeElem(info.inner, false);
	}
	if (info.kind == creek.types.TypeKind.record) {
		creek.types.TypeId activeRec = iterType;
		if (const iterMethod = lookupRecordMethodByName(state, activeRec, "operatorfor")) {
			immutable retT = creek.types.typeOf(*state.types, iterMethod.typeId).inner;
			if (retT != creek.types.invalidType && creek.types.typeOf(*state.types, retT).kind == creek.types.TypeKind.record)
				activeRec = retT;
		}
		if (const nextMethod = lookupRecordMethodByName(state, activeRec, "operatornext")) {
			immutable optT = creek.types.typeOf(*state.types, nextMethod.typeId).inner;
			if (optT != creek.types.invalidType && creek.types.typeOf(*state.types, optT).isTaggedUnion) {
				immutable someIdx = creek.types.findTaggedVariant(*state.types, optT, "Value");
				if (someIdx != fp.pointer.notFound)
					return InferredRangeElem(creek.types.typeOf(*state.types, optT).variants[someIdx].payloadType, true);
			}
		}
	}
	return InferredRangeElem.init;
}

private size_t pointerIndirectionDepth(ref const creek.types.TypeTable types, creek.types.TypeId typeId) {
	size_t depth = 0;
	creek.types.TypeId cursor = typeId;
	while (cursor != creek.types.invalidType && creek.types.typeOf(types, cursor).kind == creek.types.TypeKind.pointer && depth < 32) {
		++depth;
		cursor = creek.types.typeOf(types, cursor).inner;
	}
	return depth;
}

private bool isSeqRangePtrBinding(ref const creek.types.TypeTable types, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_types.DeclaratorResult resolved, creek.types.TypeId elemType) {
	if (spec.isAuto && !spec.hasTypeSpec)
		return creek.types.typeOf(types, resolved.fullType).kind == creek.types.TypeKind.pointer;
	immutable varPtrDepth = pointerIndirectionDepth(types, resolved.fullType);
	if (varPtrDepth == 0) return false;
	immutable elemPtrDepth = pointerIndirectionDepth(types, elemType);
	return varPtrDepth == elemPtrDepth + 1;
}

private creek.types.TypeId computeRangeVarType(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_types.DeclaratorResult resolved, creek.types.TypeId elemType, bool isCustomIter) {
	if (spec.isAuto && !spec.hasTypeSpec) {
		if (elemType == creek.types.invalidType) return creek.types.invalidType;
		const fullInfo = creek.types.typeOf(*state.types, resolved.fullType);
		if (fullInfo.kind == creek.types.TypeKind.pointer) {
			const elemInfo = creek.types.typeOf(*state.types, elemType);
			if (isCustomIter && elemInfo.kind == creek.types.TypeKind.pointer)
				return creek.types.makePointer(*state.types, elemInfo.inner, fullInfo.pointerQuals);
			return creek.types.makePointer(*state.types, elemType, fullInfo.pointerQuals);
		}
		return elemType;
	}
	return resolved.fullType;
}

private struct RangeLoopSink {
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	const(char)[] labelName;
}

private bool emitIntRangeLoop(ref creek.emit_state.EmitState state, ref const RangeHeaderParts parts, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_types.DeclaratorResult resolved, ref const RangeLoopSink sink, size_t depth) @trusted {
	immutable lowVal = creek.emit_expr.emitRvalue(state, parts.lowNode, depth);
	immutable highVal = creek.emit_expr.emitRvalue(state, parts.highNode, depth);
	if (!lowVal.valid || !highVal.valid) return false;
	creek.types.TypeId iterType = resolved.fullType;
	if (spec.isAuto && !spec.hasTypeSpec) {
		immutable unified = creek.emit_types.unifyBranchTypes(*state.types, lowVal.typeId, highVal.typeId);
		iterType = unified != creek.types.invalidType ? unified : creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	}
	if (!creek.types.isIntegerKind(creek.types.typeOf(*state.types, iterType).kind))
		return creek.emit_state.failEmit(state, "range-`for` integer range variable must have an integer type");

	immutable iterDoir = creek.emit_state.emitTypeName(state, iterType);
	immutable iterPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, iterType));
	immutable curSlot = creek.emit_state.emitUnaryCall(state, iterPtrDoir, "std.stack.allocate", iterDoir);
	immutable lowConv = creek.emit_state.emitConvert(state, lowVal.doirName, lowVal.typeId, iterType);
	immutable highConv = creek.emit_state.emitConvert(state, highVal.doirName, highVal.typeId, iterType);
	if (curSlot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, iterDoir, "std.pointers.store", curSlot, lowConv) == doir.core.strings.refused)
		return false;

	if (!bindLocalLoopVar(state, fp.string.slice(resolved.name), curSlot, iterType, creek.emit_types.isConstBinding(state, resolved.topQuals)))
		return false;

	immutable condLbl = creek.emit_state.freshName(state, "_rfor_cond_");
	immutable stepLbl = creek.emit_state.freshName(state, "_rfor_step_");
	immutable endLbl = creek.emit_state.freshName(state, "_rfor_end_");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");

	if (parts.isInclusive) {
		immutable emptyInc = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_greater", lowConv, highConv);
		cast(void) creek.emit_state.emitBinaryCall(state, voidDoir, "std.jump_to_if", emptyInc, endLbl);
	}
	emitPlaceLabelLocal(state, condLbl);
	if (!parts.isInclusive) {
		immutable curVal = creek.emit_state.emitUnaryCall(state, iterDoir, "std.pointers.load", curSlot);
		immutable keepGoing = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_less", curVal, highConv);
		immutable doneFlag = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", keepGoing);
		cast(void) creek.emit_state.emitBinaryCall(state, voidDoir, "std.jump_to_if", doneFlag, endLbl);
	}

	if (!emitRangeLoopBodyIteration(state, sink, endLbl, stepLbl, depth + 1))
		return false;

	emitPlaceLabelLocal(state, stepLbl);
	state.blockTerminated = false;
	immutable curAtStep = creek.emit_state.emitUnaryCall(state, iterDoir, "std.pointers.load", curSlot);
	if (parts.isInclusive) {
		immutable canAdvance = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_less", curAtStep, highConv);
		immutable doneAtStep = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", canAdvance);
		cast(void) creek.emit_state.emitBinaryCall(state, voidDoir, "std.jump_to_if", doneAtStep, endLbl);
	}
	immutable oneId = creek.emit_state.emitRuntimeInteger(state, iterType, 1UL, creek.emit_state.SignKind.positive);
	immutable nextVal = creek.emit_state.emitBinaryCall(state, iterDoir, "std.integer.add", curAtStep, oneId);
	if (creek.emit_state.emitBinaryCall(state, iterDoir, "std.pointers.store", curSlot, nextVal) == doir.core.strings.refused)
		return false;
	emitJumpLabelLocal(state, condLbl);
	emitPlaceLabelLocal(state, endLbl);
	state.blockTerminated = false;
	return true;
}

private bool emitIterableRangeLoop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, ref const RangeHeaderParts parts, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_types.DeclaratorResult resolved, ref const RangeLoopSink sink, size_t depth) @trusted {
	immutable iterVal = creek.emit_expr.emitExpression(state, parts.iterableExpr, depth);
	if (!iterVal.valid) return false;
	const iterInfo = creek.types.typeOf(*state.types, iterVal.typeId);
	if (iterInfo.kind == creek.types.TypeKind.array || iterInfo.kind == creek.types.TypeKind.slice
		|| (iterInfo.kind == creek.types.TypeKind.pointer && iterVal.vlaCountName != doir.core.strings.unnamed))
		return emitSeqRangeLoop(state, rangeHeader, parts.structPatNode, iterVal, spec, resolved, sink, depth + 1);
	if (iterInfo.kind == creek.types.TypeKind.record)
		return emitCustomIteratorLoop(state, rangeHeader, parts.structPatNode, iterVal, spec, resolved, sink, depth + 1);
	return creek.emit_state.failEmit(state, "range-`for` iterable must be an integer range, array, slice, or custom range with `operator++`");
}

private bool allocRangeLoopSlot(ref creek.emit_state.EmitState state, creek.types.TypeId varType, const(char)[] nameSlice, creek.types.PointerQualifiers topQuals, ref doir.core.strings.StringId varDoirOut, ref doir.core.strings.StringId varSlotOut) {
	varDoirOut = creek.emit_state.emitTypeName(state, varType);
	immutable varPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, varType));
	varSlotOut = creek.emit_state.emitUnaryCall(state, varPtrDoir, "std.stack.allocate", varDoirOut);
	return bindLocalLoopVar(state, nameSlice, varSlotOut, varType, creek.emit_types.isConstBinding(state, topQuals));
}

private bool emitSeqRangeLoop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, ecrs.registry.EntityId structPatNode, const creek.emit_state.EmittedValue seqVal, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_types.DeclaratorResult resolved, ref const RangeLoopSink sink, size_t depth) @trusted {
	SliceBaseParts sequence;
	if (!decomposeSliceBase(state, seqVal, sequence)) return false;
	immutable isDestruct = structPatNode != ecrs.registry.invalidEntity;
	immutable isPtrVar = !isDestruct && isSeqRangePtrBinding(*state.types, spec, resolved, sequence.elemType);
	creek.types.TypeId varType = sequence.elemType;
	doir.core.strings.StringId varDoir = doir.core.strings.unnamed;
	doir.core.strings.StringId varSlot = doir.core.strings.unnamed;
	if (!isDestruct) {
		varType = computeRangeVarType(state, spec, resolved, sequence.elemType, false);
		if (isPtrVar && sequence.elemIsConst && (cast(ubyte) creek.types.typeOf(*state.types, varType).pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) == 0)
			return creek.emit_state.failEmit(state, "cannot bind mutable element pointer in range-`for` over `const` array or slice");
		if (!allocRangeLoopSlot(state, varType, fp.string.slice(resolved.name), resolved.topQuals, varDoir, varSlot))
			return false;
	}
	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable sizeDoir = creek.emit_state.emitTypeName(state, sizeType);
	immutable idxSlot = allocZeroSizeSlot(state);
	immutable elemPtrType = creek.types.makePointer(*state.types, sequence.elemType, sequence.elemIsConst ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none);
	immutable elemPtrDoir = creek.emit_state.emitTypeName(state, elemPtrType);
	immutable typedBasePtr = creek.emit_state.emitUnaryCall(state, elemPtrDoir, "std.reinterpret_bits", sequence.ptrId);

	immutable condLbl = creek.emit_state.freshName(state, "_sfor_cond_");
	immutable stepLbl = creek.emit_state.freshName(state, "_sfor_step_");
	immutable endLbl = creek.emit_state.freshName(state, "_sfor_end_");

	emitPlaceLabelLocal(state, condLbl);
	immutable curIdx = creek.emit_state.emitUnaryCall(state, sizeDoir, "std.pointers.load", idxSlot);
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable doneFlag = creek.emit_state.emitUnaryCall(state, u1Doir, "std.logical_not", creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_less", curIdx, sequence.lenId));
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", doneFlag, endLbl);

	immutable elemAddr = creek.emit_state.emitBinaryCall(state, elemPtrDoir, "std.pointers.element_pointer", typedBasePtr, curIdx);
	if (isDestruct) {
		auto elemLval = creek.emit_state.EmittedValue(elemAddr, sequence.elemType, true, false, true);
		elemLval.isConst = sequence.elemIsConst;
		if (!emitDestructuredRangeIteration(state, rangeHeader, structPatNode, elemLval, sink, endLbl, stepLbl, depth + 1)) return false;
	} else {
		immutable boundVal = isPtrVar
			? creek.emit_state.emitConvert(state, elemAddr, elemPtrType, varType)
			: creek.emit_state.emitConvert(state, creek.emit_state.emitUnaryCall(state, creek.emit_state.emitTypeName(state, sequence.elemType), "std.pointers.load", elemAddr), sequence.elemType, varType);
		if (creek.emit_state.emitBinaryCall(state, varDoir, "std.pointers.store", varSlot, boundVal) == doir.core.strings.refused) return false;
		if (!emitRangeLoopBodyIteration(state, sink, endLbl, stepLbl, depth + 1)) return false;
	}

	emitPlaceLabelLocal(state, stepLbl);
	state.blockTerminated = false;
	immutable nextIdx = creek.emit_state.emitBinaryCall(state, sizeDoir, "std.integer.add", creek.emit_state.emitUnaryCall(state, sizeDoir, "std.pointers.load", idxSlot), creek.emit_state.emitRuntimeInteger(state, sizeType, 1UL, creek.emit_state.SignKind.positive));
	if (creek.emit_state.emitBinaryCall(state, sizeDoir, "std.pointers.store", idxSlot, nextIdx) == doir.core.strings.refused) return false;
	emitJumpLabelLocal(state, condLbl);
	emitPlaceLabelLocal(state, endLbl);
	state.blockTerminated = false;
	return true;
}

private bool emitDestructuredRangeIteration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, ecrs.registry.EntityId structPatNode, creek.emit_state.EmittedValue elemLval, ref const RangeLoopSink sink, doir.core.strings.StringId endLbl, doir.core.strings.StringId stepLbl, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	if (!creek.emit_switch.emitStructDestructuringValue(state, rangeHeader, structPatNode, elemLval, depth))
		return false;
	return emitRangeLoopBodyIteration(state, sink, endLbl, stepLbl, depth);
}

private doir.core.strings.StringId emitCustomIterStepPayloadAddr(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue activeIter, ref const creek.emit_state.SymbolEntry nextMethod, creek.types.TypeId optType, size_t noneIdx, size_t someIdx, doir.core.strings.StringId natExit) @trusted {
	immutable stepOpt = callZeroArgMethod(state, activeIter, nextMethod);
	if (!stepOpt.valid) return doir.core.strings.refused;
	immutable optSlot = materializeRecordSlot(state, stepOpt);
	if (!optSlot.valid) return doir.core.strings.refused;
	immutable tagType = creek.types.typeOf(*state.types, optType).fields[0].fieldType;
	immutable tagDoir = creek.emit_state.emitTypeName(state, tagType);
	immutable tagPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, tagType));
	immutable tagAddr = creek.emit_state.emitBinaryCall(state, tagPtrDoir, "std.types.field_pointer", optSlot.doirName, creek.emit_state.ensureFieldEntity(state, optType, 0));
	immutable tagVal = creek.emit_state.emitUnaryCall(state, tagDoir, "std.pointers.load", tagAddr);
	immutable noneTagId = creek.emit_state.emitRuntimeInteger(state, tagType, cast(ulong) creek.types.typeOf(*state.types, optType).variants[noneIdx].tagValue, creek.emit_state.SignKind.positive);
	immutable isDone = creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.u1"), "std.integer.is_equal", tagVal, noneTagId);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", isDone, natExit);

	immutable payUnionType = creek.types.typeOf(*state.types, optType).payloadUnionType;
	const payFieldName = fp.string.slice(creek.types.typeOf(*state.types, optType).variants[someIdx].payloadFieldName);
	immutable payFieldIdx = creek.types.findField(*state.types, payUnionType, payFieldName);
	immutable payUnionPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, payUnionType));
	immutable payUnionAddr = creek.emit_state.emitBinaryCall(state, payUnionPtrDoir, "std.types.field_pointer", optSlot.doirName, creek.emit_state.ensureFieldEntity(state, optType, 1));
	return emitFieldPtrHandlingErased(state, payUnionAddr, payUnionType, payFieldIdx);
}

private bool emitCustomIteratorLoop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeader, ecrs.registry.EntityId structPatNode, const creek.emit_state.EmittedValue rangeVal, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_types.DeclaratorResult resolved, ref const RangeLoopSink sink, size_t depth) @trusted {
	creek.emit_state.EmittedValue activeIter = materializeRecordSlot(state, rangeVal);
	if (!activeIter.valid) return false;
	if (const iterMethod = lookupRecordMethodByName(state, activeIter.typeId, "operatorfor")) {
		immutable iterRes = callZeroArgMethod(state, activeIter, *iterMethod);
		if (!iterRes.valid) return false;
		activeIter = materializeRecordSlot(state, iterRes);
		if (!activeIter.valid) return false;
	}
	const nextMethod = lookupRecordMethodByName(state, activeIter.typeId, "operatornext");
	if (nextMethod is null)
		return creek.emit_state.failEmit(state, "custom range-`for` type must define `operator next` returning an `Option`-like `enum union`");
	immutable optType = creek.types.typeOf(*state.types, nextMethod.typeId).inner;
	if (optType == creek.types.invalidType || !creek.types.typeOf(*state.types, optType).isTaggedUnion)
		return creek.emit_state.failEmit(state, "custom range `operator next` must return an `enum union` with `None` and `Value(T)` variants");
	immutable noneIdx = creek.types.findTaggedVariant(*state.types, optType, "None");
	immutable someIdx = creek.types.findTaggedVariant(*state.types, optType, "Value");
	if (noneIdx == fp.pointer.notFound || someIdx == fp.pointer.notFound || !creek.types.typeOf(*state.types, optType).variants[someIdx].hasPayload)
		return creek.emit_state.failEmit(state, "custom range `operator next` return type must have `None` and `Value(T)` variants");

	immutable elemType = creek.types.typeOf(*state.types, optType).variants[someIdx].payloadType;
	immutable isDestruct = structPatNode != ecrs.registry.invalidEntity;
	immutable takeAddressOfValue = !isDestruct
		&& creek.types.typeOf(*state.types, resolved.fullType).kind == creek.types.TypeKind.pointer
		&& creek.types.typeOf(*state.types, elemType).kind != creek.types.TypeKind.pointer;
	creek.types.TypeId varType = elemType;
	doir.core.strings.StringId varDoir = doir.core.strings.unnamed;
	doir.core.strings.StringId varSlot = doir.core.strings.unnamed;
	if (!isDestruct) {
		varType = resolveCustomRangeVarType(state, spec, resolved, elemType, takeAddressOfValue);
		if (varType == creek.types.invalidType || !allocRangeLoopSlot(state, varType, fp.string.slice(resolved.name), resolved.topQuals, varDoir, varSlot))
			return false;
	}
	immutable condLbl = creek.emit_state.freshName(state, "_cfor_cond_");
	immutable endLbl = creek.emit_state.freshName(state, "_cfor_end_");

	emitPlaceLabelLocal(state, condLbl);
	immutable elemAddr = emitCustomIterStepPayloadAddr(state, activeIter, *nextMethod, optType, noneIdx, someIdx, endLbl);
	if (elemAddr == doir.core.strings.refused) return false;

	if (isDestruct) {
		auto elemLval = creek.emit_state.EmittedValue(elemAddr, elemType, true, false, true);
		if (!emitDestructuredRangeIteration(state, rangeHeader, structPatNode, elemLval, sink, endLbl, condLbl, depth + 1)) return false;
	} else {
		immutable boundVal = takeAddressOfValue
			? creek.emit_state.emitConvert(state, elemAddr, creek.types.makePointer(*state.types, elemType), varType)
			: creek.emit_state.emitConvert(state, creek.emit_state.emitUnaryCall(state, creek.emit_state.emitTypeName(state, elemType), "std.pointers.load", elemAddr), elemType, varType);
		if (creek.emit_state.emitBinaryCall(state, varDoir, "std.pointers.store", varSlot, boundVal) == doir.core.strings.refused) return false;
		if (!emitRangeLoopBodyIteration(state, sink, endLbl, condLbl, depth + 1)) return false;
	}
	emitJumpLabelLocal(state, condLbl);
	emitPlaceLabelLocal(state, endLbl);
	state.blockTerminated = false;
	return true;
}

private creek.types.TypeId resolveCustomRangeVarType(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ref const creek.emit_types.DeclaratorResult resolved, creek.types.TypeId elemType, bool takeAddressOfValue) {
	creek.types.TypeId varType = computeRangeVarType(state, spec, resolved, elemType, true);
	if (varType == creek.types.invalidType) return creek.types.invalidType;
	const varInfo = creek.types.typeOf(*state.types, varType);
	const elemInfo = creek.types.typeOf(*state.types, elemType);
	if (takeAddressOfValue) {
		immutable ptrIsConst = (cast(ubyte) varInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (!ptrIsConst) {
			cast(void) creek.emit_state.failEmit(state, "cannot bind non-`const` pointer to value-yielding range; use `const auto *` or a pointer-yielding range such as `creek::reverse_mutable` or `creek::enumerate_mutable`");
			return creek.types.invalidType;
		}
		return creek.types.makePointer(*state.types, elemType, creek.types.PointerQualifiers.const_);
	}
	if (varInfo.kind == creek.types.TypeKind.pointer && elemInfo.kind == creek.types.TypeKind.pointer) {
		immutable srcConst = (cast(ubyte) elemInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		immutable dstConst = (cast(ubyte) varInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (srcConst && !dstConst) {
			cast(void) creek.emit_state.failEmit(state, "cannot bind mutable element pointer in range-`for` over `const` pointer range");
			return creek.types.invalidType;
		}
	}
	return varType;
}

private bool emitRangeLoopBodyIteration(ref creek.emit_state.EmitState state, ref const RangeLoopSink sink, doir.core.strings.StringId endLbl, doir.core.strings.StringId stepLbl, size_t depth) @trusted {
	creek.emit_state.LoopTargets target;
	target.breakLabel = endLbl;
	target.continueLabel = stepLbl;
	target.kind = creek.emit_state.LoopKind.statementLoop;
	if (!creek.emit_state.pushLoopTarget(state, target, sink.labelName)) return false;
	scope(exit) creek.emit_state.popLoopTarget(state);
	return creek.emit_stmt.emitSingleStatementBranch(state, sink.bodyNode, depth);
}

private doir.core.strings.StringId allocZeroSizeSlot(ref creek.emit_state.EmitState state) {
	immutable sizeType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable sizeDoir = creek.emit_state.emitTypeName(state, sizeType);
	immutable sizePtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, sizeType));
	immutable slot = creek.emit_state.emitUnaryCall(state, sizePtrDoir, "std.stack.allocate", sizeDoir);
	immutable zeroId = creek.emit_state.emitRuntimeInteger(state, sizeType, 0UL, creek.emit_state.SignKind.positive);
	cast(void) creek.emit_state.emitBinaryCall(state, sizeDoir, "std.pointers.store", slot, zeroId);
	return slot;
}

private bool bindLocalLoopVar(ref creek.emit_state.EmitState state, const(char)[] varName, doir.core.strings.StringId slotId, creek.types.TypeId varType, bool isConst) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(varName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering range-`for` variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.localSlot;
	entry.isConst = isConst;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

/// Materializes a record rvalue or lvalue into a fresh addressable stack slot for tag/payload inspection.
package creek.emit_state.EmittedValue materializeRecordSlot(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawVal) {
	immutable rval = creek.emit_expr.toRvalue(state, rawVal);
	if (!rval.valid) return creek.emit_state.EmittedValue.init;
	immutable recDoir = creek.emit_state.emitTypeName(state, rval.typeId);
	immutable recPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, rval.typeId));
	immutable slot = creek.emit_state.emitUnaryCall(state, recPtrDoir, "std.stack.allocate", recDoir);
	if (slot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", slot, rval.doirName) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(slot, rval.typeId, true, false, true);
}

private bool matchesSingleRecordParam(ref const creek.types.TypeTable types, creek.types.TypeId fnType, creek.types.TypeId recordId) {
	if (fnType == creek.types.invalidType) return false;
	const fnInfo = creek.types.typeOf(types, fnType);
	if (fp.dynarray.size(fnInfo.parameters) != 1) return false;
	immutable p0 = fnInfo.parameters[0];
	const p0Info = creek.types.typeOf(types, p0);
	return p0 == recordId || (p0Info.kind == creek.types.TypeKind.pointer && p0Info.inner == recordId);
}

private const(creek.emit_state.SymbolEntry)* findUnaryMethodInSymbol(ref const creek.emit_state.EmitState state, const(creek.emit_state.SymbolEntry)* sym, creek.types.TypeId recordId) {
	if (sym is null) return null;
	if (sym.kind == creek.emit_state.SymbolKind.functionDecl && matchesSingleRecordParam(*state.types, sym.typeId, recordId))
		return sym;
	if (sym.kind == creek.emit_state.SymbolKind.overloadSet && sym.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
		foreach (ref member; fp.dynarray.slice(state.overloadSets[sym.overloadSetIndex].members)) {
			if (member.kind == creek.emit_state.SymbolKind.functionDecl && matchesSingleRecordParam(*state.types, member.typeId, recordId))
				return &member;
		}
	}
	return null;
}

private const(creek.emit_state.SymbolEntry)* lookupRecordMethodByName(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, const(char)[] methodName) {
	if (recordId == creek.types.invalidType) return null;
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, recordId);
	if (typeNs != 0 && typeNs < fp.dynarray.size(state.namespaces)) {
		foreach (ref sym; fp.dynarray.slice(state.namespaces[typeNs].symbols)) {
			if (fp.string.slice(sym.name) != methodName) continue;
			if (const matched = findUnaryMethodInSymbol(state, &sym, recordId))
				return matched;
		}
	}
	return findUnaryMethodInSymbol(state, creek.emit_state.lookupSymbol(state, methodName), recordId);
}

private creek.emit_state.EmittedValue callZeroArgMethod(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiverSlot, ref const creek.emit_state.SymbolEntry methodSym) {
	const fnInfo = creek.types.typeOf(*state.types, methodSym.typeId);
	if (fp.dynarray.size(fnInfo.parameters) != 1) {
		cast(void) creek.emit_state.failEmit(state, "range protocol method must take only `self`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable p0 = fnInfo.parameters[0];
	doir.core.strings.StringId recvArg = receiverSlot.doirName;
	if (creek.types.typeOf(*state.types, p0).kind == creek.types.TypeKind.pointer) {
		immutable p0Doir = creek.emit_state.emitTypeName(state, p0);
		recvArg = creek.emit_state.emitUnaryCall(state, p0Doir, "std.reinterpret_bits", receiverSlot.doirName);
	} else {
		immutable loaded = creek.emit_expr.toRvalue(state, receiverSlot);
		if (!loaded.valid) return creek.emit_state.EmittedValue.init;
		recvArg = loaded.doirName;
	}
	immutable retType = fnInfo.inner;
	immutable retDoir = creek.emit_state.emitTypeName(state, retType);
	immutable calleeName = doir.core.strings.intern(*state.strings, fp.string.slice(methodSym.doirName));
	immutable resName = creek.emit_state.freshName(state, "_rng_");
	immutable doir.core.strings.StringId[1] callArgs = [recvArg];
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeName, callArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, retType, false, false, true);
}

/// Places DOIR control-flow label `labelId` in the active block.
package void emitPlaceLabelLocal(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelId) {
	immutable lblDoir = doir.core.strings.intern(*state.strings, "std.label");
	immutable callee = doir.core.strings.intern(*state.strings, "std.place_label");
	if (doir.core.builders.pushCall(state.activeBlock, labelId, lblDoir, callee, null) == ecrs.registry.invalidEntity)
		cast(void) creek.emit_state.failEmit(state, "out of memory emitting label");
}

/// Emits an unconditional DOIR `std.jump_to` transfer to `labelId`.
package void emitJumpLabelLocal(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelId) {
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable callee = doir.core.strings.intern(*state.strings, "std.jump_to");
	immutable doir.core.strings.StringId[1] jumpArgs = [labelId];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, callee, jumpArgs[]) == ecrs.registry.invalidEntity)
		cast(void) creek.emit_state.failEmit(state, "out of memory emitting jump_to");
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting call arguments from a call suffix
private void collectArgNodesLocal(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == state.grammar.rules.argumentExpression)
			cast(void) fp.dynarray.pushBack(output, child);
		else
			collectArgNodesLocal(state, child, output, depth + 1);
	}
}


// --- Option/Result wrapper classification & payload helpers ------------------

/// Classification of a two-variant `enum union` as `Option`-shaped (`Value`/`None`) or `Result`-shaped (`Ok`/`Error`).
package enum TryWrapperKind : ubyte {
	invalid = 0, /// Not an `Option`- or `Result`-shaped tagged union.
	option_ = 1, /// Two-variant union with unit `None` and `Value` variants.
	result_ = 2, /// Two-variant union with `Ok` and `Error` (`T` or `void`) variants.
}

/// Resolved wrapper kind and variant indices for an `Option`- or `Result`-shaped `enum union`.
package struct TryShape {
	TryWrapperKind kind = TryWrapperKind.invalid; /// Recognized wrapper kind.
	size_t okIdx = fp.pointer.notFound; /// Variant index of `Value` or `Ok`.
	size_t failIdx = fp.pointer.notFound; /// Variant index of `None` or `Error`.
}

/// Classifies `typeId` as `Option`-shaped, `Result`-shaped, or `TryWrapperKind.invalid`.
package TryShape classifyTryWrapper(ref const creek.types.TypeTable types, creek.types.TypeId typeId) {
	if (typeId == creek.types.invalidType) return TryShape.init;
	const info = &creek.types.typeOf(types, typeId);
	if (info.kind != creek.types.TypeKind.record || !info.isTaggedUnion || fp.dynarray.size(info.variants) != 2)
		return TryShape.init;
	immutable noneIdx = creek.types.findTaggedVariant(types, typeId, "None");
	immutable someIdx = creek.types.findTaggedVariant(types, typeId, "Value");
	if (noneIdx != fp.pointer.notFound && someIdx != fp.pointer.notFound && !info.variants[noneIdx].hasPayload)
		return TryShape(TryWrapperKind.option_, someIdx, noneIdx);
	immutable okIdx = creek.types.findTaggedVariant(types, typeId, "Ok");
	immutable errIdx = creek.types.findTaggedVariant(types, typeId, "Error");
	if (okIdx != fp.pointer.notFound && errIdx != fp.pointer.notFound
		&& (info.variants[errIdx].hasPayload || info.variants[errIdx].isVoidPayload))
		return TryShape(TryWrapperKind.result_, okIdx, errIdx);
	return TryShape.init;
}

/// Projects an addressable lvalue handle to variant `variantIdx`'s payload field inside `unionSlot`, preserving `unionSlot.isConst`.
package creek.emit_state.EmittedValue projectTaggedPayloadLvalue(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue unionSlot, size_t variantIdx) @trusted {
	immutable unionType = unionSlot.typeId;
	const variant = &creek.types.typeOf(*state.types, unionType).variants[variantIdx];
	if (variant.isVoidPayload || !variant.hasPayload)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	immutable payType = variant.payloadType;
	immutable payUnionType = creek.types.typeOf(*state.types, unionType).payloadUnionType;
	const payFieldName = fp.string.slice(variant.payloadFieldName);
	immutable payFieldIdx = creek.types.findField(*state.types, payUnionType, payFieldName);
	if (payFieldIdx == fp.pointer.notFound) return creek.emit_state.EmittedValue.init;
	immutable payUnionPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, payUnionType));
	immutable payUnionAddr = creek.emit_state.emitBinaryCall(state, payUnionPtrDoir, "std.types.field_pointer", unionSlot.doirName, creek.emit_state.ensureFieldEntity(state, unionType, 1));
	immutable payAddr = emitFieldPtrHandlingErased(state, payUnionAddr, payUnionType, payFieldIdx);
	auto projected = creek.emit_state.EmittedValue(payAddr, payType, true, false, payAddr != doir.core.strings.refused);
	projected.isConst = unionSlot.isConst;
	return projected;
}

/// Loads the payload value of variant `variantIdx` from `unionSlot` (returning `void` for unit/`void` variants).
package creek.emit_state.EmittedValue loadTaggedPayloadField(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue unionSlot, size_t variantIdx) @trusted {
	immutable projected = projectTaggedPayloadLvalue(state, unionSlot, variantIdx);
	if (!projected.valid || projected.isVoid) return projected;
	immutable payDoir = creek.emit_state.emitTypeName(state, projected.typeId);
	immutable loaded = creek.emit_state.emitUnaryCall(state, payDoir, "std.pointers.load", projected.doirName);
	return creek.emit_state.EmittedValue(loaded, projected.typeId, false, false, loaded != doir.core.strings.refused);
}
