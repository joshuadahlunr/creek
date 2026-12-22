/// Creek `comptime` lowering, `comptime if`/`for`/`while` splicing (`CK-Splice`), first-class `type` expressions, `comptime type` constructors (`TF-Local`), and DOIR-specialized parameterized functions (`C-Specialize`, `D-Deduce`).
module creek.emit_comptime;

static import creek.comptime_eval;
static import creek.driver;
static import creek.emit_attr;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_lambda;
static import creek.emit_ns;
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
static import fp.string.numbers;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public types & entry points ---------------------------------------------

/// Declaration scope for `emitComptimeDecl`.
enum ComptimeDeclScope : ubyte {
	file_, /// Top-level translation-unit scope.
	local_, /// Function-body or block scope.
}

/// Pre-binds any `comptime type T` or `auto type T` parameter names of function declarator `declNode` into the active scope so the return type and subsequent parameter types can reference `T`.
///
/// Params:
///   state = Emitter state (caller must have pushed a temporary scope frame).
///   declNode = Function `declarator` CST entity.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(prebindFunctionTypeParams(state, ecrs.registry.invalidEntity));
/// ---
bool prebindFunctionTypeParams(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode) @trusted {
	if (declNode == ecrs.registry.invalidEntity) return true;
	immutable paramList = findParamListInDeclarator(state, declNode, 0);
	if (paramList == ecrs.registry.invalidEntity) return true;
	return scanPrebindParams(state, paramList, 0);
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving Creek `type(...)`, anonymous records/enums, `Vec(int)`, or `type` aliases
/// Resolves a Creek type-valued CST node (`type_expression`, `type_argument`, `typedef_or_type_call`, `typeConstructor` call, or type identifier) into its canonical `TypeId`.
///
/// Params:
///   state = Emitter state.
///   node = Type-valued CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Canonical `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(resolveTypeExpression(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId resolveTypeExpression(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;

	if (rule == rules.autoTypePlaceholder) return creek.emit_types.resolveAutoPlaceholderNode(state, node, depth + 1);
	if (rule == rules.typeName) return creek.emit_types.resolveTypeName(state, node, depth + 1);
	if (rule == rules.concreteTypeName) return resolveConcreteTypeNameNode(state, node, depth + 1);
	if (rule == rules.derivedTypedefTypeName || rule == rules.derivedTypedefArrayTypeName)
		return resolveDerivedTypedefTypeNameNode(state, node, depth + 1);
	if (rule == rules.typedefOrTypeCall) return resolveTypeCallNode(state, node, depth + 1);
	if (rule == rules.structOrUnionSpecifier)
		return creek.emit_types.resolveRecordSpecifier(state, node, depth + 1);
	if (rule == rules.enumUnionSpecifier)
		return creek.emit_slice.resolveEnumUnionSpecifier(state, node, depth + 1);
	if (rule == rules.enumStructSpecifier)
		return creek.emit_types.resolveEnumSpecifier(state, node, depth + 1, creek.emit_types.EnumAttrHint.plain, creek.types.EnumScopeKind.scoped);
	if (rule == rules.enumSpecifier)
		return creek.emit_types.resolveEnumSpecifier(state, node, depth + 1);
	if (isWrapperTypeRule(*rules, rule))
		return resolveWrapperTypeChildren(state, node, depth + 1);
	return resolveSecondaryTypeExpr(state, node, rule, depth);
}

private bool isWrapperTypeRule(ref const creek.syntax.grammar.RuleIds rules, parse.grammar.RuleId rule) @safe {
	return rule == rules.typeExpression || rule == rules.typeArgument || rule == rules.typeCallArgument
		|| rule == rules.argumentExpression || rule == rules.expressionStatement
		|| rule == rules.unlabeledStatement || rule == rules.blockItem;
}

// bounded: `creek.emit_state.maxEmitDepth`, iterating wrapper CST node children for `resolveTypeExpression`
private creek.types.TypeId resolveWrapperTypeChildren(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable resolved = resolveTypeExpression(state, child, depth);
		if (resolved != creek.types.invalidType) return resolved;
	}
	return creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving control, block, postfix, and identifier type expressions
private creek.types.TypeId resolveSecondaryTypeExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, parse.grammar.RuleId rule, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (rule == rules.switchExpression) return creek.emit_switch.evalTypeSwitchExpr(state, node, depth + 1);
	if (rule == rules.jumpStatement && fp.string.startsWith(creek.emit_types.cstTrimmedText(state, node), "return")) {
		immutable typeArgNode = creek.emit_types.findDirectChild(state, node, rules.typeArgument);
		if (typeArgNode != ecrs.registry.invalidEntity)
			return resolveTypeExpression(state, typeArgNode, depth + 1);
		immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
		return resolveTypeExpression(state, exprNode, depth + 1);
	}
	if (rule == rules.comptimeStatement) {
		immutable swChild = creek.emit_types.findDirectChild(state, node, rules.switchExpression);
		if (swChild != ecrs.registry.invalidEntity)
			return creek.emit_switch.evalTypeSwitchExpr(state, swChild, depth + 1);
	}
	if (rule == rules.blockExpression) return evalTypeBlock(state, node, depth + 1);
	if (rule == rules.postfixExpression) {
		immutable reflT = creek.emit_reflect.tryResolveReflectionTypeExpr(state, node);
		if (reflT != creek.types.invalidType) return reflT;
		return resolvePostfixTypeExpr(state, node, depth + 1);
	}
	if (rule == rules.qualifiedIdentifier) return lookupTypeByName(state, creek.emit_types.extractIdentifierText(state, node));
	const kids = parse.cst.childrenOf(*state.store, node);
	return kids.length == 1 ? resolveTypeExpression(state, kids[0], depth + 1) : creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving `Vec(int)` or `Pair(int, double)` in type position
/// Resolves a `typedef_or_type_call` CST node (either a plain typedef name or a `comptime type` constructor call like `Vec(int)`).
///
/// Params:
///   state = Emitter state.
///   node = `typedef_or_type_call` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Canonical `TypeId`, or `creek.types.invalidType` if unresolved.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(resolveTypeCallNode(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId resolveTypeCallNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	const rules = &state.grammar.rules;
	const(char)[] ctorName;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);

	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.qualifiedIdentifier && ctorName.length == 0)
			ctorName = creek.emit_types.extractIdentifierText(state, child);
		else
			collectTypeCallArgs(state, child, argNodes, depth + 1);
	}
	const rawText = creek.emit_types.cstTrimmedText(state, node);
	if (fp.dynarray.size(argNodes) == 0 && (rawText.length == 0 || rawText[$ - 1] != ')'))
		return lookupTypeByName(state, ctorName);
	immutable builtinTypeId = tryResolveBuiltinTypeConstructor(state, ctorName, fp.dynarray.slice(argNodes), depth + 1);
	if (builtinTypeId != creek.types.invalidType || state.failed) return builtinTypeId;
	return instantiateTypeConstructor(state, ctorName, fp.dynarray.slice(argNodes), depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving the leading type of a Creek `Type{ ... }` compound literal
/// Resolves the target `TypeId` of a `type_braced_literal` CST node (`Point{ ... }`, `Vec(int){ ... }`, `int{ 1 }`).
package creek.types.TypeId resolveTypeBracedTarget(ref creek.emit_state.EmitState state, ecrs.registry.EntityId tbrNode, size_t depth = 0) @trusted {
	if (tbrNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	const rules = &state.grammar.rules;
	immutable bracedNode = creek.emit_types.findDirectChild(state, tbrNode, rules.bracedInitializer);
	if (bracedNode == ecrs.registry.invalidEntity) return creek.types.invalidType;

	const(char)[] ctorName;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	foreach (child; parse.cst.childrenOf(*state.store, tbrNode)) {
		if (child == bracedNode) continue;
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.qualifiedIdentifier && ctorName.length == 0)
			ctorName = creek.emit_types.extractIdentifierText(state, child);
		else
			collectTypeCallArgs(state, child, argNodes, depth + 1);
	}
	immutable tbrSpan = parse.cst.spanOf(*state.store, tbrNode);
	immutable bracedSpan = parse.cst.spanOf(*state.store, bracedNode);
	const fullText = parse.cst.textOf(*state.store, state.cstRoot, tbrNode);
	immutable headLen = bracedSpan.startByte > tbrSpan.startByte ? bracedSpan.startByte - tbrSpan.startByte : 0;
	const rawHead = headLen <= fullText.length ? trimSpaceSlice(fullText[0 .. headLen]) : "";
	if (ctorName.length > 0) {
		if (fp.dynarray.size(argNodes) == 0 && (rawHead.length == 0 || rawHead[$ - 1] != ')'))
			return lookupTypeByName(state, ctorName);
		immutable builtinTypeId = tryResolveBuiltinTypeConstructor(state, ctorName, fp.dynarray.slice(argNodes), depth + 1);
		if (builtinTypeId != creek.types.invalidType || state.failed) return builtinTypeId;
		return instantiateTypeConstructor(state, ctorName, fp.dynarray.slice(argNodes), depth + 1);
	}
	if (rawHead.length == 0) return creek.types.invalidType;
	auto parsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, rawHead, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
	if (!parsed.ok) return creek.types.invalidType;
	immutable savedCst = state.cstRoot;
	state.cstRoot = parsed.root;
	scope(exit) state.cstRoot = savedCst;
	immutable tnNode = creek.emit_types.findDirectChild(state, parsed.root, rules.typeName);
	return creek.emit_types.resolveTypeName(state, tnNode != ecrs.registry.invalidEntity ? tnNode : parsed.root, depth + 1);
}

private const(char)[] trimSpaceSlice(const(char)[] text) @safe {
	size_t start = 0;
	while (start < text.length && (text[start] == ' ' || text[start] == '\t' || text[start] == '\n' || text[start] == '\r'))
		++start;
	size_t stop = text.length;
	while (stop > start && (text[stop - 1] == ' ' || text[stop - 1] == '\t' || text[stop - 1] == '\n' || text[stop - 1] == '\r'))
		--stop;
	return text[start .. stop];
}

// bounded: `creek.emit_state.maxEmitDepth`, built-in `creek::` type constructors (`FunctionReference`, `Vector`, `Distinct`)
private creek.types.TypeId tryResolveBuiltinTypeConstructor(ref creek.emit_state.EmitState state, const(char)[] ctorName, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	const leaf = creek.emit_ns.matchCreekBuiltinLeaf(state, ctorName);
	if (leaf == "FunctionReference")
		return creek.emit_lambda.resolveFunctionRefType(state, argNodes, depth);
	if (leaf == "Vector")
		return resolveVectorTypeConstructor(state, argNodes, depth);
	if (leaf == "Distinct")
		return resolveDistinctTypeConstructor(state, argNodes, depth);
	return creek.types.invalidType;
}

private creek.types.TypeId resolveVectorTypeConstructor(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	if (argNodes.length != 2) {
		cast(void) creek.emit_state.failEmit(state, "`creek::Vector(T, N)` requires two arguments: element type and positive lane count");
		return creek.types.invalidType;
	}
	immutable elemType = resolveTypeExpression(state, argNodes[0], depth + 1);
	if (elemType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "`creek::Vector(T, N)` first argument must be a scalar numeric type");
		return creek.types.invalidType;
	}
	immutable elemKind = creek.types.typeOf(*state.types, elemType).kind;
	if (!creek.types.isIntegerKind(elemKind) && !creek.types.isFloatKind(elemKind)) {
		cast(void) creek.emit_state.failEmit(state, "`creek::Vector(T, N)` element type must be an integer or floating-point scalar");
		return creek.types.invalidType;
	}
	auto laneVal = creek.emit_types.evaluateConstantExpr(state, argNodes[1], depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(laneVal);
	if (laneVal.kind != creek.emit_types.ConstantKind.integer || laneVal.signedValue < 1 || laneVal.signedValue > 64) {
		cast(void) creek.emit_state.failEmit(state, "`creek::Vector(T, N)` lane count `N` must be a compile-time integer in `1..64`");
		return creek.types.invalidType;
	}
	return creek.types.makeVector(*state.types, elemType, cast(size_t) laneVal.signedValue);
}

private creek.types.TypeId resolveDistinctTypeConstructor(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	if (argNodes.length != 1) {
		cast(void) creek.emit_state.failEmit(state, "`creek::Distinct(T)` requires exactly one type argument");
		return creek.types.invalidType;
	}
	immutable baseType = resolveTypeExpression(state, argNodes[0], depth + 1);
	if (baseType == creek.types.invalidType || creek.types.typeOf(*state.types, baseType).kind == creek.types.TypeKind.void_) {
		cast(void) creek.emit_state.failEmit(state, "`creek::Distinct(T)` requires a valid non-`void` type");
		return creek.types.invalidType;
	}
	immutable distinctId = creek.types.makeDistinctCopy(*state.types, baseType);
	if (distinctId == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating `creek::Distinct` type");
		return creek.types.invalidType;
	}
	creek.types.markNominalDistinct(*state.types, distinctId);
	return distinctId;
}

// bounded: `creek.emit_state.maxEmitDepth`, memoized instantiation of `comptime type` functions (`TF-Local`)
/// Instantiates `comptime type` constructor `ctorName` with `argNodes`, memoizing the result in `state.typeCtorInstances`.
///
/// Params:
///   state = Emitter state.
///   ctorName = Name of the `comptime type` constructor function.
///   argNodes = Argument CST nodes passed at the call site.
///   depth = Recursion depth counter.
///
/// Returns: Memoized canonical `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(instantiateTypeConstructor(state, "Missing", null) == creek.types.invalidType);
/// ---
creek.types.TypeId instantiateTypeConstructor(ref creek.emit_state.EmitState state, const(char)[] ctorName, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || ctorName.length == 0)
		return creek.types.invalidType;
	if (creek.emit_ns.resolvesIntoCreekNamespace(state, ctorName)) {
		if (!creek.emit_slice.ensureCreekStdlibLoaded(state)) return creek.types.invalidType;
	}
	const sym = creek.emit_state.lookupSymbol(state, ctorName);
	if (sym is null || sym.kind != creek.emit_state.SymbolKind.typeConstructor || sym.templateNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "unknown `constexpr type` constructor");
		return creek.types.invalidType;
	}
	immutable fnDefNode = sym.templateNode;
	immutable tmplCstRoot = sym.templateCstRoot != ecrs.registry.invalidEntity ? sym.templateCstRoot : state.cstRoot;
	immutable callerCstRoot = state.cstRoot;
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarator);
	immutable bodyNode = creek.emit_types.findDirectChild(state, fnDefNode, state.grammar.rules.blockExpression);
	if (declNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	fp.dynarray.DynamicArray!TypeCtorParam ctorParams;
	scope(exit) fp.dynarray.free(ctorParams);
	immutable paramList = findParamListInDeclarator(state, declNode, 0);
	if (paramList != ecrs.registry.invalidEntity) {
		state.cstRoot = tmplCstRoot;
		collectTypeCtorParams(state, paramList, ctorParams, depth + 1);
		state.cstRoot = callerCstRoot;
	}
	immutable paramCount = fp.dynarray.size(ctorParams);
	size_t minArgs = 0;
	foreach (ref ctorParam; fp.dynarray.slice(ctorParams)) {
		if (ctorParam.hasDefault) break;
		++minArgs;
	}
	if (argNodes.length < minArgs || argNodes.length > paramCount) {
		cast(void) creek.emit_state.failEmit(state, "argument count mismatch calling `constexpr type` constructor");
		return creek.types.invalidType;
	}

	fp.dynarray.DynamicArray!(creek.types.TypeId) evalTypes;
	scope(exit) fp.dynarray.free(evalTypes);
	fp.dynarray.DynamicArray!long evalVals;
	scope(exit) fp.dynarray.free(evalVals);
	fp.dynarray.DynamicArray!bool evalIsType;
	scope(exit) fp.dynarray.free(evalIsType);
	immutable evalOut = evalTypeCtorArgs(state, fp.dynarray.slice(ctorParams), argNodes, tmplCstRoot, callerCstRoot, evalTypes, evalVals, evalIsType, depth + 1);
	if (!evalOut.ok) return creek.types.invalidType;
	if (evalOut.hasPatternArg)
		return creek.types.makeTypeCtorPattern(*state.types, fnDefNode, ctorName, fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals), fp.dynarray.slice(evalIsType));

	immutable cached = findCachedTypeCtor(state, fnDefNode, fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals));
	if (cached != creek.types.invalidType) {
		creek.types.setTypeCtorOrigin(*state.types, cached, fnDefNode, fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals), fp.dynarray.slice(evalIsType));
		return cached;
	}

	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	immutable savedInTypeForBind = state.inTypeBody;
	state.inTypeBody = false;
	scope(exit) state.inTypeBody = savedInTypeForBind;
	if (!bindTypeCtorScope(state, fp.dynarray.slice(ctorParams), fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals)))
		return creek.types.invalidType;

	immutable produced = evalTypeCtorBodyWithProvenance(state, *sym, bodyNode, tmplCstRoot, callerCstRoot, fp.dynarray.slice(ctorParams), fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals), depth);
	if (produced == creek.types.invalidType) return creek.types.invalidType;
	creek.types.setTypeCtorOrigin(*state.types, produced, fnDefNode, fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals), fp.dynarray.slice(evalIsType));
	cast(void) cacheTypeCtorInstance(state, fnDefNode, ctorName, fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals), produced);
	return produced;
}

/// Instantiates a single-type-parameter `constexpr type` constructor (such as `creek::Option`) directly from an already-resolved `TypeId`.
///
/// Params:
///   state = Emitter state.
///   ctorName = Qualified constructor name (e.g. `"creek::Option"`).
///   argType = Concrete element `TypeId`.
///   depth = Recursion depth counter.
///
/// Returns: Memoized canonical `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(instantiateUnaryTypeConstructor(state, "Missing", creek.types.invalidType) == creek.types.invalidType);
/// ---
creek.types.TypeId instantiateUnaryTypeConstructor(ref creek.emit_state.EmitState state, const(char)[] ctorName, creek.types.TypeId argType, size_t depth = 0) @trusted {
	if (argType == creek.types.invalidType) return creek.types.invalidType;
	immutable creek.types.TypeId[1] argTypes = [argType];
	return instantiateTypeConstructorWithTypes(state, ctorName, argTypes[], depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, programmatic instantiation of an N-arg `constexpr type` constructor
/// Instantiates a `constexpr type` constructor taking `argTypes.length` `constexpr type` parameters (`creek::Option`, `creek::Result`, etc.).
package creek.types.TypeId instantiateTypeConstructorWithTypes(ref creek.emit_state.EmitState state, const(char)[] ctorName, const(creek.types.TypeId)[] argTypes, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || ctorName.length == 0 || argTypes.length == 0)
		return creek.types.invalidType;
	foreach (argType; argTypes) {
		if (argType == creek.types.invalidType) return creek.types.invalidType;
	}
	const sym = creek.emit_state.lookupSymbol(state, ctorName);
	if (sym is null || sym.kind != creek.emit_state.SymbolKind.typeConstructor || sym.templateNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	immutable fnDefNode = sym.templateNode;
	immutable tmplCstRoot = sym.templateCstRoot != ecrs.registry.invalidEntity ? sym.templateCstRoot : state.cstRoot;
	immutable callerCstRoot = state.cstRoot;
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarator);
	immutable bodyNode = creek.emit_types.findDirectChild(state, fnDefNode, state.grammar.rules.blockExpression);
	if (declNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	fp.dynarray.DynamicArray!TypeCtorParam ctorParams;
	scope(exit) fp.dynarray.free(ctorParams);
	immutable paramList = findParamListInDeclarator(state, declNode, 0);
	if (paramList != ecrs.registry.invalidEntity) {
		state.cstRoot = tmplCstRoot;
		collectTypeCtorParams(state, paramList, ctorParams, depth + 1);
		state.cstRoot = callerCstRoot;
	}
	if (fp.dynarray.size(ctorParams) != argTypes.length)
		return creek.types.invalidType;
	foreach (ref ctorParam; fp.dynarray.slice(ctorParams)) {
		if (!ctorParam.isTypeParam) return creek.types.invalidType;
	}

	fp.dynarray.DynamicArray!long zeroVals;
	scope(exit) fp.dynarray.free(zeroVals);
	fp.dynarray.DynamicArray!bool allTypes;
	scope(exit) fp.dynarray.free(allTypes);
	foreach (_; 0 .. argTypes.length) {
		if (!fp.dynarray.pushBack(zeroVals, 0L) || !fp.dynarray.pushBack(allTypes, true))
			return creek.types.invalidType;
	}
	immutable cached = findCachedTypeCtor(state, fnDefNode, argTypes, fp.dynarray.slice(zeroVals));
	if (cached != creek.types.invalidType) {
		creek.types.setTypeCtorOrigin(*state.types, cached, fnDefNode, argTypes, fp.dynarray.slice(zeroVals), fp.dynarray.slice(allTypes));
		return cached;
	}

	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	immutable savedInTypeForCtor = state.inTypeBody;
	state.inTypeBody = false;
	scope(exit) state.inTypeBody = savedInTypeForCtor;
	if (!bindTypeCtorScope(state, fp.dynarray.slice(ctorParams), argTypes, fp.dynarray.slice(zeroVals)))
		return creek.types.invalidType;

	immutable produced = evalTypeCtorBodyWithProvenance(state, *sym, bodyNode, tmplCstRoot, callerCstRoot, fp.dynarray.slice(ctorParams), argTypes, fp.dynarray.slice(zeroVals), depth);
	if (produced == creek.types.invalidType) return creek.types.invalidType;
	creek.types.setTypeCtorOrigin(*state.types, produced, fnDefNode, argTypes, fp.dynarray.slice(zeroVals), fp.dynarray.slice(allTypes));
	cast(void) cacheTypeCtorInstance(state, fnDefNode, ctorName, argTypes, fp.dynarray.slice(zeroVals), produced);
	return produced;
}

private struct SavedPendingCxxTemplate {
	bool hasPending = false;
	bool isExplicit = false;
	size_t ownerNs = 0;
	fp.string.String stemName;
	fp.dynarray.DynamicArray!(creek.types.CxxTemplateArg) templateArgs;
}

private void swapPendingCxxTemplate(ref creek.emit_state.EmitState state, ref SavedPendingCxxTemplate saved) {
	SavedPendingCxxTemplate previous;
	previous.hasPending = state.hasPendingCxxTemplate;
	previous.isExplicit = state.pendingCxxTemplateExplicit;
	previous.ownerNs = state.pendingCxxTemplateNs;
	previous.stemName = state.pendingCxxTemplateName;
	previous.templateArgs = state.pendingCxxTemplateArgs;
	state.hasPendingCxxTemplate = saved.hasPending;
	state.pendingCxxTemplateExplicit = saved.isExplicit;
	state.pendingCxxTemplateNs = saved.ownerNs;
	state.pendingCxxTemplateName = saved.stemName;
	state.pendingCxxTemplateArgs = saved.templateArgs;
	saved = previous;
}

private creek.types.TypeId evalTypeCtorBodyWithProvenance(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym, ecrs.registry.EntityId bodyNode, ecrs.registry.EntityId tmplCstRoot, ecrs.registry.EntityId callerCstRoot, const(TypeCtorParam)[] ctorParams, const(creek.types.TypeId)[] evalTypes, const(long)[] evalVals, size_t depth) @trusted {
	immutable savedNs = state.currentNamespace;
	immutable savedInType = state.inTypeBody;
	SavedPendingCxxTemplate savedPending;
	swapPendingCxxTemplate(state, savedPending);

	fp.dynarray.DynamicArray!(creek.types.CxxTemplateArg) builtTmplArgs;
	scope(exit) fp.dynarray.free(builtTmplArgs);
	const tmplStem = fp.string.size(sym.cxxTemplateAlias) > 0
		? fp.string.slice(sym.cxxTemplateAlias)
		: fp.string.slice(sym.name);
	if (sym.isCxxTemplateFn || ctorParams.length > 0) {
		immutable builtOk = buildCxxTemplateArgs(state, ctorParams, evalTypes, evalVals, builtTmplArgs, sym.isCxxTemplateFn);
		if (!builtOk) {
			if (sym.isCxxTemplateFn) {
				swapPendingCxxTemplate(state, savedPending);
				return creek.types.invalidType;
			}
		} else {
			const stemCopy = fp.string.clone(tmplStem);
			if (!stemCopy.isNull) {
				state.hasPendingCxxTemplate = true;
				state.pendingCxxTemplateExplicit = sym.isCxxTemplateFn;
				state.pendingCxxTemplateNs = sym.ownerNamespace;
				state.pendingCxxTemplateName = cast(fp.string.String) stemCopy.get;
				foreach (item; fp.dynarray.slice(builtTmplArgs))
					cast(void) fp.dynarray.pushBack(state.pendingCxxTemplateArgs, item);
			}
		}
	}

	state.currentNamespace = sym.ownerNamespace;
	state.inTypeBody = false;
	state.cstRoot = tmplCstRoot;
	scope(exit) {
		fp.string.free(state.pendingCxxTemplateName);
		fp.dynarray.free(state.pendingCxxTemplateArgs);
		state.pendingCxxTemplateName = fp.string.String.init;
		state.pendingCxxTemplateArgs = fp.dynarray.DynamicArray!(creek.types.CxxTemplateArg).init;
		swapPendingCxxTemplate(state, savedPending);
		state.currentNamespace = savedNs;
		state.inTypeBody = savedInType;
		state.cstRoot = callerCstRoot;
	}
	immutable produced = evalTypeBlock(state, bodyNode, depth + 1);
	if (produced == creek.types.invalidType) return creek.types.invalidType;
	if (!bindTypeCtorIntoTypeNamespace(state, produced, ctorParams, evalTypes, evalVals))
		return creek.types.invalidType;
	if (sym.isCxxTemplateFn && state.hasPendingCxxTemplate && creek.types.typeOf(*state.types, produced).kind == creek.types.TypeKind.record)
		cast(void) creek.types.setRecordCxxTemplate(*state.types, produced, tmplStem, sym.ownerNamespace, fp.dynarray.slice(builtTmplArgs));
	return produced;
}

private bool bindTypeCtorIntoTypeNamespace(ref creek.emit_state.EmitState state, creek.types.TypeId produced, const(TypeCtorParam)[] ctorParams, const(creek.types.TypeId)[] evalTypes, const(long)[] evalVals) {
	if (produced == creek.types.invalidType || ctorParams.length == 0) return true;
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, produced);
	if (typeNs == 0 || typeNs >= fp.dynarray.size(state.namespaces)) return true;
	immutable savedNs = state.currentNamespace;
	immutable savedInType = state.inTypeBody;
	immutable savedInFn = state.inFunction;
	state.currentNamespace = typeNs;
	state.inTypeBody = true;
	state.inFunction = false;
	scope(exit) {
		state.currentNamespace = savedNs;
		state.inTypeBody = savedInType;
		state.inFunction = savedInFn;
	}
	return bindTypeCtorScope(state, ctorParams, evalTypes, evalVals);
}

private bool buildCxxTemplateArgs(ref creek.emit_state.EmitState state, const(TypeCtorParam)[] ctorParams, const(creek.types.TypeId)[] evalTypes, const(long)[] evalVals, ref fp.dynarray.DynamicArray!(creek.types.CxxTemplateArg) argsOut, bool reportErrors) {
	foreach (index, ref ctorParam; ctorParams) {
		creek.types.CxxTemplateArg templateArg;
		if (ctorParam.isTypeParam) {
			if (evalTypes[index] == creek.types.invalidType) return false;
			templateArg.kind = creek.types.CxxTemplateArgKind.type_;
			templateArg.typeId = evalTypes[index];
		} else {
			immutable pType = ctorParam.typeId != creek.types.invalidType
				? ctorParam.typeId
				: creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
			if (!creek.types.isIntegerKind(creek.types.typeOf(*state.types, pType).kind))
				return false;
			templateArg.kind = creek.types.CxxTemplateArgKind.integer;
			templateArg.typeId = pType;
			templateArg.signedValue = evalVals[index];
			templateArg.isUnsigned = !creek.types.isSignedKind(creek.types.typeOf(*state.types, templateArg.typeId).kind);
		}
		if (!fp.dynarray.pushBack(argsOut, templateArg))
			return reportErrors ? creek.emit_state.failEmit(state, "out of memory collecting `[[creek::cxx::template]]` arguments") : false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, invoking a `[[creek::attribute(creek::target::type_use)]] comptime type` transformer (`CK-Attr`)
/// Invokes a `comptime type` transformer symbol `ctorSym` with target `baseType` as its first parameter and optional `extraArgNodes` (parsed under `argCstRoot`).
///
/// Params:
///   state = Emitter state.
///   ctorSym = `SymbolKind.typeConstructor` entry declared with `[[creek::attribute(creek::target::type_use)]]`.
///   baseType = Declarator type `T` being transformed.
///   extraArgNodes = Additional argument CST nodes after `T` (may be empty).
///   argCstRoot = CST root owning `extraArgNodes` (or `state.cstRoot` when empty).
///   depth = Recursion depth counter.
///
/// Returns: Transformed canonical `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry emptySym;
/// assert(invokeTypeTransformer(state, emptySym, creek.types.invalidType, null, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId invokeTypeTransformer(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry ctorSym, creek.types.TypeId baseType, const(ecrs.registry.EntityId)[] extraArgNodes, ecrs.registry.EntityId argCstRoot, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || baseType == creek.types.invalidType || ctorSym.templateNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, ctorSym.templateNode, rules.declarator);
	immutable bodyNode = creek.emit_types.findDirectChild(state, ctorSym.templateNode, state.grammar.rules.blockExpression);
	if (declNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	immutable tmplCstRoot = ctorSym.templateCstRoot != ecrs.registry.invalidEntity ? ctorSym.templateCstRoot : state.cstRoot;
	immutable callerCstRoot = state.cstRoot;
	fp.dynarray.DynamicArray!TypeCtorParam ctorParams;
	scope(exit) fp.dynarray.free(ctorParams);
	immutable paramList = findParamListInDeclarator(state, declNode, 0);
	if (paramList != ecrs.registry.invalidEntity) {
		state.cstRoot = tmplCstRoot;
		collectTypeCtorParams(state, paramList, ctorParams, depth + 1);
		state.cstRoot = callerCstRoot;
	}
	if (fp.dynarray.size(ctorParams) == 0 || !ctorParams[0].isTypeParam) {
		cast(void) creek.emit_state.failEmit(state, "type-use attribute transformer must take `constexpr type` as its first parameter");
		return creek.types.invalidType;
	}
	if (extraArgNodes.length + 1 != fp.dynarray.size(ctorParams)) {
		cast(void) creek.emit_state.failEmit(state, "argument count mismatch applying type-use attribute transformer");
		return creek.types.invalidType;
	}

	fp.dynarray.DynamicArray!(creek.types.TypeId) evalTypes;
	scope(exit) fp.dynarray.free(evalTypes);
	fp.dynarray.DynamicArray!long evalVals;
	scope(exit) fp.dynarray.free(evalVals);
	fp.dynarray.DynamicArray!bool evalIsType;
	scope(exit) fp.dynarray.free(evalIsType);
	if (!fp.dynarray.pushBack(evalTypes, baseType) || !fp.dynarray.pushBack(evalVals, 0L) || !fp.dynarray.pushBack(evalIsType, true))
		return creek.types.invalidType;
	if (extraArgNodes.length > 0) {
		immutable savedRoot = state.cstRoot;
		immutable callerRoot = argCstRoot != ecrs.registry.invalidEntity ? argCstRoot : savedRoot;
		if (argCstRoot != ecrs.registry.invalidEntity) state.cstRoot = argCstRoot;
		immutable argsOut = evalTypeCtorArgs(state, fp.dynarray.slice(ctorParams)[1 .. $], extraArgNodes, tmplCstRoot, callerRoot, evalTypes, evalVals, evalIsType, depth + 1);
		state.cstRoot = savedRoot;
		if (!argsOut.ok) return creek.types.invalidType;
	}

	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	immutable savedInTypeForBind = state.inTypeBody;
	state.inTypeBody = false;
	scope(exit) state.inTypeBody = savedInTypeForBind;
	if (!bindTypeCtorScope(state, fp.dynarray.slice(ctorParams), fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals)))
		return creek.types.invalidType;

	immutable savedNs = state.currentNamespace;
	immutable savedInType = state.inTypeBody;
	state.currentNamespace = ctorSym.ownerNamespace;
	state.inTypeBody = false;
	state.cstRoot = tmplCstRoot;
	scope(exit) {
		state.currentNamespace = savedNs;
		state.inTypeBody = savedInType;
		state.cstRoot = callerCstRoot;
	}
	return evalTypeBlock(state, bodyNode, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, `comptime if` inside a `struct`/`union` body (`CK-Splice`)
/// Evaluates a `comptime_member_item` (`comptime if (cond) { members... } else ...`) and populates only the taken branch into `recordId`.
///
/// Params:
///   state = Emitter state.
///   recordId = Target record `TypeId`.
///   recordKind = `RecordKind.struct_` or `RecordKind.union_`.
///   node = `comptime_member_item` CST entity.
///   packState = Active bitfield packing cursor.
///   depth = Recursion depth counter.
///   deferredMembers = Optional Phase-2 member queue for Creek `struct`/`union` type-namespaces.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.emit_types;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_types.BitfieldPackState pack;
/// assert(emitComptimeMemberItem(state, creek.types.invalidType, creek.types.RecordKind.struct_, ecrs.registry.invalidEntity, pack));
/// ---
bool emitComptimeMemberItem(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId node, ref creek.emit_types.BitfieldPackState packState, size_t depth = 0, fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember)* deferredMembers = null) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	immutable nodeRule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (nodeRule == rules.comptimeMemberIf || nodeRule == rules.comptimeMemberIfTail)
		return emitComptimeMemberIf(state, recordId, recordKind, node, packState, depth + 1, deferredMembers);
	if (nodeRule == rules.comptimeMemberSwitch)
		return emitComptimeMemberSwitch(state, recordId, recordKind, node, packState, depth + 1, deferredMembers);
	if (nodeRule == rules.comptimeMemberLoop)
		return emitComptimeMemberLoop(state, recordId, recordKind, node, packState, depth + 1, deferredMembers);
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.comptimeMemberIf || childRule == rules.comptimeMemberIfTail)
			return emitComptimeMemberIf(state, recordId, recordKind, child, packState, depth + 1, deferredMembers);
		if (childRule == rules.comptimeMemberSwitch)
			return emitComptimeMemberSwitch(state, recordId, recordKind, child, packState, depth + 1, deferredMembers);
		if (childRule == rules.comptimeMemberLoop)
			return emitComptimeMemberLoop(state, recordId, recordKind, child, packState, depth + 1, deferredMembers);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `constexpr if` inside struct/union/enum union bodies
private bool emitComptimeMemberIf(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId node, ref creek.emit_types.BitfieldPackState packState, size_t depth, fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember)* deferredMembers) @trusted {
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.comptimeMemberIf) {
		immutable tailNode = creek.emit_types.findDirectChild(state, node, rules.comptimeMemberIfTail);
		if (tailNode != ecrs.registry.invalidEntity)
			return emitComptimeMemberIf(state, recordId, recordKind, tailNode, packState, depth + 1, deferredMembers);
	}
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenBranch = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseBranch = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.comptimeMemberBlock || rule == rules.memberDeclaration || rule == rules.comptimeMemberIfTail || rule == rules.comptimeMemberItem) {
			if (thenBranch == ecrs.registry.invalidEntity) thenBranch = child;
			else elseBranch = child;
		}
	}
	auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(condVal);
	if (condVal.kind != creek.emit_types.ConstantKind.integer)
		return creek.emit_state.failEmit(state, "`constexpr if` condition in struct/union must be a compile-time constant");

	immutable chosen = condVal.signedValue != 0 ? thenBranch : elseBranch;
	if (chosen == ecrs.registry.invalidEntity) return true;
	immutable chosenRule = parse.cst.syntaxNodeOf(*state.store, chosen).ruleId;
	if (chosenRule == rules.comptimeMemberIfTail || chosenRule == rules.comptimeMemberItem)
		return emitComptimeMemberIf(state, recordId, recordKind, chosen, packState, depth + 1, deferredMembers);
	if (chosenRule == rules.memberDeclaration)
		return creek.emit_types.emitRecordMemberNode(state, recordId, recordKind, chosen, packState, depth + 1, deferredMembers);
	return emitComptimeMemberBlockChildren(state, recordId, recordKind, chosen, packState, depth + 1, deferredMembers);
}

private bool emitComptimeMemberSwitch(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId node, ref creek.emit_types.BitfieldPackState packState, size_t depth, fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember)* deferredMembers) @trusted {
	auto selected = ecrs.registry.invalidEntity;
	if (!creek.emit_switch.selectComptimeSpliceArm(state, node, state.grammar.rules.comptimeMemberSwitchArm, selected, depth + 1))
		return false;
	if (selected == ecrs.registry.invalidEntity) return true;
	if (parse.cst.syntaxNodeOf(*state.store, selected).ruleId == state.grammar.rules.memberDeclaration)
		return creek.emit_types.emitRecordMemberNode(state, recordId, recordKind, selected, packState, depth + 1, deferredMembers);
	return emitComptimeMemberBlockChildren(state, recordId, recordKind, selected, packState, depth + 1, deferredMembers);
}

private bool emitComptimeMemberLoop(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId node, ref creek.emit_types.BitfieldPackState packState, size_t depth, fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember)* deferredMembers) @trusted {
	immutable bodyBlock = creek.emit_types.findDirectChild(state, node, state.grammar.rules.comptimeMemberBlock);
	if (bodyBlock == ecrs.registry.invalidEntity) return true;
	return unrollComptimeMemberLoop(state, recordId, recordKind, node, bodyBlock, packState, depth + 1, deferredMembers);
}

private bool emitComptimeMemberBlockChildren(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId blockNode, ref creek.emit_types.BitfieldPackState packState, size_t depth, fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember)* deferredMembers) @trusted {
	const rules = &state.grammar.rules;
	foreach (member; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, member).ruleId == rules.memberDeclaration) {
			if (!creek.emit_types.emitRecordMemberNode(state, recordId, recordKind, member, packState, depth + 1, deferredMembers))
				return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, splicing `constexpr if`/`switch`/`for`/`while` items inside an `enum union` body
/// Lowers a `comptime_enum_union_item` (`constexpr if`, `constexpr switch`, or `constexpr for`/`while`) inside an `enum union` body (`CK-EnumUnion`, `CK-Splice`).
package bool emitComptimeEnumUnionItem(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId node, ref long nextTagValue, ref fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember) deferredMembers, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	immutable nodeRule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (nodeRule == rules.comptimeEnumUnionIf || nodeRule == rules.comptimeEnumUnionIfTail)
		return emitComptimeEnumUnionIf(state, recordId, node, nextTagValue, deferredMembers, depth + 1);
	if (nodeRule == rules.comptimeEnumUnionSwitch)
		return emitComptimeEnumUnionSwitch(state, recordId, node, nextTagValue, deferredMembers, depth + 1);
	if (nodeRule == rules.comptimeEnumUnionLoop)
		return emitComptimeEnumUnionLoop(state, recordId, node, nextTagValue, deferredMembers, depth + 1);
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.comptimeEnumUnionIf || childRule == rules.comptimeEnumUnionIfTail)
			return emitComptimeEnumUnionIf(state, recordId, child, nextTagValue, deferredMembers, depth + 1);
		if (childRule == rules.comptimeEnumUnionSwitch)
			return emitComptimeEnumUnionSwitch(state, recordId, child, nextTagValue, deferredMembers, depth + 1);
		if (childRule == rules.comptimeEnumUnionLoop)
			return emitComptimeEnumUnionLoop(state, recordId, child, nextTagValue, deferredMembers, depth + 1);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `constexpr if` inside `enum union` body
private bool emitComptimeEnumUnionIf(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId node, ref long nextTagValue, ref fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember) deferredMembers, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.comptimeEnumUnionIf) {
		immutable tailNode = creek.emit_types.findDirectChild(state, node, rules.comptimeEnumUnionIfTail);
		if (tailNode != ecrs.registry.invalidEntity)
			return emitComptimeEnumUnionIf(state, recordId, tailNode, nextTagValue, deferredMembers, depth + 1);
	}
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenBranch = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseBranch = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.comptimeEnumUnionBlock || rule == rules.enumUnionMember || rule == rules.comptimeEnumUnionIfTail || rule == rules.comptimeEnumUnionItem) {
			if (thenBranch == ecrs.registry.invalidEntity) thenBranch = child;
			else elseBranch = child;
		}
	}
	auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(condVal);
	if (condVal.kind != creek.emit_types.ConstantKind.integer)
		return creek.emit_state.failEmit(state, "`constexpr if` condition in `enum union` must be a compile-time constant");
	immutable chosen = condVal.signedValue != 0 ? thenBranch : elseBranch;
	if (chosen == ecrs.registry.invalidEntity) return true;
	immutable chosenRule = parse.cst.syntaxNodeOf(*state.store, chosen).ruleId;
	if (chosenRule == rules.comptimeEnumUnionIfTail || chosenRule == rules.comptimeEnumUnionItem)
		return emitComptimeEnumUnionIf(state, recordId, chosen, nextTagValue, deferredMembers, depth + 1);
	if (chosenRule == rules.enumUnionMember)
		return creek.emit_slice.collectOneEnumUnionMember(state, recordId, chosen, nextTagValue, deferredMembers, depth + 1);
	return emitComptimeEnumUnionBlockChildren(state, recordId, chosen, nextTagValue, deferredMembers, depth + 1);
}

private bool emitComptimeEnumUnionSwitch(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId node, ref long nextTagValue, ref fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember) deferredMembers, size_t depth) @trusted {
	auto selected = ecrs.registry.invalidEntity;
	if (!creek.emit_switch.selectComptimeSpliceArm(state, node, state.grammar.rules.comptimeEnumUnionSwitchArm, selected, depth + 1))
		return false;
	if (selected == ecrs.registry.invalidEntity) return true;
	if (parse.cst.syntaxNodeOf(*state.store, selected).ruleId == state.grammar.rules.enumUnionMember)
		return creek.emit_slice.collectOneEnumUnionMember(state, recordId, selected, nextTagValue, deferredMembers, depth + 1);
	return emitComptimeEnumUnionBlockChildren(state, recordId, selected, nextTagValue, deferredMembers, depth + 1);
}

private bool emitComptimeEnumUnionLoop(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId node, ref long nextTagValue, ref fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember) deferredMembers, size_t depth) @trusted {
	immutable bodyBlock = creek.emit_types.findDirectChild(state, node, state.grammar.rules.comptimeEnumUnionBlock);
	if (bodyBlock == ecrs.registry.invalidEntity) return true;
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	const rules = &state.grammar.rules;
	immutable forHeader = creek.emit_types.findDirectChild(state, node, rules.forHeader);
	if (forHeader != ecrs.registry.invalidEntity) {
		immutable rangeHeader = creek.emit_types.findDirectChild(state, forHeader, rules.forRangeHeader);
		if (rangeHeader != ecrs.registry.invalidEntity) {
			auto sink = creek.emit_reflect.MemberLoopSink(recordId, creek.types.RecordKind.struct_, null, &deferredMembers, &nextTagValue);
			return creek.emit_reflect.unrollComptimeMemberRangeFor(state, rangeHeader, bodyBlock, sink, depth + 1);
		}
	}
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId stepNode = ecrs.registry.invalidEntity;
	fp.string.String iterName;
	scope(exit) fp.string.free(iterName);
	creek.types.TypeId iterType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	long iterValue = 0;
	if (forHeader != ecrs.registry.invalidEntity) {
		if (!setupComptimeForHeader(state, forHeader, iterName, iterType, iterValue, condNode, stepNode, depth + 1))
			return false;
	} else {
		condNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	}
	enum size_t maxComptimeIterations = 4096;
	foreach (iteration; 0 .. maxComptimeIterations) {
		if (fp.string.size(iterName) > 0 && !updateComptimeIterBinding(state, fp.string.slice(iterName), iterType, iterValue))
			return false;
		if (condNode != ecrs.registry.invalidEntity) {
			auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(condVal);
			if (condVal.kind != creek.emit_types.ConstantKind.integer)
				return creek.emit_state.failEmit(state, "`constexpr` loop condition must evaluate at compile time");
			if (condVal.signedValue == 0) return true;
		}
		if (!emitComptimeEnumUnionBlockChildren(state, recordId, bodyBlock, nextTagValue, deferredMembers, depth + 1))
			return false;
		if (stepNode != ecrs.registry.invalidEntity && !applyComptimeLoopStep(state, stepNode, iterValue, depth + 1))
			return false;
	}
	return creek.emit_state.failEmit(state, "`constexpr` loop exceeded 4096 compile-time unroll limit");
}

private bool emitComptimeEnumUnionBlockChildren(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ecrs.registry.EntityId blockNode, ref long nextTagValue, ref fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember) deferredMembers, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (member; parse.cst.childrenOf(*state.store, blockNode)) {
		if (parse.cst.syntaxNodeOf(*state.store, member).ruleId == rules.enumUnionMember) {
			if (!creek.emit_slice.collectOneEnumUnionMember(state, recordId, member, nextTagValue, deferredMembers, depth + 1))
				return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering file-scope `comptime if`, `comptime for`/`while`, and `comptime { ... }` (`CK-Splice`)
/// Lowers a top-level `comptime_top_item` (`comptime if`, `comptime for`/`while`, or `comptime { ... }`).
///
/// Params:
///   state = Emitter state.
///   node = `comptime_top_item` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitComptimeTopItem(state, ecrs.registry.invalidEntity));
/// ---
bool emitComptimeTopItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.comptimeIfTop) return emitComptimeIfTop(state, child, depth + 1);
		if (rule == rules.comptimeSwitchTop) return emitComptimeSwitchTop(state, child, depth + 1);
		if (rule == rules.comptimeLoopTop) return emitComptimeLoopTop(state, child, depth + 1);
		if (rule == rules.blockExpression) return executeComptimeBlockItems(state, child, depth + 1);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering statement-position `comptime if`, `comptime for`/`while`, `comptime { ... }`
/// Lowers a `comptime_statement` inside a function body (`CK-Splice`, `CK-Comptime`).
///
/// Params:
///   state = Emitter state.
///   node = `comptime_statement` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitComptimeStatement(state, ecrs.registry.invalidEntity));
/// ---
bool emitComptimeStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	if (creek.emit_types.findDirectChild(state, node, rules.expression) != ecrs.registry.invalidEntity)
		return emitComptimeIfStmt(state, node, depth + 1);
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.switchExpression) return creek.emit_switch.emitSwitchExpr(state, child, creek.types.invalidType, creek.emit_switch.SwitchContext.statement, depth + 1, creek.emit_switch.SwitchStage.forcedComptime).valid;
		if (rule == rules.selectionStatement) return emitComptimeIfStmt(state, child, depth + 1);
		if (rule == rules.iterationStatement) return emitComptimeLoopStmt(state, child, depth + 1);
		if (rule == rules.blockExpression) return executeComptimeBlockItems(state, child, depth + 1);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `comptime { ... }`, `comptime expr`, or `comptime if` in expression position
/// Lowers a `comptime` unary expression (`comptime { ... }` / `comptime expr`) or `comptime if` expression into a runtime/comptime `EmittedValue`.
///
/// Params:
///   state = Emitter state.
///   node = Inner expression or `block_expression` CST entity.
///   expectedType = Optional destination type hint (`invalidType` if unconstrained).
///   depth = Recursion depth counter.
///
/// Returns: Resulting `EmittedValue` with `valid == true` on success.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitComptimeExprValue(state, ecrs.registry.invalidEntity, creek.types.invalidType).valid);
/// ---
creek.emit_state.EmittedValue emitComptimeExprValue(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.comptimeStatement) {
		if (creek.emit_types.findDirectChild(state, node, rules.expression) != ecrs.registry.invalidEntity)
			return emitComptimeIfExpr(state, node, expectedType, depth + 1);
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (childRule == rules.switchExpression)
				return creek.emit_switch.emitSwitchExpr(state, child, expectedType, creek.emit_switch.SwitchContext.expression, depth + 1, creek.emit_switch.SwitchStage.forcedComptime);
			if (childRule == rules.selectionStatement || childRule == rules.blockExpression)
				return emitComptimeExprValue(state, child, expectedType, depth + 1);
		}
		return creek.emit_state.EmittedValue.init;
	}
	if (rule == rules.switchExpression)
		return creek.emit_switch.emitSwitchExpr(state, node, expectedType, creek.emit_switch.SwitchContext.expression, depth + 1);
	if (rule == rules.selectionStatement)
		return emitComptimeIfExpr(state, node, expectedType, depth + 1);

	creek.types.TypeId targetType = expectedType;
	if (targetType == creek.types.invalidType) {
		immutable inferred = rule == rules.blockExpression
			? creek.emit_types.inferConstexprBlockReturnType(state, node, depth + 1)
			: creek.emit_types.inferExpressionType(state, node, depth + 1);
		targetType = creek.emit_types.decayType(*state.types, inferred);
	}
	if (targetType == creek.types.invalidType)
		targetType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);

	auto folded = creek.emit_types.evaluateComptimeOrFold(state, node, targetType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.invalid) {
		if (!state.failed)
			cast(void) creek.emit_state.failEmit(state, "expression in `constexpr` could not be evaluated at compile time");
		return creek.emit_state.EmittedValue.init;
	}
	return emitFoldedConstantValue(state, folded, targetType);
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering `comptime int N = expr;`, `comptime auto N = expr;`, and `comptime type T = ...;`
/// Lowers a `comptime`-qualified file-scope or block-scope variable or `type` alias declaration (`CK-Comptime`, `CK-Type`).
///
/// Params:
///   state = Emitter state.
///   spec = Resolved declaration specifiers (`spec.isComptime == true`).
///   nameSlice = Declared identifier.
///   varType = Declared type (`TypeKind.type_` for `comptime type`, or inferred when `spec.isAuto && !spec.hasTypeSpec`).
///   initNode = Required initializer CST entity.
///   declScope = `ComptimeDeclScope.file_` at file scope or `ComptimeDeclScope.local_` at block scope.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.emit_types;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_types.DeclSpecResult spec;
/// assert(!emitComptimeDecl(state, spec, "", creek.types.invalidType, ecrs.registry.invalidEntity, ComptimeDeclScope.file_));
/// ---
bool emitComptimeDecl(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId varType, ecrs.registry.EntityId initNode, ComptimeDeclScope declScope, size_t depth = 0) @trusted {
	if (nameSlice.length == 0 || initNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "`constexpr` declaration requires a name and initializer");

	immutable isTypeVar = (varType != creek.types.invalidType && creek.types.typeOf(*state.types, varType).kind == creek.types.TypeKind.type_)
		|| (spec.isAuto && !spec.hasTypeSpec && looksLikeTypeInit(state, initNode));
	if (isTypeVar) {
		immutable resolvedType = resolveTypeExpression(state, initNode, depth + 1);
		if (resolvedType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "cannot resolve `constexpr type` initializer");
		if (!creek.emit_state.registerTypedef(state, nameSlice, resolvedType))
			return false;
		return registerComptimeTypeSymbol(state, nameSlice, resolvedType);
	}

	creek.types.TypeId finalType = varType;
	if (spec.isAuto && !spec.hasTypeSpec) {
		finalType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode, depth + 1));
		if (finalType == creek.types.invalidType)
			finalType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	}
	auto folded = creek.emit_types.evaluateComptimeOrFold(state, initNode, finalType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.invalid)
		return state.failed ? false : creek.emit_state.failEmit(state, "`constexpr` variable initializer must evaluate at compile time");

	immutable doirName = emitComptimeConstDecl(state, finalType, folded, declScope == ComptimeDeclScope.file_);
	if (doirName == doir.core.strings.refused) return false;
	return registerComptimeConstSymbol(state, nameSlice, finalType, folded, doirName);
}

/// Emits the opening DOIR `D-Assert` pointer assertions and `comptime` scalar parameter unwrapping inside a parameterized function body.
///
/// Params:
///   state = Emitter state positioned at the start of the parameterized function's body block.
///   fnType = Parameterized `TypeKind.function_` `TypeId`.
///   paramNames = Source parameter identifiers.
///
/// Returns: True on success, or false on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(emitParameterizedFnPrelude(state, creek.types.invalidType, null));
/// ---
bool emitParameterizedFnPrelude(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(fp.string.String)[] paramNames) @trusted {
	if (fnType == creek.types.invalidType) return true;
	const fnInfo = creek.types.typeOf(*state.types, fnType);
	if (fnInfo.kind != creek.types.TypeKind.function_) return true;

	immutable paramCount = fp.dynarray.size(fnInfo.parameters);
	foreach (index; 0 .. paramCount) {
		immutable paramType = fnInfo.parameters[index];
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages)
			? fnInfo.paramStages[index]
			: creek.types.ParamStage.runtime_;
		const cName = index < paramNames.length ? fp.string.slice(paramNames[index]) : "";
		if (stage == creek.types.ParamStage.deducedType
			|| (stage == creek.types.ParamStage.comptime_ && creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_)) {
			if (cName.length > 0 && !registerBodyTypeParam(state, cName)) return false;
		} else if (stage == creek.types.ParamStage.comptime_) {
			if (!unwrapComptimeScalarParam(state, cName, paramType)) return false;
		} else if (creek.types.containsTypeParam(*state.types, paramType)
			&& creek.types.typeOf(*state.types, paramType).kind != creek.types.TypeKind.typeParam) {
			if (!emitDeducedParamAssert(state, index, paramType)) return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, deducing concrete return type of a parameterized function call
/// Solves explicit `comptime type` and deduced `auto type` parameters at a call site and returns the substituted concrete return `TypeId`.
///
/// Params:
///   state = Emitter state.
///   fnType = Parameterized `TypeKind.function_` `TypeId`.
///   suffixNode = Call `postfix_suffix` (`(...)`) CST entity.
///   depth = Recursion depth counter.
///   defaultSetIndex = Optional 1-based parameter default set index (`F-Default`).
///
/// Returns: Substituted return `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(inferParameterizedCallType(state, creek.types.invalidType, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId inferParameterizedCallType(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, ecrs.registry.EntityId suffixNode, size_t depth = 0, uint defaultSetIndex = 0) @trusted {
	if (fnType == creek.types.invalidType || suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectCallArgNodes(state, suffixNode, argNodes, depth + 1);
	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	scope(exit) fp.dynarray.free(tpNames);
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	scope(exit) fp.dynarray.free(tpBindings);
	if (!solveTypeParamsForCall(state, fnType, fp.dynarray.slice(argNodes), tpNames, tpBindings, depth + 1, defaultSetIndex))
		return creek.types.invalidType;
	return substituteTemplateType(state, creek.types.typeOf(*state.types, fnType).inner, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, emitting a call to a parameterized DOIR function (`C-Specialize`, `D-Deduce`)
/// Lowers a call to parameterized function `calleeName` (`comptime type`, `auto type`, and/or `comptime` value params) directly into DOIR `C-Specialize` / `D-Deduce`.
///
/// Params:
///   state = Emitter state.
///   calleeName = Interned DOIR function identifier.
///   fnType = Parameterized `TypeKind.function_` `TypeId`.
///   argNodes = Call-site `argument_expression` CST entities.
///   depth = Recursion depth counter.
///   defaultSetIndex = Optional 1-based parameter default set index (`F-Default`).
///
/// Returns: Resulting `EmittedValue` with `valid == true` on success.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(!emitParameterizedCall(state, doir.core.strings.unnamed, creek.types.invalidType, null).valid);
/// ---
creek.emit_state.EmittedValue emitParameterizedCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeName, creek.types.TypeId fnType, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0, uint defaultSetIndex = 0) @trusted {
	if (calleeName == doir.core.strings.unnamed || fnType == creek.types.invalidType || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;

	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	scope(exit) fp.dynarray.free(tpNames);
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	scope(exit) fp.dynarray.free(tpBindings);
	bool deduceLeading = false;
	if (!solveTypeParamsForCall(state, fnType, argNodes, tpNames, tpBindings, depth + 1, defaultSetIndex, &deduceLeading)) {
		if (!state.failed)
			cast(void) creek.emit_state.failEmit(state, "failed solving type arguments for parameterized function call");
		return creek.emit_state.EmittedValue.init;
	}

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	if (!buildParameterizedCallArgs(state, fnType, argNodes, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), callArgs, depth + 1, defaultSetIndex, deduceLeading))
		return creek.emit_state.EmittedValue.init;

	immutable retType = substituteTemplateType(state, creek.types.typeOf(*state.types, fnType).inner, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), depth + 1);
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_call_");
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeName, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory emitting parameterized function call");
		return creek.emit_state.EmittedValue.init;
	}
	doir.core.strings.StringId finalRes = resName;
	if (!isVoid && fp.dynarray.size(callArgs) == 0 && !state.inComptimeExpr && !state.emitPureComptime
		&& creek.types.typeOf(*state.types, fnType).fnStage == creek.types.FunctionStage.dual) {
		finalRes = creek.emit_state.emitUnaryCall(state, retDoir, "std.comptime_to_runtime", resName);
		if (finalRes == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	}
	return creek.emit_state.EmittedValue(finalRes, retType, false, isVoid, true);
}


// --- internal helpers: prebinding & type expressions -------------------------

private struct TypeCtorParam {
	const(char)[] name;
	creek.types.TypeId typeId = creek.types.invalidType;
	bool isTypeParam = false;
	ecrs.registry.EntityId defaultNode = ecrs.registry.invalidEntity;
	bool hasDefault = false;
}

// bounded: `creek.emit_state.maxEmitDepth`, finding `parameter_type_list` inside a function declarator
private ecrs.registry.EntityId findParamListInDeclarator(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.parameterTypeList) return node;
	if (rule == rules.blockExpression) return ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable found = findParamListInDeclarator(state, child, depth + 1);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
}

// bounded: `creek.emit_state.maxEmitDepth`, prebinding `comptime type T` / `auto type T` parameter names
private bool scanPrebindParams(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.parameterDeclaration) {
		immutable specNode = creek.emit_types.findDirectChild(state, node, rules.declarationSpecifiers);
		if (specNode == ecrs.registry.invalidEntity) return true;
		if (!specContainsTypeKeyword(state, specNode, 0)) return true;
		immutable declNode = creek.emit_types.findDirectChild(state, node, rules.declarator);
		const name = extractSimpleDeclName(state, declNode, 0);
		if (name.length == 0) return true;
		immutable tpId = creek.types.makeTypeParam(*state.types, name);
		if (tpId == creek.types.invalidType) return false;
		return creek.emit_state.registerTypedef(state, name, tpId);
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (!scanPrebindParams(state, child, depth + 1)) return false;
	return true;
}

// bounded: `32`, checking whether declaration specifiers contain `type` / `_Type`
private bool specContainsTypeKeyword(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return false;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.concreteTypeSpecifier) {
		const word = creek.emit_types.extractIdentifierText(state, node);
		return word == "type" || word == "_Type";
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (specContainsTypeKeyword(state, child, depth + 1)) return true;
	return false;
}

// bounded: `32`, extracting the identifier from a parameter declarator
private const(char)[] extractSimpleDeclName(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return null;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.qualifiedIdentifier)
		return creek.emit_types.extractIdentifierText(state, node);
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		const found = extractSimpleDeclName(state, child, depth + 1);
		if (found.length > 0) return found;
	}
	return null;
}

private creek.types.TypeId lookupTypeByName(ref creek.emit_state.EmitState state, const(char)[] name) {
	if (name.length == 0) return creek.types.invalidType;
	immutable td = creek.emit_state.lookupTypedef(state, name);
	if (td != creek.types.invalidType) return td;
	const sym = creek.emit_state.lookupSymbol(state, name);
	if (sym !is null && sym.comptimeTypeVal != creek.types.invalidType)
		return sym.comptimeTypeVal;
	if (state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek)
		return creek.emit_state.lookupTag(state, name);
	return creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving `concrete_type_name` (`int`, `const double *`)
private creek.types.TypeId resolveConcreteTypeNameNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, node, depth + 1);
	if (!spec.ok) return creek.types.invalidType;
	immutable absNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.abstractDeclarator);
	if (absNode == ecrs.registry.invalidEntity) return spec.baseType;
	auto resolved = creek.emit_types.resolveDeclarator(state, absNode, spec.baseType, depth + 1, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	return resolved.ok ? resolved.fullType : creek.types.invalidType;
}

private creek.types.TypeId resolveDerivedTypedefTypeNameNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const text = creek.emit_types.cstTrimmedText(state, node);
	auto parsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, text, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
	if (!parsed.ok) return creek.types.invalidType;
	immutable savedRoot = state.cstRoot;
	state.cstRoot = parsed.root;
	scope(exit) state.cstRoot = savedRoot;
	immutable typeNode = creek.emit_types.findDirectChild(state, parsed.root, state.grammar.rules.typeName);
	return typeNode != ecrs.registry.invalidEntity ? creek.emit_types.resolveTypeName(state, typeNode, depth + 1) : creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, resolving `Vec(int)` when parsed as a `postfix_expression`
private creek.types.TypeId resolvePostfixTypeExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const kids = parse.cst.childrenOf(*state.store, node);
	if (kids.length == 1) return resolveTypeExpression(state, kids[0], depth + 1);
	if (kids.length == 2 && creek.emit_types.cstTrimmedText(state, kids[1]).length > 0 && creek.emit_types.cstTrimmedText(state, kids[1])[0] == '(') {
		const ctorName = creek.emit_types.cstTrimmedText(state, kids[0]);
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
		scope(exit) fp.dynarray.free(argNodes);
		collectCallArgNodes(state, kids[1], argNodes, depth + 1);
		fp.string.String doirDotPath;
		scope(exit) fp.string.free(doirDotPath);
		if (creek.emit_ns.resolveDoirPassthroughPath(state, ctorName, doirDotPath)
			&& fp.string.slice(doirDotPath) == "std.types.distinct_copy"
			&& fp.dynarray.size(argNodes) == 1) {
			immutable baseType = resolveTypeExpression(state, argNodes[0], depth + 1);
			if (baseType == creek.types.invalidType) return creek.types.invalidType;
			immutable copied = creek.types.makeDistinctCopy(*state.types, baseType);
			if (copied != creek.types.invalidType)
				cast(void) creek.types.ensureDoirType(*state.types, copied, state.typesBlock, *state.strings);
			return copied;
		}
		return instantiateTypeConstructor(state, ctorName, fp.dynarray.slice(argNodes), depth + 1);
	}
	if (kids.length >= 2 && creek.emit_types.cstTrimmedText(state, kids[1]).length > 0 && creek.emit_types.cstTrimmedText(state, kids[1])[0] == '[') {
		immutable baseType = resolveTypeExpression(state, kids[0], depth + 1);
		if (baseType == creek.types.invalidType) return creek.types.invalidType;
		return applyPostfixArrayTypeBrackets(state, baseType, kids[1 .. $], depth + 1);
	}
	return creek.types.invalidType;
}

private creek.types.TypeId applyPostfixArrayTypeBrackets(ref creek.emit_state.EmitState state, creek.types.TypeId baseType, const(ecrs.registry.EntityId)[] suffixes, size_t depth) @trusted {
	creek.types.TypeId current = baseType;
	for (size_t index = suffixes.length; index > 0; --index) {
		immutable suffix = suffixes[index - 1];
		const text = creek.emit_types.cstTrimmedText(state, suffix);
		if (text.length < 2 || text[0] != '[') return creek.types.invalidType;
		immutable exprNode = creek.emit_types.findDirectChild(state, suffix, state.grammar.rules.expression);
		if (exprNode == ecrs.registry.invalidEntity) {
			current = creek.types.makeSlice(*state.types, current);
			continue;
		}
		auto dimVal = creek.emit_types.evaluateComptimeOrFold(state, exprNode, creek.types.invalidType, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(dimVal);
		if (dimVal.kind != creek.emit_types.ConstantKind.integer || dimVal.signedValue < 0)
			return creek.types.invalidType;
		current = creek.types.makeArray(*state.types, current, cast(size_t) dimVal.signedValue);
	}
	return current;
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating `comptime if (c) typeA else typeB`
private creek.types.TypeId evalTypeIfExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId ifNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, ifNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(condVal);
	if (condVal.kind != creek.emit_types.ConstantKind.integer) return creek.types.invalidType;
	immutable chosen = condVal.signedValue != 0 ? thenNode : elseNode;
	return chosen != ecrs.registry.invalidEntity ? resolveTypeExpression(state, chosen, depth + 1) : creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating a `comptime type` constructor body block
private creek.types.TypeId evalTypeBlock(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return creek.types.invalidType;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockItem) {
			immutable retType = evalTypeBlockItem(state, child, depth + 1);
			if (retType != creek.types.invalidType) return retType;
			if (state.failed) return creek.types.invalidType;
		}
	}
	return creek.types.invalidType;
}

// bounded: `creek.emit_state.maxEmitDepth`, evaluating one item inside a `comptime type` constructor body
private creek.types.TypeId evalTypeBlockItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, itemNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.declaration) {
			if (!evalTypeLocalDecl(state, child, depth + 1)) return creek.types.invalidType;
			return creek.types.invalidType;
		}
		immutable unwrapped = creek.emit_types.unwrapControlStatement(state, child);
		immutable uRule = parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId;
		if (uRule == rules.jumpStatement && fp.string.startsWith(creek.emit_types.cstTrimmedText(state, unwrapped), "return")) {
			immutable typeArgNode = creek.emit_types.findDirectChild(state, unwrapped, rules.typeArgument);
			if (typeArgNode != ecrs.registry.invalidEntity)
				return resolveTypeExpression(state, typeArgNode, depth + 1);
			immutable exprNode = creek.emit_types.findDirectChild(state, unwrapped, rules.expression);
			return resolveTypeExpression(state, exprNode, depth + 1);
		}
		if (uRule == rules.selectionStatement)
			return evalTypeIfExpr(state, unwrapped, depth + 1);
		if (uRule == rules.switchExpression)
			return creek.emit_switch.evalTypeSwitchExpr(state, unwrapped, depth + 1);
		if (rule == rules.comptimeStatement) {
			immutable swChild = creek.emit_types.findDirectChild(state, child, rules.switchExpression);
			if (swChild != ecrs.registry.invalidEntity)
				return creek.emit_switch.evalTypeSwitchExpr(state, swChild, depth + 1);
			immutable selChild = creek.emit_types.findDirectChild(state, child, rules.selectionStatement);
			if (selChild != ecrs.registry.invalidEntity)
				return evalTypeIfExpr(state, selChild, depth + 1);
			if (creek.emit_types.findDirectChild(state, child, rules.expression) != ecrs.registry.invalidEntity)
				return evalTypeIfExpr(state, child, depth + 1);
		}
		if (uRule == rules.blockExpression)
			return evalTypeBlock(state, unwrapped, depth + 1);
		immutable exprNode = uRule == rules.expressionStatement
			? creek.emit_types.findDirectChild(state, unwrapped, rules.expression)
			: unwrapped;
		if (exprNode != ecrs.registry.invalidEntity) {
			immutable savedBlock = state.activeBlock.block;
			immutable savedPure = state.emitPureComptime;
			immutable savedInFn = state.inFunction;
			state.activeBlock = state.typesBlock;
			state.emitPureComptime = true;
			state.inFunction = false;
			scope(exit) {
				state.activeBlock.block = savedBlock;
				state.emitPureComptime = savedPure;
				state.inFunction = savedInFn;
			}
			cast(void) creek.emit_expr.emitExpression(state, exprNode, depth + 1);
		}
		return creek.types.invalidType;
	}
	return creek.types.invalidType;
}

private bool evalTypeLocalDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable saNode = creek.emit_types.findDirectChild(state, declNode, rules.staticAssertDeclaration);
	if (saNode != ecrs.registry.invalidEntity)
		return creek.emit_types.evaluateStaticAssert(state, saNode, depth + 1);
	immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return true;
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode, depth + 1);
	if (!spec.ok) return false;
	immutable initDecl = findFirstInitDecl(state, declNode, 0);
	if (initDecl == ecrs.registry.invalidEntity) return true;
	immutable declaratorNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
	immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
	auto resolved = creek.emit_types.resolveDeclarator(state, declaratorNode, spec.baseType, depth + 1, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok) return false;
	return emitComptimeDecl(state, spec, fp.string.slice(resolved.name), resolved.fullType, initNode, ComptimeDeclScope.local_, depth + 1);
}

// bounded: `32`, finding the first `init_declarator` inside a `declaration`
private ecrs.registry.EntityId findFirstInitDecl(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 32) return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.initDeclarator) return node;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable found = findFirstInitDecl(state, child, depth + 1);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
}


// --- internal helpers: type constructor caching & args -----------------------

// bounded: `creek.emit_state.maxEmitDepth`, collecting `type_call_argument` nodes
private void collectTypeCallArgs(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.typeCallArgument) {
		cast(void) fp.dynarray.pushBack(output, node);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectTypeCallArgs(state, child, output, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting `argument_expression` nodes
private void collectCallArgNodes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.argumentExpression) {
		cast(void) fp.dynarray.pushBack(output, node);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectCallArgNodes(state, child, output, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, reading parameter specs of a `comptime type` constructor
private void collectTypeCtorParams(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!TypeCtorParam output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.parameterDeclaration) {
		immutable specNode = creek.emit_types.findDirectChild(state, node, rules.declarationSpecifiers);
		immutable declNode = creek.emit_types.findDirectChild(state, node, rules.declarator);
		TypeCtorParam paramEntry;
		paramEntry.name = extractSimpleDeclName(state, declNode, 0);
		if (specContainsTypeKeyword(state, specNode, 0)) {
			paramEntry.isTypeParam = true;
			paramEntry.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.type_);
		} else {
			immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode, depth + 1);
			paramEntry.typeId = spec.ok ? spec.baseType : creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		}
		immutable defWrap = creek.emit_types.findDirectChild(state, node, rules.parameterDefaultInit);
		if (defWrap != ecrs.registry.invalidEntity) {
			immutable defInit = creek.emit_types.findDirectChild(state, defWrap, rules.initializer);
			if (defInit != ecrs.registry.invalidEntity) {
				paramEntry.defaultNode = defInit;
				paramEntry.hasDefault = true;
			}
		}
		cast(void) fp.dynarray.pushBack(output, paramEntry);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectTypeCtorParams(state, child, output, depth + 1);
}

private struct EvalCtorArgsResult {
	bool ok = false;
	bool hasPatternArg = false;
}

private EvalCtorArgsResult evalTypeCtorArgs(ref creek.emit_state.EmitState state, const(TypeCtorParam)[] ctorParams, const(ecrs.registry.EntityId)[] argNodes, ecrs.registry.EntityId tmplCstRoot, ecrs.registry.EntityId callerCstRoot, ref fp.dynarray.DynamicArray!(creek.types.TypeId) evalTypes, ref fp.dynarray.DynamicArray!long evalVals, ref fp.dynarray.DynamicArray!bool evalIsType, size_t depth) @trusted {
	EvalCtorArgsResult result;
	foreach (index, ref paramEntry; ctorParams) {
		immutable useDefault = index >= argNodes.length;
		immutable exprNode = useDefault ? paramEntry.defaultNode : argNodes[index];
		immutable savedRoot = state.cstRoot;
		state.cstRoot = useDefault ? tmplCstRoot : callerCstRoot;
		scope(exit) state.cstRoot = savedRoot;
		if (paramEntry.isTypeParam) {
			immutable resolved = resolveTypeExpression(state, exprNode, depth + 1);
			if (resolved == creek.types.invalidType) {
				cast(void) creek.emit_state.failEmit(state, "invalid type argument to `constexpr type` constructor");
				return result;
			}
			if (creek.types.containsTypeParam(*state.types, resolved))
				result.hasPatternArg = true;
			if (!fp.dynarray.pushBack(evalTypes, resolved) || !fp.dynarray.pushBack(evalVals, 0L) || !fp.dynarray.pushBack(evalIsType, true))
				return result;
		} else {
			auto folded = creek.emit_types.evaluateComptimeOrFold(state, exprNode, paramEntry.typeId, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer) {
				cast(void) creek.emit_state.failEmit(state, "non-constant value argument to `constexpr type` constructor");
				return result;
			}
			if (!fp.dynarray.pushBack(evalTypes, creek.types.invalidType) || !fp.dynarray.pushBack(evalVals, folded.signedValue) || !fp.dynarray.pushBack(evalIsType, false))
				return result;
		}
	}
	result.ok = true;
	return result;
}

private creek.types.TypeId findCachedTypeCtor(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId templateNode, const(creek.types.TypeId)[] argTypes, const(long)[] argVals) {
	foreach (ref inst; fp.dynarray.slice(state.typeCtorInstances)) {
		if (inst.templateNode != templateNode) continue;
		if (fp.dynarray.slice(inst.argTypes) == argTypes && fp.dynarray.slice(inst.argValues) == argVals)
			return inst.resultType;
	}
	return creek.types.invalidType;
}

private bool cacheTypeCtorInstance(ref creek.emit_state.EmitState state, ecrs.registry.EntityId templateNode, const(char)[] ctorName, const(creek.types.TypeId)[] argTypes, const(long)[] argVals, creek.types.TypeId resultType) {
	creek.emit_state.TypeCtorInstance inst;
	inst.templateNode = templateNode;
	const copy = fp.string.clone(ctorName);
	if (copy.isNull) return false;
	inst.ctorName = cast(fp.string.String) copy.get;
	inst.resultType = resultType;
	foreach (item; argTypes)
		if (!fp.dynarray.pushBack(inst.argTypes, item)) { fp.string.free(inst.ctorName); fp.dynarray.free(inst.argTypes); return false; }
	foreach (item; argVals)
		if (!fp.dynarray.pushBack(inst.argValues, item)) { fp.string.free(inst.ctorName); fp.dynarray.free(inst.argTypes); fp.dynarray.free(inst.argValues); return false; }
	if (!fp.dynarray.pushBack(state.typeCtorInstances, inst)) {
		fp.string.free(inst.ctorName);
		fp.dynarray.free(inst.argTypes);
		fp.dynarray.free(inst.argValues);
		return false;
	}
	return true;
}

private bool bindTypeCtorScope(ref creek.emit_state.EmitState state, const(TypeCtorParam)[] ctorParams, const(creek.types.TypeId)[] evalTypes, const(long)[] evalVals) {
	foreach (index, ref paramEntry; ctorParams) {
		if (paramEntry.name.length == 0) continue;
		if (paramEntry.isTypeParam) {
			if (!creek.emit_state.registerTypedef(state, paramEntry.name, evalTypes[index])) return false;
			if (!registerComptimeTypeSymbol(state, paramEntry.name, evalTypes[index])) return false;
		} else {
			creek.emit_types.ConstantValue cv;
			cv.kind = creek.emit_types.ConstantKind.integer;
			cv.signedValue = evalVals[index];
			cv.typeId = paramEntry.typeId;
			if (!registerComptimeConstSymbol(state, paramEntry.name, paramEntry.typeId, cv, doir.core.strings.unnamed)) return false;
		}
	}
	return true;
}


// --- internal helpers: comptime if / for / while splicing --------------------

// bounded: `creek.emit_state.maxEmitDepth`, file-scope `constexpr if` / `if constexpr` (`CK-Splice`)
private bool emitComptimeIfTop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.comptimeIfTop) {
		immutable tailNode = creek.emit_types.findDirectChild(state, node, rules.comptimeIfTopTail);
		if (tailNode != ecrs.registry.invalidEntity)
			return emitComptimeIfTop(state, tailNode, depth + 1);
	}
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenBranch = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseBranch = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.comptimeTopBlock || rule == rules.comptimeIfTopTail || rule == rules.comptimeIfTop) {
			if (thenBranch == ecrs.registry.invalidEntity) thenBranch = child;
			else elseBranch = child;
		}
	}
	auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(condVal);
	if (condVal.kind != creek.emit_types.ConstantKind.integer)
		return creek.emit_state.failEmit(state, "`constexpr if` condition must evaluate to a compile-time integer");

	immutable chosen = condVal.signedValue != 0 ? thenBranch : elseBranch;
	if (chosen == ecrs.registry.invalidEntity) return true;
	immutable chosenRule = parse.cst.syntaxNodeOf(*state.store, chosen).ruleId;
	if (chosenRule == rules.comptimeIfTopTail || chosenRule == rules.comptimeIfTop)
		return emitComptimeIfTop(state, chosen, depth + 1);
	foreach (ext; parse.cst.childrenOf(*state.store, chosen)) {
		if (parse.cst.syntaxNodeOf(*state.store, ext).ruleId == rules.externalDeclaration) {
			if (!creek.emit_stmt.emitExternalDeclarationNode(state, ext)) return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, file-scope `constexpr switch` (`CK-Splice`)
private bool emitComptimeSwitchTop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	auto selected = ecrs.registry.invalidEntity;
	if (!creek.emit_switch.selectComptimeSpliceArm(state, node, state.grammar.rules.comptimeTopSwitchArm, selected, depth + 1))
		return false;
	if (selected == ecrs.registry.invalidEntity) return true;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, selected).ruleId == rules.externalDeclaration)
		return creek.emit_stmt.emitExternalDeclarationNode(state, selected);
	foreach (ext; parse.cst.childrenOf(*state.store, selected)) {
		if (parse.cst.syntaxNodeOf(*state.store, ext).ruleId == rules.externalDeclaration) {
			if (!creek.emit_stmt.emitExternalDeclarationNode(state, ext)) return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, file-scope `comptime for`/`while` (`CK-Splice`)
private bool emitComptimeLoopTop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable bodyBlock = creek.emit_types.findDirectChild(state, node, rules.comptimeTopBlock);
	if (bodyBlock == ecrs.registry.invalidEntity) return true;
	return unrollComptimeLoop(state, node, bodyBlock, true, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, statement-position `comptime if` (`CK-Splice`)
private bool emitComptimeIfStmt(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(condVal);
	if (condVal.kind == creek.emit_types.ConstantKind.integer) {
		immutable chosen = condVal.signedValue != 0 ? thenNode : elseNode;
		if (chosen == ecrs.registry.invalidEntity) return true;
		return creek.emit_stmt.emitStatementNode(state, chosen, depth + 1);
	}
	if (state.inParameterizedFn)
		return creek.emit_stmt.emitComptimeDoirIfStmt(state, node, depth + 1);
	return creek.emit_state.failEmit(state, "`constexpr if` condition must evaluate at compile time");
}

// bounded: `creek.emit_state.maxEmitDepth`, expression-position `constexpr if`
private creek.emit_state.EmittedValue emitComptimeIfExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.statement) {
			if (thenNode == ecrs.registry.invalidEntity) thenNode = child;
			else elseNode = child;
		}
	}
	auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(condVal);
	if (condVal.kind == creek.emit_types.ConstantKind.integer) {
		immutable chosen = condVal.signedValue != 0 ? thenNode : elseNode;
		if (chosen == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
		immutable unwrapped = creek.emit_types.unwrapControlStatement(state, chosen);
		immutable unwrappedRule = parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId;
		if (unwrappedRule == rules.blockExpression)
			return creek.emit_stmt.emitBlockExprValue(state, unwrapped, null, expectedType, depth + 1);
		if (unwrappedRule == rules.comptimeStatement)
			return emitComptimeExprValue(state, unwrapped, expectedType, depth + 1);
		if (unwrappedRule == rules.jumpStatement || unwrappedRule == rules.deferStatement || unwrappedRule == rules.expressionStatement || unwrappedRule == rules.iterationStatement || unwrappedRule == rules.selectionStatement) {
			if (!creek.emit_stmt.emitStatementNode(state, chosen, depth + 1))
				return creek.emit_state.EmittedValue.init;
			return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
		}
		return creek.emit_expr.emitRvalue(state, unwrapped, depth + 1);
	}
	if (state.inParameterizedFn) {
		if (!creek.emit_stmt.emitComptimeDoirIfStmt(state, node, depth + 1))
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	}
	cast(void) creek.emit_state.failEmit(state, "`constexpr if` condition must evaluate at compile time");
	return creek.emit_state.EmittedValue.init;
}

// bounded: `creek.emit_state.maxEmitDepth`, statement-position `comptime for`/`while`
private bool emitComptimeLoopStmt(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.statement || rule == rules.blockExpression) {
			bodyNode = child;
			break;
		}
	}
	if (bodyNode == ecrs.registry.invalidEntity) return true;
	return unrollComptimeLoop(state, node, bodyNode, false, depth + 1);
}

// bounded: `4096` iterations, unrolling `comptime for (int i = a; cond; step) { ... }` or `comptime while (cond) { ... }`
private bool unrollComptimeLoop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId loopNode, ecrs.registry.EntityId bodyNode, bool isTopLevel, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	const rules = &state.grammar.rules;
	immutable forHeader = creek.emit_types.findDirectChild(state, loopNode, rules.forHeader);
	if (forHeader != ecrs.registry.invalidEntity) {
		immutable rangeHeader = creek.emit_types.findDirectChild(state, forHeader, rules.forRangeHeader);
		if (rangeHeader != ecrs.registry.invalidEntity) {
			immutable loopCtx = isTopLevel ? creek.emit_reflect.ReflectLoopContext.topLevel : creek.emit_reflect.ReflectLoopContext.statement;
			return creek.emit_reflect.unrollComptimeRangeFor(state, rangeHeader, bodyNode, loopCtx, depth + 1);
		}
	}
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId stepNode = ecrs.registry.invalidEntity;
	fp.string.String iterName;
	scope(exit) fp.string.free(iterName);
	creek.types.TypeId iterType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	long iterValue = 0;

	if (forHeader != ecrs.registry.invalidEntity) {
		if (!setupComptimeForHeader(state, forHeader, iterName, iterType, iterValue, condNode, stepNode, depth + 1))
			return false;
	} else {
		condNode = creek.emit_types.findDirectChild(state, loopNode, rules.expression);
	}

	enum size_t maxComptimeIterations = 4096;
	foreach (iteration; 0 .. maxComptimeIterations) {
		if (fp.string.size(iterName) > 0) {
			if (!updateComptimeIterBinding(state, fp.string.slice(iterName), iterType, iterValue)) return false;
		}
		if (condNode != ecrs.registry.invalidEntity) {
			auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(condVal);
			if (condVal.kind != creek.emit_types.ConstantKind.integer)
				return creek.emit_state.failEmit(state, "`constexpr` loop condition must evaluate at compile time");
			if (condVal.signedValue == 0) return true;
		}
		if (isTopLevel) {
			foreach (ext; parse.cst.childrenOf(*state.store, bodyNode)) {
				if (parse.cst.syntaxNodeOf(*state.store, ext).ruleId == rules.externalDeclaration)
					if (!creek.emit_stmt.emitExternalDeclarationNode(state, ext)) return false;
			}
		} else if (!creek.emit_stmt.emitStatementNode(state, bodyNode, depth + 1)) {
			return false;
		}
		if (stepNode != ecrs.registry.invalidEntity) {
			if (!applyComptimeLoopStep(state, stepNode, iterValue, depth + 1))
				return false;
		}
	}
	return creek.emit_state.failEmit(state, "`constexpr` loop exceeded 4096 compile-time unroll limit");
}

// bounded: `4096` iterations, unrolling `constexpr for` / `constexpr while` inside a struct/union body
private bool unrollComptimeMemberLoop(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId loopNode, ecrs.registry.EntityId bodyNode, ref creek.emit_types.BitfieldPackState packState, size_t depth, fp.dynarray.DynamicArray!(creek.emit_types.DeferredTypeMember)* deferredMembers) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	const rules = &state.grammar.rules;
	immutable forHeader = creek.emit_types.findDirectChild(state, loopNode, rules.forHeader);
	if (forHeader != ecrs.registry.invalidEntity) {
		immutable rangeHeader = creek.emit_types.findDirectChild(state, forHeader, rules.forRangeHeader);
		if (rangeHeader != ecrs.registry.invalidEntity) {
			auto sink = creek.emit_reflect.MemberLoopSink(recordId, recordKind, &packState, deferredMembers);
			return creek.emit_reflect.unrollComptimeMemberRangeFor(state, rangeHeader, bodyNode, sink, depth + 1);
		}
	}
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId stepNode = ecrs.registry.invalidEntity;
	fp.string.String iterName;
	scope(exit) fp.string.free(iterName);
	creek.types.TypeId iterType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	long iterValue = 0;

	if (forHeader != ecrs.registry.invalidEntity) {
		if (!setupComptimeForHeader(state, forHeader, iterName, iterType, iterValue, condNode, stepNode, depth + 1))
			return false;
	} else {
		condNode = creek.emit_types.findDirectChild(state, loopNode, rules.expression);
	}

	enum size_t maxComptimeIterations = 4096;
	foreach (iteration; 0 .. maxComptimeIterations) {
		if (fp.string.size(iterName) > 0 && !updateComptimeIterBinding(state, fp.string.slice(iterName), iterType, iterValue))
			return false;
		if (condNode != ecrs.registry.invalidEntity) {
			auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(condVal);
			if (condVal.kind != creek.emit_types.ConstantKind.integer)
				return creek.emit_state.failEmit(state, "`constexpr` loop condition must evaluate at compile time");
			if (condVal.signedValue == 0) return true;
		}
		if (!emitComptimeMemberBlockChildren(state, recordId, recordKind, bodyNode, packState, depth + 1, deferredMembers))
			return false;
		if (stepNode != ecrs.registry.invalidEntity && !applyComptimeLoopStep(state, stepNode, iterValue, depth + 1))
			return false;
	}
	return creek.emit_state.failEmit(state, "`constexpr` loop exceeded 4096 compile-time unroll limit");
}

private bool setupComptimeForHeader(ref creek.emit_state.EmitState state, ecrs.registry.EntityId headerNode, ref fp.string.String iterName, ref creek.types.TypeId iterType, ref long iterValue, ref ecrs.registry.EntityId condNode, ref ecrs.registry.EntityId stepNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const headerText = creek.emit_types.cstTrimmedText(state, headerNode);
	immutable headerStart = parse.cst.spanOf(*state.store, headerNode).startByte;
	size_t firstSemi = fp.pointer.notFound;
	size_t secondSemi = fp.pointer.notFound;
	foreach (offset, character; headerText) {
		if (character == ';') {
			if (firstSemi == fp.pointer.notFound) firstSemi = offset;
			else if (secondSemi == fp.pointer.notFound) secondSemi = offset;
		}
	}
	foreach (child; parse.cst.childrenOf(*state.store, headerNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.forInit) {
			immutable declNode = creek.emit_types.findDirectChild(state, child, rules.declaration) != ecrs.registry.invalidEntity
				? creek.emit_types.findDirectChild(state, child, rules.declaration)
				: (creek.emit_types.findDirectChild(state, child, rules.declarationSpecifiers) != ecrs.registry.invalidEntity ? child : ecrs.registry.invalidEntity);
			if (declNode != ecrs.registry.invalidEntity) {
				immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
				immutable initDecl = findFirstInitDecl(state, declNode, 0);
				immutable spec = specNode != ecrs.registry.invalidEntity ? creek.emit_types.resolveDeclSpecifiers(state, specNode, depth + 1) : creek.emit_types.DeclSpecResult.init;
				if (spec.ok && initDecl != ecrs.registry.invalidEntity) {
					immutable dNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
					immutable iNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
					const nameSlice = extractSimpleDeclName(state, dNode, 0);
					if (nameSlice.length > 0 && !fp.string.concatenate(iterName, nameSlice)) return false;
					iterType = spec.hasTypeSpec ? spec.baseType : creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
					if (iNode != ecrs.registry.invalidEntity) {
						auto initVal = creek.emit_types.evaluateComptimeOrFold(state, iNode, iterType, depth + 1);
						scope(exit) creek.emit_types.freeConstantValue(initVal);
						if (initVal.kind != creek.emit_types.ConstantKind.integer)
							return creek.emit_state.failEmit(state, "`constexpr for` initializer must be a compile-time integer");
						iterValue = initVal.signedValue;
					}
				}
			}
		} else if (rule == rules.expression) {
			immutable relPos = parse.cst.spanOf(*state.store, child).startByte - headerStart;
			if (secondSemi != fp.pointer.notFound && relPos > secondSemi) stepNode = child;
			else condNode = child;
		}
	}
	return true;
}

private bool updateComptimeIterBinding(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId iterType, long value) {
	creek.emit_state.SymbolEntry entry;
	const copy = fp.string.clone(nameSlice);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory registering constexpr loop variable");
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

private bool applyComptimeLoopStep(ref creek.emit_state.EmitState state, ecrs.registry.EntityId stepNode, ref long iterValue, size_t depth) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, stepNode);
	if (fp.string.startsWith(raw, "++") || fp.string.endsWith(raw, "++")) { ++iterValue; return true; }
	if (fp.string.startsWith(raw, "--") || fp.string.endsWith(raw, "--")) { --iterValue; return true; }
	const rules = &state.grammar.rules;
	immutable assignNode = findAssignNode(state, stepNode, 0);
	if (assignNode != ecrs.registry.invalidEntity) {
		const kids = parse.cst.childrenOf(*state.store, assignNode);
		if (kids.length == 3 && parse.cst.syntaxNodeOf(*state.store, kids[1]).ruleId == rules.assignmentOperator) {
			const opText = creek.emit_types.cstTrimmedText(state, kids[1]);
			auto rightVal = creek.emit_types.evaluateComptimeOrFold(state, kids[2], creek.types.invalidType, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(rightVal);
			if (rightVal.kind == creek.emit_types.ConstantKind.integer) {
				if (opText == "=") iterValue = rightVal.signedValue;
				else if (opText == "+=") iterValue += rightVal.signedValue;
				else if (opText == "-=") iterValue -= rightVal.signedValue;
				else if (opText == "*=") iterValue *= rightVal.signedValue;
				else if (opText == "/=" && rightVal.signedValue != 0) iterValue /= rightVal.signedValue;
				else return creek.emit_state.failEmit(state, "unsupported step operator in `constexpr for`");
				return true;
			}
		}
	}
	return creek.emit_state.failEmit(state, "unsupported step expression in `constexpr for`");
}

// bounded: `16`, locating `assignment_expression` with operator inside a step expression
private ecrs.registry.EntityId findAssignNode(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return ecrs.registry.invalidEntity;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == rules.assignmentExpression
		&& parse.cst.childrenOf(*state.store, node).length == 3)
		return node;
	const kids = parse.cst.childrenOf(*state.store, node);
	if (kids.length == 1) return findAssignNode(state, kids[0], depth + 1);
	return ecrs.registry.invalidEntity;
}

// bounded: `creek.emit_state.maxEmitDepth`, executing `comptime { ... }` statement block
private bool executeComptimeBlockItems(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, size_t depth) @trusted {
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockItem) {
			immutable declNode = creek.emit_types.findDirectChild(state, child, rules.declaration);
			if (declNode != ecrs.registry.invalidEntity) {
				if (!evalTypeLocalDecl(state, declNode, depth + 1)) return false;
				continue;
			}
			immutable ctStmt = creek.emit_types.findDirectChild(state, child, rules.comptimeStatement);
			if (ctStmt != ecrs.registry.invalidEntity) {
				if (!emitComptimeStatement(state, ctStmt, depth + 1)) return false;
				continue;
			}
			immutable stmtNode = creek.emit_types.findDirectChild(state, child, rules.unlabeledStatement);
			if (stmtNode != ecrs.registry.invalidEntity) {
				if (!emitComptimeBlockStmt(state, stmtNode, depth + 1)) return false;
				continue;
			}
		}
	}
	return true;
}

private bool emitComptimeBlockStmt(ref creek.emit_state.EmitState state, ecrs.registry.EntityId stmtNode, size_t depth) @trusted {
	if (state.emitPureComptime && state.inComptimeExpr)
		return creek.emit_stmt.emitStatementNode(state, stmtNode, depth + 1);
	immutable fnTypeName = creek.emit_state.freshName(state, "_c_ctblk_t_");
	immutable fnName = creek.emit_state.freshName(state, "_c_ctblk_");
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable fnTypeEntity = doir.core.builders.pushFunctionType(state.rootBlock, fnTypeName, typeId);
	if (fnTypeEntity == ecrs.registry.invalidEntity || !doir.core.builders.setReturnType(*state.store, fnTypeEntity, voidDoir))
		return creek.emit_state.failEmit(state, "out of memory creating `constexpr` block function type");
	immutable doir.core.strings.StringId[1] stageArgs = [fnTypeName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "std.types.always_comptime"), stageArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory marking `constexpr` block always_comptime");
	const bodyBlock = doir.core.builders.pushBlock(state.rootBlock, fnName, fnTypeName);
	if (bodyBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory creating `constexpr` block body");
	immutable savedBlockId = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedInCt = state.inComptimeExpr;
	immutable savedPure = state.emitPureComptime;
	immutable savedTerm = state.blockTerminated;
	immutable savedRet = state.currentReturnType;
	state.activeBlock.block = bodyBlock.block;
	state.inFunction = true;
	state.inComptimeExpr = true;
	state.emitPureComptime = true;
	state.blockTerminated = false;
	state.currentReturnType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	scope(exit) {
		state.activeBlock.block = savedBlockId;
		state.inFunction = savedInFn;
		state.inComptimeExpr = savedInCt;
		state.emitPureComptime = savedPure;
		state.blockTerminated = savedTerm;
		state.currentReturnType = savedRet;
	}
	if (!creek.emit_stmt.emitStatementNode(state, stmtNode, depth + 1)) return false;
	if (!state.blockTerminated) {
		immutable doir.core.strings.StringId[1] retArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity)
			return false;
	}
	immutable doir.core.strings.StringId[0] noArgs;
	return doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, voidDoir, fnName, noArgs[]) != ecrs.registry.invalidEntity;
}


// --- internal helpers: comptime decls & parameterized calls ------------------

private bool looksLikeTypeInit(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	return fp.string.startsWith(raw, "type(") || fp.string.startsWith(raw, "_Type(")
		|| fp.string.startsWith(raw, "struct ") || fp.string.startsWith(raw, "struct{")
		|| fp.string.startsWith(raw, "union ") || fp.string.startsWith(raw, "union{")
		|| fp.string.startsWith(raw, "enum ") || fp.string.startsWith(raw, "enum{");
}

private creek.emit_state.EmittedValue emitFoldedConstantValue(ref creek.emit_state.EmitState state, ref const creek.emit_types.ConstantValue folded, creek.types.TypeId targetType) {
	if (folded.kind == creek.emit_types.ConstantKind.floating) {
		immutable floatName = creek.emit_state.emitRuntimeFloat(state, targetType, folded.floatValue, folded.rawFloatText);
		return creek.emit_state.EmittedValue(floatName, targetType, false, false, floatName != doir.core.strings.refused);
	}
	immutable isSigned = creek.types.isSignedKind(creek.types.typeOf(*state.types, targetType).kind);
	immutable isNeg = isSigned && !folded.isUnsigned && folded.signedValue < 0;
	immutable magnitude = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
	immutable intName = creek.emit_state.emitRuntimeInteger(state, targetType, magnitude, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
	return creek.emit_state.EmittedValue(intName, targetType, false, false, intName != doir.core.strings.refused);
}

private doir.core.strings.StringId emitComptimeConstDecl(ref creek.emit_state.EmitState state, creek.types.TypeId varType, ref const creek.emit_types.ConstantValue folded, bool isFileScope) {
	if (folded.kind == creek.emit_types.ConstantKind.stringBytes)
		return doir.core.strings.unnamed;
	immutable doirType = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	if (doirType == doir.core.strings.refused) return doir.core.strings.refused;
	immutable nameId = creek.emit_state.freshName(state, "_ct_val_");
	auto targetBlock = isFileScope ? state.rootBlock : state.activeBlock;
	doir.core.components.ast.ConstantVal astVal;
	if (folded.kind == creek.emit_types.ConstantKind.floating) {
		astVal = doir.core.components.ast.floatConstant(folded.floatValue);
	} else {
		immutable isSigned = creek.types.isSignedKind(creek.types.typeOf(*state.types, varType).kind);
		immutable isNeg = isSigned && !folded.isUnsigned && folded.signedValue < 0;
		immutable magnitude = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
		astVal = isNeg
			? doir.core.components.ast.negativeIntegerConstant(magnitude)
			: doir.core.components.ast.integerConstant(magnitude);
	}
	if (doir.core.builders.pushConstant(targetBlock, nameId, doirType, astVal) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return nameId;
}

private bool registerComptimeTypeSymbol(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId resolvedType) {
	creek.emit_state.SymbolEntry entry;
	const copy = fp.string.clone(nameSlice);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory registering comptime type");
	entry.name = cast(fp.string.String) copy.get;
	entry.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.type_);
	entry.comptimeTypeVal = resolvedType;
	entry.kind = creek.emit_state.SymbolKind.typeParam;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool registerComptimeConstSymbol(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId varType, ref const creek.emit_types.ConstantValue folded, doir.core.strings.StringId doirId) {
	creek.emit_state.SymbolEntry entry;
	const copy = fp.string.clone(nameSlice);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory registering comptime constant");
	entry.name = cast(fp.string.String) copy.get;
	if (doirId != doir.core.strings.unnamed) {
		const doirCopy = fp.string.clone(doir.core.strings.text(*state.strings, doirId));
		if (!doirCopy.isNull) entry.doirName = cast(fp.string.String) doirCopy.get;
	}
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.comptimeConstant;
	entry.isConst = true;
	entry.hasConstexprValue = true;
	entry.doirMaterialized = true;
	if (folded.kind == creek.emit_types.ConstantKind.stringBytes) {
		const sCopy = fp.string.clone(fp.string.slice(folded.textValue));
		if (sCopy.isNull) {
			fp.string.free(entry.name);
			fp.string.free(entry.doirName);
			return creek.emit_state.failEmit(state, "out of memory registering comptime string");
		}
		entry.comptimeStringVal = cast(fp.string.String) sCopy.get;
		entry.hasStringConstant = true;
	} else if (folded.kind == creek.emit_types.ConstantKind.floating) {
		entry.hasFloatConstant = true;
		entry.floatConstantValue = folded.floatValue;
	} else {
		entry.constantValue = folded.signedValue;
		entry.isUnsignedConstant = folded.isUnsigned;
	}
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool registerBodyTypeParam(ref creek.emit_state.EmitState state, const(char)[] nameSlice) {
	immutable existing = creek.emit_state.lookupTypedef(state, nameSlice);
	immutable tpId = existing != creek.types.invalidType ? existing : creek.types.makeTypeParam(*state.types, nameSlice);
	if (tpId == creek.types.invalidType) return false;
	if (!creek.emit_state.registerTypedef(state, nameSlice, tpId)) return false;
	return registerComptimeTypeSymbol(state, nameSlice, tpId);
}

private bool unwrapComptimeScalarParam(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId paramType) {
	if (nameSlice.length == 0) return true;
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	const doirCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering comptime parameter");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) doirCopy.get;
	entry.typeId = paramType;
	entry.kind = creek.emit_state.SymbolKind.comptimeParam;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool emitDeducedParamAssert(ref creek.emit_state.EmitState state, size_t index, creek.types.TypeId paramType) {
	immutable expectedDoir = creek.emit_state.emitTypeName(state, paramType);
	if (expectedDoir == doir.core.strings.refused) return false;
	fp.string.String ptName;
	scope(exit) fp.string.free(ptName);
	if (!fp.string.concatenate(ptName, "_pt_") || !fp.string.numbers.appendUnsigned(ptName, index)) return false;
	immutable ptId = doir.core.strings.intern(*state.strings, fp.string.slice(ptName));
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable sameId = creek.emit_state.emitBinaryCall(state, u1Doir, "std.types.is_same_type", ptId, expectedDoir);
	if (sameId == doir.core.strings.refused) return false;

	immutable msgName = creek.emit_state.freshName(state, "_da_msg_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable msgLit = doir.core.strings.intern(*state.strings, "parameter type does not match deduced type");
	if (doir.core.builders.pushConstant(state.activeBlock, msgName, cstrType, doir.core.components.ast.bytesConstant(msgLit)) == ecrs.registry.invalidEntity)
		return false;
	immutable doir.core.strings.StringId[2] assertArgs = [sameId, msgName];
	return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.diagnostics.assert"), assertArgs[]) != ecrs.registry.invalidEntity;
}

/// Counts contiguous leading `constexpr type` parameters on `fnType` eligible for call-site deduction.
package size_t countLeadingComptimeTypeParams(ref const creek.types.TypeTable types, creek.types.TypeId fnType) {
	if (fnType == creek.types.invalidType) return 0;
	const fnInfo = &creek.types.typeOf(types, fnType);
	if (fnInfo.kind != creek.types.TypeKind.function_) return 0;
	size_t count = 0;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.comptime_ && creek.types.typeOf(types, fnInfo.parameters[index]).kind == creek.types.TypeKind.type_)
			++count;
		else
			break;
	}
	return count;
}

/// Side-effect-free predicate returning true when call argument CST node `argNode` syntactically or semantically names a type.
package bool isTypeExpressionArg(ref creek.emit_state.EmitState state, ecrs.registry.EntityId argNode) @trusted {
	if (argNode == ecrs.registry.invalidEntity) return false;
	const rules = &state.grammar.rules;
	if (parse.cst.syntaxNodeOf(*state.store, argNode).ruleId == rules.typeArgument
		|| creek.emit_types.findDirectChild(state, argNode, rules.typeArgument) != ecrs.registry.invalidEntity)
		return true;
	const raw = creek.emit_types.cstTrimmedText(state, argNode);
	if (raw.length == 0) return false;
	if (looksLikeTypeInit(state, argNode)) return true;
	size_t parenPos = fp.pointer.notFound;
	foreach (index, character; raw) {
		if (character == '(') { parenPos = index; break; }
	}
	if (parenPos != fp.pointer.notFound) {
		if (parenPos == 0) return false;
		size_t headEnd = parenPos;
		while (headEnd > 0 && (raw[headEnd - 1] == ' ' || raw[headEnd - 1] == '\t')) --headEnd;
		const headSym = headEnd > 0 ? creek.emit_state.lookupSymbol(state, raw[0 .. headEnd]) : null;
		return headSym !is null && headSym.kind == creek.emit_state.SymbolKind.typeConstructor;
	}
	const sym = creek.emit_state.lookupSymbol(state, raw);
	if (sym !is null && sym.kind != creek.emit_state.SymbolKind.typeParam) return false;
	return lookupTypeByName(state, raw) != creek.types.invalidType;
}

/// Synthetic compile-time argument mode for `shouldDeduceLeadingTypeParams`.
package enum SyntheticArgMode : ubyte {
	none = 0, /// No synthetic compile-time argument.
	comptimeString = 1, /// Call supplies a synthetic `constexpr char[]` argument.
}

/// Returns true when a call with `providedArgs` omits the leading `constexpr type` parameters of `fnType` so they should be deduced.
package bool shouldDeduceLeadingTypeParams(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, size_t providedArgs, ecrs.registry.EntityId firstCallArgNode, uint defaultSetIndex, SyntheticArgMode syntheticMode = SyntheticArgMode.none) @trusted {
	immutable leadTypes = countLeadingComptimeTypeParams(*state.types, fnType);
	if (leadTypes == 0) return false;
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	size_t fixedCount = 0;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.deducedType) ++fixedCount;
	}
	size_t minReq = creek.emit_state.minRequiredParams(state, fnType, defaultSetIndex);
	if (syntheticMode == SyntheticArgMode.comptimeString) {
		if (fixedCount > 0) --fixedCount;
		if (minReq > 0) --minReq;
	}
	if (providedArgs < minReq)
		return providedArgs + leadTypes >= minReq;
	immutable isVariadic = fnInfo.variadic == creek.types.VariadicKind.variadic;
	immutable withinDeducedArity = isVariadic ? (providedArgs + leadTypes >= minReq) : (providedArgs <= fixedCount - leadTypes);
	if (!withinDeducedArity) return false;
	return firstCallArgNode == ecrs.registry.invalidEntity || !isTypeExpressionArg(state, firstCallArgNode);
}

private bool allTypeParamsBound(const(creek.types.TypeId)[] tpBindings) @safe {
	foreach (bound; tpBindings)
		if (bound == creek.types.invalidType) return false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, matching explicit and deduced type parameters at a parameterized call site
private bool solveTypeParamsForCall(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(ecrs.registry.EntityId)[] argNodes, ref fp.dynarray.DynamicArray!(const(char)[]) tpNames, ref fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings, size_t depth, uint defaultSetIndex = 0, bool* deducedLeadingOut = null) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnType);
	immutable paramCount = fp.dynarray.size(fnInfo.parameters);
	const defSet = creek.emit_state.getParamDefaultSet(state, defaultSetIndex);
	immutable leadTypes = countLeadingComptimeTypeParams(*state.types, fnType);
	immutable deduceLeading = leadTypes > 0 && shouldDeduceLeadingTypeParams(state, fnType, argNodes.length, argNodes.length > 0 ? argNodes[0] : ecrs.registry.invalidEntity, defaultSetIndex);
	if (deducedLeadingOut !is null) *deducedLeadingOut = deduceLeading;
	immutable explicitBoundCount = deduceLeading ? 0 : leadTypes;
	size_t argCursor = 0;

	foreach (index; 0 .. paramCount) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType || (deduceLeading && index < leadTypes)) {
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			if (!fp.dynarray.pushBack(tpNames, name) || !fp.dynarray.pushBack(tpBindings, creek.types.invalidType)) return false;
		} else if (stage == creek.types.ParamStage.comptime_ && creek.types.typeOf(*state.types, fnInfo.parameters[index]).kind == creek.types.TypeKind.type_) {
			ecrs.registry.EntityId argNode = ecrs.registry.invalidEntity;
			immutable savedRoot = state.cstRoot;
			scope(exit) state.cstRoot = savedRoot;
			if (argCursor < argNodes.length) {
				argNode = argNodes[argCursor++];
			} else if (index < defSet.length && defSet[index].hasDefault) {
				argNode = defSet[index].initNode;
				if (defSet[index].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[index].cstRoot;
			} else {
				return false;
			}
			immutable resolved = resolveTypeExpression(state, argNode, depth + 1);
			if (resolved == creek.types.invalidType) return false;
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			if (!fp.dynarray.pushBack(tpNames, name) || !fp.dynarray.pushBack(tpBindings, resolved)) return false;
		} else {
			ecrs.registry.EntityId argNode = ecrs.registry.invalidEntity;
			immutable savedRoot = state.cstRoot;
			scope(exit) state.cstRoot = savedRoot;
			if (argCursor < argNodes.length) {
				argNode = argNodes[argCursor++];
			} else if (index < defSet.length && defSet[index].hasDefault) {
				argNode = defSet[index].initNode;
				if (defSet[index].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[index].cstRoot;
			} else {
				return false;
			}
			if (stage == creek.types.ParamStage.runtime_ && creek.types.containsTypeParam(*state.types, fnInfo.parameters[index])) {
				immutable wantsSlice = creek.types.typeOf(*state.types, fnInfo.parameters[index]).kind == creek.types.TypeKind.slice;
				immutable rawArgType = creek.emit_types.inferExpressionType(state, argNode, depth + 1);
				immutable argType = wantsSlice ? rawArgType : creek.emit_types.decayType(*state.types, rawArgType);
				if (!matchPatternType(*state.types, fnInfo.parameters[index], argType, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0, explicitBoundCount))
					return false;
			}
		}
	}
	return argCursor == argNodes.length && allTypeParamsBound(fp.dynarray.slice(tpBindings));
}

// bounded: `32`, unifying a parameterized pattern (`T`, `T *`, `Option(auto)`) against a concrete call argument type
/// Unifies a parameterized template type pattern (`T`, `T *`, `Option(auto)`, `U (*)(T)`) against a concrete call argument type.
package bool matchPatternType(ref const creek.types.TypeTable types, creek.types.TypeId pattern, creek.types.TypeId actual, const(char)[][] tpNames, creek.types.TypeId[] tpBindings, size_t depth, size_t explicitBoundCount = 0) {
	if (depth >= 32 || pattern == creek.types.invalidType || actual == creek.types.invalidType) return false;
	const patInfo = &creek.types.typeOf(types, pattern);
	if (patInfo.kind == creek.types.TypeKind.typeParam) {
		const name = fp.string.slice(patInfo.tagName);
		foreach (index; 0 .. tpNames.length) {
			if (tpNames[index] == name) {
				if (tpBindings[index] == creek.types.invalidType) {
					tpBindings[index] = actual;
					return true;
				}
				if (index < explicitBoundCount) return true;
				return tpBindings[index] == actual;
			}
		}
		return true;
	}
	const actInfo = &creek.types.typeOf(types, actual);
	if (patInfo.kind == creek.types.TypeKind.typeCtorPattern) {
		if (actInfo.typeCtorTemplate == ecrs.registry.invalidEntity || actInfo.typeCtorTemplate != patInfo.typeCtorTemplate)
			return false;
		immutable nArgs = fp.dynarray.size(patInfo.typeCtorArgTypes);
		if (fp.dynarray.size(actInfo.typeCtorArgTypes) != nArgs) return false;
		foreach (i; 0 .. nArgs) {
			if (patInfo.typeCtorArgIsType[i]) {
				if (!matchPatternType(types, patInfo.typeCtorArgTypes[i], actInfo.typeCtorArgTypes[i], tpNames, tpBindings, depth + 1, explicitBoundCount))
					return false;
			} else if (patInfo.typeCtorArgVals[i] != actInfo.typeCtorArgVals[i]) {
				return false;
			}
		}
		return true;
	}
	if (patInfo.kind == creek.types.TypeKind.pointer && actInfo.kind == creek.types.TypeKind.pointer)
		return matchPatternType(types, patInfo.inner, actInfo.inner, tpNames, tpBindings, depth + 1, explicitBoundCount);
	if (patInfo.kind == creek.types.TypeKind.array && actInfo.kind == creek.types.TypeKind.array)
		return matchPatternType(types, patInfo.inner, actInfo.inner, tpNames, tpBindings, depth + 1, explicitBoundCount);
	if (patInfo.kind == creek.types.TypeKind.slice && (actInfo.kind == creek.types.TypeKind.slice || actInfo.kind == creek.types.TypeKind.array)) {
		if (!patInfo.arrayConstElements && actInfo.arrayConstElements) return false;
		return matchPatternType(types, patInfo.inner, actInfo.inner, tpNames, tpBindings, depth + 1, explicitBoundCount);
	}
	if (patInfo.kind == creek.types.TypeKind.slice && actInfo.kind == creek.types.TypeKind.comptimeString) {
		if (!patInfo.arrayConstElements) return false;
		return matchPatternType(types, patInfo.inner, creek.types.builtinType(types, creek.types.TypeKind.char_), tpNames, tpBindings, depth + 1, explicitBoundCount);
	}
	if (patInfo.kind == creek.types.TypeKind.function_ && actInfo.kind == creek.types.TypeKind.function_)
		return matchFunctionPatternType(types, pattern, actual, tpNames, tpBindings, depth + 1, explicitBoundCount);
	return pattern == actual;
}

// bounded: `32`, unifying a function pattern (`U(T)`) against a concrete function type
private bool matchFunctionPatternType(ref const creek.types.TypeTable types, creek.types.TypeId pattern, creek.types.TypeId actual, const(char)[][] tpNames, creek.types.TypeId[] tpBindings, size_t depth, size_t explicitBoundCount) {
	const patInfo = &creek.types.typeOf(types, pattern);
	const actInfo = &creek.types.typeOf(types, actual);
	if (patInfo.variadic != actInfo.variadic || fp.dynarray.size(patInfo.parameters) != fp.dynarray.size(actInfo.parameters))
		return false;
	if (!matchPatternType(types, patInfo.inner, actInfo.inner, tpNames, tpBindings, depth, explicitBoundCount))
		return false;
	foreach (paramIndex; 0 .. fp.dynarray.size(patInfo.parameters)) {
		if (!matchPatternType(types, patInfo.parameters[paramIndex], actInfo.parameters[paramIndex], tpNames, tpBindings, depth, explicitBoundCount))
			return false;
	}
	return true;
}

// bounded: `32`, substituting template type params including `TypeKind.typeCtorPattern` instantiations
private creek.types.TypeId substituteTemplateType(ref creek.emit_state.EmitState state, creek.types.TypeId pattern, const(char[])[] tpNames, const(creek.types.TypeId)[] tpBindings, size_t depth) @trusted {
	if (depth >= 32 || pattern == creek.types.invalidType) return pattern;
	immutable kind = creek.types.typeOf(*state.types, pattern).kind;
	if (kind == creek.types.TypeKind.typeCtorPattern) {
		immutable tmplNode = creek.types.typeOf(*state.types, pattern).typeCtorTemplate;
		immutable nArgs = fp.dynarray.size(creek.types.typeOf(*state.types, pattern).typeCtorArgTypes);
		fp.dynarray.DynamicArray!(creek.types.TypeId) concreteTypes;
		scope(exit) fp.dynarray.free(concreteTypes);
		fp.dynarray.DynamicArray!long concreteVals;
		scope(exit) fp.dynarray.free(concreteVals);
		fp.dynarray.DynamicArray!bool isTypeFlags;
		scope(exit) fp.dynarray.free(isTypeFlags);
		foreach (i; 0 .. nArgs) {
			immutable isT = creek.types.typeOf(*state.types, pattern).typeCtorArgIsType[i];
			immutable subT = isT
				? substituteTemplateType(state, creek.types.typeOf(*state.types, pattern).typeCtorArgTypes[i], tpNames, tpBindings, depth + 1)
				: creek.types.invalidType;
			immutable argValue = creek.types.typeOf(*state.types, pattern).typeCtorArgVals[i];
			if (!fp.dynarray.pushBack(concreteTypes, subT) || !fp.dynarray.pushBack(concreteVals, argValue) || !fp.dynarray.pushBack(isTypeFlags, isT))
				return creek.types.invalidType;
		}
		immutable cached = findCachedTypeCtor(state, tmplNode, fp.dynarray.slice(concreteTypes), fp.dynarray.slice(concreteVals));
		if (cached != creek.types.invalidType) return cached;
		const ctorName = fp.string.slice(creek.types.typeOf(*state.types, pattern).tagName);
		return instantiateTypeConstructorWithValues(state, ctorName, fp.dynarray.slice(concreteTypes), fp.dynarray.slice(concreteVals), fp.dynarray.slice(isTypeFlags), depth + 1);
	}
	if (kind == creek.types.TypeKind.pointer) {
		immutable inner = substituteTemplateType(state, creek.types.typeOf(*state.types, pattern).inner, tpNames, tpBindings, depth + 1);
		return inner == creek.types.typeOf(*state.types, pattern).inner ? pattern : creek.types.makePointer(*state.types, inner, creek.types.typeOf(*state.types, pattern).pointerQuals, creek.types.typeOf(*state.types, pattern).refKind);
	}
	if (kind == creek.types.TypeKind.array) {
		immutable inner = substituteTemplateType(state, creek.types.typeOf(*state.types, pattern).inner, tpNames, tpBindings, depth + 1);
		immutable mut = creek.types.typeOf(*state.types, pattern).arrayConstElements ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
		return inner == creek.types.typeOf(*state.types, pattern).inner ? pattern : creek.types.makeArray(*state.types, inner, creek.types.typeOf(*state.types, pattern).arraySize, mut);
	}
	if (kind == creek.types.TypeKind.slice) {
		immutable inner = substituteTemplateType(state, creek.types.typeOf(*state.types, pattern).inner, tpNames, tpBindings, depth + 1);
		immutable mut = creek.types.typeOf(*state.types, pattern).arrayConstElements ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
		return inner == creek.types.typeOf(*state.types, pattern).inner ? pattern : creek.types.makeSlice(*state.types, inner, mut);
	}
	if (kind == creek.types.TypeKind.function_) {
		immutable retType = substituteTemplateType(state, creek.types.typeOf(*state.types, pattern).inner, tpNames, tpBindings, depth + 1);
		immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, pattern).parameters);
		fp.dynarray.DynamicArray!(creek.types.TypeId) subParams;
		scope(exit) fp.dynarray.free(subParams);
		foreach (paramIndex; 0 .. paramCount) {
			immutable rawParam = creek.types.typeOf(*state.types, pattern).parameters[paramIndex];
			immutable subParam = substituteTemplateType(state, rawParam, tpNames, tpBindings, depth + 1);
			if (!fp.dynarray.pushBack(subParams, subParam)) return creek.types.invalidType;
		}
		return creek.types.makeFunction(*state.types, retType, fp.dynarray.slice(subParams), creek.types.typeOf(*state.types, pattern).variadic, creek.types.typeOf(*state.types, pattern).fnStage);
	}
	return creek.types.substituteTypeParam(*state.types, pattern, tpNames, tpBindings);
}

// bounded: `state.scopes` length, moving the caller's scopes above `keepCount` aside
private bool stashCallerScopes(ref creek.emit_state.EmitState state, size_t keepCount, ref fp.dynarray.DynamicArray!(creek.emit_state.ScopeFrame) stash) {
	while (fp.dynarray.size(state.scopes) > keepCount) {
		immutable topIndex = fp.dynarray.size(state.scopes) - 1;
		if (!fp.dynarray.pushBack(stash, state.scopes[topIndex]))
			return creek.emit_state.failEmit(state, "out of memory hiding caller scopes from a type constructor");
		state.scopes[topIndex] = creek.emit_state.ScopeFrame.init;
		fp.dynarray.removeAt(state.scopes, topIndex);
	}
	return true;
}

// bounded: `stash` length, putting scopes moved by `stashCallerScopes` back in order
private void restoreCallerScopes(ref creek.emit_state.EmitState state, ref fp.dynarray.DynamicArray!(creek.emit_state.ScopeFrame) stash) {
	while (fp.dynarray.size(stash) > 0) {
		immutable stashTop = fp.dynarray.size(stash) - 1;
		cast(void) fp.dynarray.pushBack(state.scopes, stash[stashTop]);
		stash[stashTop] = creek.emit_state.ScopeFrame.init;
		fp.dynarray.removeAt(stash, stashTop);
	}
}

private creek.types.TypeId instantiateTypeConstructorWithValues(ref creek.emit_state.EmitState state, const(char)[] ctorName, const(creek.types.TypeId)[] evalTypes, const(long)[] evalVals, const(bool)[] evalIsType, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || ctorName.length == 0) return creek.types.invalidType;
	const sym = creek.emit_state.lookupSymbol(state, ctorName);
	if (sym is null || sym.kind != creek.emit_state.SymbolKind.typeConstructor || sym.templateNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	immutable fnDefNode = sym.templateNode;
	immutable cached = findCachedTypeCtor(state, fnDefNode, evalTypes, evalVals);
	if (cached != creek.types.invalidType) return cached;
	immutable tmplCstRoot = sym.templateCstRoot != ecrs.registry.invalidEntity ? sym.templateCstRoot : state.cstRoot;
	immutable callerCstRoot = state.cstRoot;
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarator);
	immutable bodyNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.blockExpression);
	if (declNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity) return creek.types.invalidType;
	fp.dynarray.DynamicArray!TypeCtorParam ctorParams;
	scope(exit) fp.dynarray.free(ctorParams);
	immutable paramList = findParamListInDeclarator(state, declNode, 0);
	if (paramList != ecrs.registry.invalidEntity) {
		state.cstRoot = tmplCstRoot;
		collectTypeCtorParams(state, paramList, ctorParams, depth + 1);
		state.cstRoot = callerCstRoot;
	}
	// The body sees the constructor's own scope, never the caller's: a caller's bound `Fn` must not shadow a body's `constexpr type Fn` parameter.
	immutable definingDepth = creek.emit_state.lookupSymbolScopeDepth(state, ctorName);
	fp.dynarray.DynamicArray!(creek.emit_state.ScopeFrame) callerScopes;
	scope(exit) fp.dynarray.free(callerScopes);
	scope(exit) restoreCallerScopes(state, callerScopes);
	if (!stashCallerScopes(state, definingDepth == fp.pointer.notFound ? 1 : definingDepth + 1, callerScopes))
		return creek.types.invalidType;
	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	immutable savedInType = state.inTypeBody;
	state.inTypeBody = false;
	scope(exit) state.inTypeBody = savedInType;
	if (!bindTypeCtorScope(state, fp.dynarray.slice(ctorParams), evalTypes, evalVals))
		return creek.types.invalidType;
	immutable produced = evalTypeCtorBodyWithProvenance(state, *sym, bodyNode, tmplCstRoot, callerCstRoot, fp.dynarray.slice(ctorParams), evalTypes, evalVals, depth);
	if (produced == creek.types.invalidType) return creek.types.invalidType;
	creek.types.setTypeCtorOrigin(*state.types, produced, fnDefNode, evalTypes, evalVals, evalIsType);
	cast(void) cacheTypeCtorInstance(state, fnDefNode, ctorName, evalTypes, evalVals, produced);
	return produced;
}

private bool buildParameterizedCallArgs(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(ecrs.registry.EntityId)[] argNodes, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs, size_t depth, uint defaultSetIndex = 0, bool deduceLeading = false) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnType);
	immutable paramCount = fp.dynarray.size(fnInfo.parameters);
	immutable leadTypes = deduceLeading ? countLeadingComptimeTypeParams(*state.types, fnType) : 0;
	const defSet = creek.emit_state.getParamDefaultSet(state, defaultSetIndex);
	size_t argCursor = 0;

	foreach (index; 0 .. paramCount) {
		immutable paramType = fnInfo.parameters[index];
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType) continue;
		if (deduceLeading && index < leadTypes) {
			immutable deducedType = index < tpBindings.length ? tpBindings[index] : creek.types.invalidType;
			immutable doirTypeName = creek.emit_state.emitTypeName(state, deducedType);
			if (deducedType == creek.types.invalidType || doirTypeName == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, doirTypeName))
				return creek.emit_state.failEmit(state, "cannot deduce type argument in parameterized call");
			continue;
		}
		ecrs.registry.EntityId argNode = ecrs.registry.invalidEntity;
		immutable savedRoot = state.cstRoot;
		scope(exit) state.cstRoot = savedRoot;
		if (argCursor < argNodes.length) {
			argNode = argNodes[argCursor++];
		} else if (index < defSet.length && defSet[index].hasDefault) {
			argNode = defSet[index].initNode;
			if (defSet[index].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[index].cstRoot;
		} else {
			return creek.emit_state.failEmit(state, "too few arguments in parameterized function call");
		}

		if (stage == creek.types.ParamStage.comptime_ && creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_) {
			immutable concreteType = resolveTypeExpression(state, argNode, depth + 1);
			if (concreteType == creek.types.invalidType)
				return creek.emit_state.failEmit(state, "invalid type argument in parameterized call");
			immutable doirTypeName = creek.emit_state.emitTypeName(state, concreteType);
			if (doirTypeName == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, doirTypeName)) return false;
		} else if (stage == creek.types.ParamStage.comptime_) {
			// `constexpr T sentinel` takes the type bound by an earlier argument.
			immutable valueType = creek.types.substituteTypeParam(*state.types, paramType, tpNames, tpBindings);
			if (creek.types.containsTypeParam(*state.types, valueType))
				return creek.emit_state.failEmit(state, "the type of a `constexpr` parameter must be fixed by another argument");
			immutable ctArgId = emitComptimeScalarArg(state, valueType, argNode, depth + 1);
			if (ctArgId == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, ctArgId)) return false;
		} else {
			immutable targetType = creek.types.substituteTypeParam(*state.types, paramType, tpNames, tpBindings);
			immutable argVal = creek.emit_expr.emitRvalue(state, argNode, depth + 1);
			if (!argVal.valid) return false;
			immutable conv = creek.emit_state.emitConvertValue(state, argVal, targetType);
			if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv)) return false;
		}
	}
	return true;
}

/// Pre-evaluated leading arguments and optional synthetic `comptime char[]` slice for `emitTemplateFunctionCallWithArgs` (`CK-Operator`, `CK-OpDot`).
struct TemplateExtraArgs {
	const(creek.emit_state.EmittedValue)[] preEmitted; /// Pre-evaluated leading runtime arguments (receiver / operands).
	const(creek.types.TypeId)[] preTypes; /// Pre-inferred leading runtime argument types for type inference.
	const(char)[] syntheticComptimeString; /// Optional synthetic `comptime char[]` value (e.g., member name for `operator.`).
	bool hasSyntheticString = false; /// True when `syntheticComptimeString` supplies a `comptime char[]` parameter.
}

// bounded: `creek.emit_state.maxEmitDepth`, specializing and calling a CST-cached `templateFunction` with pre-evaluated or synthetic arguments (`CK-Operator`, `CK-OpDot`)
/// Specializes and invokes `tmplSym` using pre-evaluated runtime arguments, an optional synthetic `comptime char[]` argument, and trailing CST `argNodes`.
///
/// Params:
///   state = Emitter state.
///   tmplSym = `SymbolKind.templateFunction` entry.
///   extra = Pre-evaluated leading arguments and optional synthetic `comptime char[]` value.
///   argNodes = Trailing call argument CST nodes.
///   depth = Recursion depth counter.
///
/// Returns: Emitted call result `EmittedValue`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry sym;
/// TemplateExtraArgs extra;
/// assert(!emitTemplateFunctionCallWithArgs(state, sym, extra, null).valid);
/// ---
creek.emit_state.EmittedValue emitTemplateFunctionCallWithArgs(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, ref const TemplateExtraArgs extra, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	if (tmplSym.isLambdaTemplate) {
		const recvPtr = extra.preEmitted.length > 0 ? &extra.preEmitted[0] : null;
		return creek.emit_lambda.specializeGenericLambdaCall(state, tmplSym.lambdaTemplateIndex, recvPtr, argNodes, depth + 1);
	}
	if (tmplSym.templateNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;

	TemplateCallBinding binding;
	scope(exit) freeTemplateCallBinding(binding);
	if (!bindTemplateCallArgs(state, tmplSym, extra, argNodes, binding, depth + 1))
		return creek.emit_state.EmittedValue.init;

	doir.core.strings.StringId calleeId = doir.core.strings.refused;
	creek.types.TypeId concreteFnType = creek.types.invalidType;
	if (!ensureTemplateSpecialization(state, tmplSym, binding, calleeId, concreteFnType, depth + 1))
		return creek.emit_state.EmittedValue.init;

	return emitConcreteTemplateCall(state, calleeId, concreteFnType, binding);
}

// bounded: `creek.emit_state.maxEmitDepth`, inferring the return type of a `templateFunction` call with pre-inferred types and optional synthetic string (`CK-Operator`, `CK-OpDot`)
/// Infers the concrete return `TypeId` of calling `tmplSym` with `extra` and trailing `argNodes`.
///
/// Params:
///   state = Emitter state.
///   tmplSym = `SymbolKind.templateFunction` entry.
///   extra = Pre-inferred leading argument types and optional synthetic `comptime char[]` value.
///   argNodes = Trailing call argument CST nodes.
///   depth = Recursion depth counter.
///
/// Returns: Deduced concrete return `TypeId`, or `creek.types.invalidType` on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry sym;
/// TemplateExtraArgs extra;
/// assert(inferTemplateFunctionCallWithTypes(state, sym, extra, null) == creek.types.invalidType);
/// ---
creek.types.TypeId inferTemplateFunctionCallWithTypes(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, ref const TemplateExtraArgs extra, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	if (tmplSym.isLambdaTemplate) {
		const extraArgTypes = extra.preTypes.length > 1 ? extra.preTypes[1 .. $] : null;
		return creek.emit_lambda.inferGenericLambdaReturnType(state, tmplSym.lambdaTemplateIndex, extraArgTypes, argNodes, depth + 1);
	}
	if (tmplSym.templateNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	TemplateCallBinding binding;
	scope(exit) freeTemplateCallBinding(binding);
	if (!bindTemplateCallTypesOnly(state, tmplSym, null, false, extra, argNodes, binding, depth + 1))
		return creek.types.invalidType;

	doir.core.strings.StringId unusedCallee = doir.core.strings.refused;
	creek.types.TypeId concreteFnType = creek.types.invalidType;
	if (!ensureTemplateSpecialization(state, tmplSym, binding, unusedCallee, concreteFnType, depth + 1))
		return creek.types.invalidType;

	return creek.types.typeOf(*state.types, concreteFnType).inner;
}

// bounded: `creek.emit_state.maxEmitDepth`, specializing and calling a CST-cached `templateFunction` (`CK-AutoFn`, `comptime char[]`)
/// Specializes (or reuses a memoized concrete instance of) a CST-cached Creek `templateFunction` and emits a call to the concrete DOIR function.
///
/// Params:
///   state = Emitter state.
///   tmplSym = `SymbolKind.templateFunction` entry.
///   ufcsFirstArg = Optional pre-evaluated first runtime argument when invoked via UFCS (`null` for direct calls).
///   argNodes = Call-site argument CST entities.
///   depth = Recursion depth counter.
///
/// Returns: Resulting `EmittedValue` with the concrete specialization's deduced return type, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry sym;
/// assert(!emitTemplateFunctionCall(state, sym, null, null).valid);
/// ---
creek.emit_state.EmittedValue emitTemplateFunctionCall(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, const(creek.emit_state.EmittedValue)* ufcsFirstArg, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	TemplateExtraArgs extra;
	creek.emit_state.EmittedValue[1] singleBuf;
	if (ufcsFirstArg !is null) {
		singleBuf[0] = *ufcsFirstArg;
		extra.preEmitted = singleBuf[];
	}
	return emitTemplateFunctionCallWithArgs(state, tmplSym, extra, argNodes, depth);
}

// bounded: `creek.emit_state.maxEmitDepth`, inferring the deduced return type of a `templateFunction` call (used for `auto` locals)
/// Infers the concrete return `TypeId` of calling `tmplSym` with `callSuffix` by specializing (or hitting the memo cache for) the call's argument types.
///
/// Params:
///   state = Emitter state.
///   tmplSym = `SymbolKind.templateFunction` entry.
///   ufcsReceiverType = Optional UFCS receiver `TypeId` (`null` for direct calls).
///   callSuffix = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///   ufcsAccess = Member access kind (`dot` or `arrow`) for UFCS calls.
///
/// Returns: Deduced concrete return `TypeId`, or `creek.types.invalidType` on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry sym;
/// assert(inferTemplateFunctionCallType(state, sym, null, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId inferTemplateFunctionCallType(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, const(creek.types.TypeId)* ufcsReceiverType, ecrs.registry.EntityId callSuffix, size_t depth = 0, creek.emit_ns.MemberAccessKind ufcsAccess = creek.emit_ns.MemberAccessKind.dot) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || callSuffix == ecrs.registry.invalidEntity)
		return creek.types.invalidType;
	if (tmplSym.isLambdaTemplate) {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) lamArgNodes;
		scope(exit) fp.dynarray.free(lamArgNodes);
		collectSuffixArgNodes(state, callSuffix, lamArgNodes, 0);
		return creek.emit_lambda.inferGenericLambdaReturnType(state, tmplSym.lambdaTemplateIndex, null, fp.dynarray.slice(lamArgNodes), depth + 1);
	}
	if (tmplSym.templateNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectSuffixArgNodes(state, callSuffix, argNodes, 0);

	TemplateCallBinding binding;
	scope(exit) freeTemplateCallBinding(binding);
	const TemplateExtraArgs noExtra;
	if (!bindTemplateCallTypesOnly(state, tmplSym, ufcsReceiverType, ufcsAccess == creek.emit_ns.MemberAccessKind.arrow, noExtra, fp.dynarray.slice(argNodes), binding, depth + 1))
		return creek.types.invalidType;

	doir.core.strings.StringId unusedCallee = doir.core.strings.refused;
	creek.types.TypeId concreteFnType = creek.types.invalidType;
	if (!ensureTemplateSpecialization(state, tmplSym, binding, unusedCallee, concreteFnType, depth + 1))
		return creek.types.invalidType;
	return creek.types.typeOf(*state.types, concreteFnType).inner;
}

private struct BoundComptimeValue {
	fp.string.String name;
	creek.types.TypeId typeId = creek.types.invalidType;
	creek.emit_types.ConstantKind kind = creek.emit_types.ConstantKind.invalid;
	long signedValue = 0;
	double floatValue = 0.0;
	bool isUnsigned = false;
	fp.string.String textValue;
}

private struct TemplateCallBinding {
	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	fp.dynarray.DynamicArray!BoundComptimeValue ctValues;
	fp.dynarray.DynamicArray!(creek.types.TypeId) runtimeParamTypes;
	fp.dynarray.DynamicArray!(fp.string.String) runtimeParamNames;
	fp.dynarray.DynamicArray!bool runtimeParamConsts;
	fp.dynarray.DynamicArray!(creek.emit_state.EmittedValue) runtimeArgs;
	fp.string.String specKey;
}

private void freeTemplateCallBinding(ref TemplateCallBinding binding) {
	fp.dynarray.free(binding.tpNames);
	fp.dynarray.free(binding.tpBindings);
	foreach (ref cv; fp.dynarray.slice(binding.ctValues)) {
		fp.string.free(cv.name);
		fp.string.free(cv.textValue);
	}
	fp.dynarray.free(binding.ctValues);
	fp.dynarray.free(binding.runtimeParamTypes);
	foreach (ref pn; fp.dynarray.slice(binding.runtimeParamNames))
		fp.string.free(pn);
	fp.dynarray.free(binding.runtimeParamNames);
	fp.dynarray.free(binding.runtimeParamConsts);
	fp.dynarray.free(binding.runtimeArgs);
	fp.string.free(binding.specKey);
}

// bounded: `16`, collecting `argument_expression` children inside a call `postfix_suffix`
private void collectSuffixArgNodes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.argumentExpression)
			cast(void) fp.dynarray.pushBack(output, child);
		else if (rule != rules.expression && rule != rules.assignmentExpression)
			collectSuffixArgNodes(state, child, output, depth + 1);
	}
}

private bool extractTemplateParamConsts(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, ref fp.dynarray.DynamicArray!bool constOut) @trusted {
	immutable savedRoot = state.cstRoot;
	immutable savedNs = state.currentNamespace;
	if (tmplSym.templateCstRoot != ecrs.registry.invalidEntity) state.cstRoot = tmplSym.templateCstRoot;
	state.currentNamespace = tmplSym.ownerNamespace;
	scope(exit) {
		state.cstRoot = savedRoot;
		state.currentNamespace = savedNs;
	}
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, tmplSym.templateNode, rules.declarator);
	immutable specNode = creek.emit_types.findDirectChild(state, tmplSym.templateNode, rules.declarationSpecifiers);
	if (declNode == ecrs.registry.invalidEntity || specNode == ecrs.registry.invalidEntity) return false;
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	if (!prebindFunctionTypeParams(state, declNode)) return false;
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode);
	if (!spec.ok) return false;
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType, 0, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok) return false;
	foreach (flag; fp.dynarray.slice(resolved.paramIsConst))
		if (!fp.dynarray.pushBack(constOut, flag)) return false;
	return true;
}

private bool bindOneComptimeArg(ref creek.emit_state.EmitState state, const(char)[] paramName, creek.types.TypeId paramType, ecrs.registry.EntityId argNode, ref TemplateCallBinding binding, size_t depth) @trusted {
	immutable paramKind = creek.types.typeOf(*state.types, paramType).kind;
	if (paramKind == creek.types.TypeKind.type_) {
		immutable resolved = resolveTypeExpression(state, argNode, depth + 1);
		if (resolved == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "invalid type argument in generic/template call");
		return fp.dynarray.pushBack(binding.tpNames, paramName) && fp.dynarray.pushBack(binding.tpBindings, resolved);
	}
	if (paramKind == creek.types.TypeKind.comptimeString) {
		auto folded = creek.emit_types.evaluateConstantExpr(state, argNode, depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind != creek.emit_types.ConstantKind.stringBytes)
			return creek.emit_state.failEmit(state, "argument to `constexpr char[]` parameter must be a compile-time string");
		BoundComptimeValue cv;
		const nCopy = fp.string.clone(paramName);
		const sCopy = fp.string.clone(fp.string.slice(folded.textValue));
		if (nCopy.isNull || sCopy.isNull) {
			if (!nCopy.isNull) { auto owned = cast(fp.string.String) nCopy.get; fp.string.free(owned); }
			if (!sCopy.isNull) { auto owned = cast(fp.string.String) sCopy.get; fp.string.free(owned); }
			return false;
		}
		cv.name = cast(fp.string.String) nCopy.get;
		cv.typeId = paramType;
		cv.kind = creek.emit_types.ConstantKind.stringBytes;
		cv.textValue = cast(fp.string.String) sCopy.get;
		if (!fp.dynarray.pushBack(binding.ctValues, cv)) {
			fp.string.free(cv.name);
			fp.string.free(cv.textValue);
			return false;
		}
		return true;
	}
	immutable isPointerParam = paramKind == creek.types.TypeKind.pointer;
	auto folded = isPointerParam
		? creek.emit_types.evaluateConstantExpr(state, argNode, depth + 1)
		: creek.emit_types.evaluateComptimeOrFold(state, argNode, paramType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (isPointerParam && folded.kind != creek.emit_types.ConstantKind.nullPointer)
		return creek.emit_state.failEmit(state, "argument to a `constexpr` pointer parameter must be `nullptr`");
	if (!isPointerParam && folded.kind != creek.emit_types.ConstantKind.integer && folded.kind != creek.emit_types.ConstantKind.floating)
		return creek.emit_state.failEmit(state, "argument to `constexpr` parameter must be known at compile time");
	BoundComptimeValue cv;
	const nCopy = fp.string.clone(paramName);
	if (nCopy.isNull) return false;
	cv.name = cast(fp.string.String) nCopy.get;
	cv.typeId = paramType;
	cv.kind = folded.kind;
	cv.signedValue = folded.signedValue;
	cv.floatValue = folded.floatValue;
	cv.isUnsigned = folded.isUnsigned;
	if (!fp.dynarray.pushBack(binding.ctValues, cv)) {
		fp.string.free(cv.name);
		return false;
	}
	return true;
}

private bool bindSyntheticComptimeString(const(char)[] paramName, creek.types.TypeId paramType, const(char)[] textValue, ref TemplateCallBinding binding) {
	BoundComptimeValue cv;
	const nCopy = fp.string.clone(paramName);
	const sCopy = fp.string.clone(textValue);
	if (nCopy.isNull || sCopy.isNull) {
		if (!nCopy.isNull) { auto owned = cast(fp.string.String) nCopy.get; fp.string.free(owned); }
		if (!sCopy.isNull) { auto owned = cast(fp.string.String) sCopy.get; fp.string.free(owned); }
		return false;
	}
	cv.name = cast(fp.string.String) nCopy.get;
	cv.typeId = paramType;
	cv.kind = creek.emit_types.ConstantKind.stringBytes;
	cv.textValue = cast(fp.string.String) sCopy.get;
	if (!fp.dynarray.pushBack(binding.ctValues, cv)) {
		fp.string.free(cv.name);
		fp.string.free(cv.textValue);
		return false;
	}
	return true;
}

private bool bindTemplateComptimeParam(ref creek.emit_state.EmitState state, const(char)[] paramName, creek.types.TypeId pattern, size_t paramIndex, const(creek.types.ParamDefaultInfo)[] defSet, ref const TemplateExtraArgs extra, ref bool usedSyntheticStr, const(ecrs.registry.EntityId)[] argNodes, ref size_t argCursor, ref TemplateCallBinding binding, size_t depth, bool emitFailure) @trusted {
	if (extra.hasSyntheticString && !usedSyntheticStr
		&& creek.types.typeOf(*state.types, pattern).kind == creek.types.TypeKind.comptimeString) {
		usedSyntheticStr = true;
		return bindSyntheticComptimeString(paramName, pattern, extra.syntheticComptimeString, binding);
	}
	ecrs.registry.EntityId ctArgNode = ecrs.registry.invalidEntity;
	immutable savedCtRoot = state.cstRoot;
	scope(exit) state.cstRoot = savedCtRoot;
	if (argCursor < argNodes.length) {
		ctArgNode = argNodes[argCursor++];
	} else if (paramIndex < defSet.length && defSet[paramIndex].hasDefault) {
		ctArgNode = defSet[paramIndex].initNode;
		if (defSet[paramIndex].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[paramIndex].cstRoot;
	} else {
		return emitFailure ? creek.emit_state.failEmit(state, "too few arguments calling generic/`constexpr` function") : false;
	}
	creek.types.TypeId paramType = pattern;
	if (creek.types.containsTypeParam(*state.types, pattern)) {
		// A `constexpr T value` parameter takes its type from another argument (`from_errno(constexpr type T, T value, constexpr T failure)`).
		if (!allTypeParamsBound(fp.dynarray.slice(binding.tpBindings)))
			return emitFailure ? creek.emit_state.failEmit(state, "the type of a `constexpr` parameter must be fixed by another argument") : false;
		paramType = substituteTemplateType(state, pattern, fp.dynarray.slice(binding.tpNames), fp.dynarray.slice(binding.tpBindings), depth + 1);
		if (paramType == creek.types.invalidType) return false;
	}
	return bindOneComptimeArg(state, paramName, paramType, ctArgNode, binding, depth);
}

private bool emitTemplateRuntimeArg(ref creek.emit_state.EmitState state, creek.types.TypeId pattern, size_t paramIndex, const(creek.types.ParamDefaultInfo)[] defSet, ref const TemplateExtraArgs extra, ref size_t preCursor, const(ecrs.registry.EntityId)[] argNodes, ref size_t argCursor, bool wantsSlice, size_t depth, ref creek.emit_state.EmittedValue argValOut) @trusted {
	if (preCursor < extra.preEmitted.length) {
		argValOut = extra.preEmitted[preCursor++];
		return true;
	}
	ecrs.registry.EntityId argNode = ecrs.registry.invalidEntity;
	immutable savedArgRoot = state.cstRoot;
	scope(exit) state.cstRoot = savedArgRoot;
	if (argCursor < argNodes.length) {
		argNode = argNodes[argCursor++];
	} else if (paramIndex < defSet.length && defSet[paramIndex].hasDefault) {
		argNode = defSet[paramIndex].initNode;
		if (defSet[paramIndex].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[paramIndex].cstRoot;
	} else {
		return creek.emit_state.failEmit(state, "too few arguments calling generic/`constexpr` function");
	}
	immutable savedExpected = state.expectedTargetType;
	if (!creek.types.containsTypeParam(*state.types, pattern)) state.expectedTargetType = pattern;
	scope(exit) state.expectedTargetType = savedExpected;
	argValOut = wantsSlice ? creek.emit_expr.emitExpression(state, argNode, depth + 1) : creek.emit_expr.emitRvalue(state, argNode, depth + 1);
	return argValOut.valid;
}

private bool bindTemplateCallArgs(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, ref const TemplateExtraArgs extra, const(ecrs.registry.EntityId)[] argNodes, ref TemplateCallBinding binding, size_t depth) @trusted {
	immutable fnTypeId = tmplSym.typeId;
	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).parameters);
	fp.dynarray.DynamicArray!bool paramConsts;
	scope(exit) fp.dynarray.free(paramConsts);
	cast(void) extractTemplateParamConsts(state, tmplSym, paramConsts);

	const defSet = creek.emit_state.getParamDefaultSet(state, tmplSym.defaultSetIndex);
	immutable leadTypes = countLeadingComptimeTypeParams(*state.types, fnTypeId);
	immutable firstArgNode = argNodes.length > 0 ? argNodes[0] : ecrs.registry.invalidEntity;
	immutable synthMode = extra.hasSyntheticString ? SyntheticArgMode.comptimeString : SyntheticArgMode.none;
	immutable deduceLeading = leadTypes > 0 && shouldDeduceLeadingTypeParams(state, fnTypeId, extra.preEmitted.length + argNodes.length, firstArgNode, tmplSym.defaultSetIndex, synthMode);
	immutable explicitBoundCount = deduceLeading ? 0 : leadTypes;
	size_t argCursor = 0;
	size_t preCursor = 0;
	bool usedSyntheticStr = false;
	foreach (index; 0 .. paramCount) {
		immutable stage = index < fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).paramStages)
			? creek.types.typeOf(*state.types, fnTypeId).paramStages[index]
			: creek.types.ParamStage.runtime_;
		immutable pattern = creek.types.typeOf(*state.types, fnTypeId).parameters[index];
		const pName = index < fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).paramNames)
			? fp.string.slice(creek.types.typeOf(*state.types, fnTypeId).paramNames[index])
			: "";
		if (stage == creek.types.ParamStage.deducedType || (deduceLeading && index < leadTypes)) {
			if (!fp.dynarray.pushBack(binding.tpNames, pName) || !fp.dynarray.pushBack(binding.tpBindings, creek.types.invalidType))
				return false;
			continue;
		}
		if (stage == creek.types.ParamStage.comptime_) {
			if (!bindTemplateComptimeParam(state, pName, pattern, index, defSet, extra, usedSyntheticStr, argNodes, argCursor, binding, depth, true))
				return false;
			continue;
		}
		immutable wantsSlice = creek.types.typeOf(*state.types, pattern).kind == creek.types.TypeKind.slice;
		creek.emit_state.EmittedValue argVal;
		if (!emitTemplateRuntimeArg(state, pattern, index, defSet, extra, preCursor, argNodes, argCursor, wantsSlice, depth, argVal))
			return false;
		creek.types.TypeId actualType = wantsSlice ? argVal.typeId : creek.emit_types.decayType(*state.types, argVal.typeId);
		if (wantsSlice)
			actualType = coerceSliceMatchActualType(state, argVal.typeId, argVal.vlaCountName != doir.core.strings.unnamed, argVal.isStringLiteral);
		if (creek.types.containsTypeParam(*state.types, pattern)
			&& !matchPatternType(*state.types, pattern, actualType, fp.dynarray.slice(binding.tpNames), fp.dynarray.slice(binding.tpBindings), 0, explicitBoundCount))
			return creek.emit_state.failEmit(state, "argument type does not match generic parameter pattern");
		immutable concreteParamType = substituteTemplateType(state, pattern, fp.dynarray.slice(binding.tpNames), fp.dynarray.slice(binding.tpBindings), depth + 1);
		immutable isConst = index < fp.dynarray.size(paramConsts) && paramConsts[index];
		const pnCopy = fp.string.clone(pName);
		if (pnCopy.isNull || !fp.dynarray.pushBack(binding.runtimeParamTypes, concreteParamType)
			|| !fp.dynarray.pushBack(binding.runtimeParamConsts, isConst)
			|| !fp.dynarray.pushBack(binding.runtimeArgs, argVal)
			|| !fp.dynarray.pushBack(binding.runtimeParamNames, cast(fp.string.String) pnCopy.get)) {
			if (!pnCopy.isNull) { auto owned = cast(fp.string.String) pnCopy.get; fp.string.free(owned); }
			return false;
		}
	}
	if (argCursor != argNodes.length)
		return creek.emit_state.failEmit(state, "wrong number of arguments calling generic/`constexpr` function");
	if (!allTypeParamsBound(fp.dynarray.slice(binding.tpBindings)))
		return creek.emit_state.failEmit(state, "cannot deduce `constexpr type` parameter from call arguments");
	return buildTemplateSpecKey(binding);
}

private creek.types.TypeId inferTemplateArgActualType(ref creek.emit_state.EmitState state, creek.types.TypeId pattern, const(creek.types.TypeId)* ufcsReceiverType, bool ufcsIsArrow, ref bool usedUfcs, ref const TemplateExtraArgs extra, ref size_t preCursor, const(ecrs.registry.EntityId)[] argNodes, ref size_t argCursor, size_t depth) @trusted {
	immutable wantsSliceType = creek.types.typeOf(*state.types, pattern).kind == creek.types.TypeKind.slice;
	if (ufcsReceiverType !is null && !usedUfcs) {
		usedUfcs = true;
		immutable wantsPtr = creek.types.typeOf(*state.types, pattern).kind == creek.types.TypeKind.pointer;
		immutable recvIsPtr = creek.types.typeOf(*state.types, *ufcsReceiverType).kind == creek.types.TypeKind.pointer;
		if (!ufcsIsArrow && wantsPtr && !recvIsPtr)
			return creek.types.makePointer(*state.types, *ufcsReceiverType, creek.types.typeOf(*state.types, pattern).pointerQuals);
		return wantsSliceType ? *ufcsReceiverType : creek.emit_types.decayType(*state.types, *ufcsReceiverType);
	}
	if (preCursor < extra.preTypes.length) {
		immutable preT = extra.preTypes[preCursor++];
		return wantsSliceType ? preT : creek.emit_types.decayType(*state.types, preT);
	}
	if (argCursor >= argNodes.length) return creek.types.invalidType;
	immutable argNode = argNodes[argCursor++];
	immutable inferred = creek.emit_types.inferExpressionType(state, argNode, depth + 1);
	if (!wantsSliceType) return creek.emit_types.decayType(*state.types, inferred);
	const rawText = creek.emit_types.cstTrimmedText(state, argNode);
	const vlaSym = rawText.length > 0 ? creek.emit_state.lookupSymbol(state, rawText) : null;
	return coerceSliceMatchActualType(state, inferred, vlaSym !is null && vlaSym.isVla, rawText.length > 0 && rawText[0] == '"');
}

private bool bindTemplateCallTypesOnly(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, const(creek.types.TypeId)* ufcsReceiverType, bool ufcsIsArrow, ref const TemplateExtraArgs extra, const(ecrs.registry.EntityId)[] argNodes, ref TemplateCallBinding binding, size_t depth) @trusted {
	immutable fnTypeId = tmplSym.typeId;
	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).parameters);
	fp.dynarray.DynamicArray!bool paramConsts;
	scope(exit) fp.dynarray.free(paramConsts);
	cast(void) extractTemplateParamConsts(state, tmplSym, paramConsts);

	const defSet = creek.emit_state.getParamDefaultSet(state, tmplSym.defaultSetIndex);
	immutable leadTypes = countLeadingComptimeTypeParams(*state.types, fnTypeId);
	immutable provided = (ufcsReceiverType !is null ? 1 : 0) + extra.preTypes.length + argNodes.length;
	immutable firstArgNode = argNodes.length > 0 ? argNodes[0] : ecrs.registry.invalidEntity;
	immutable synthMode = extra.hasSyntheticString ? SyntheticArgMode.comptimeString : SyntheticArgMode.none;
	immutable deduceLeading = leadTypes > 0 && shouldDeduceLeadingTypeParams(state, fnTypeId, provided, firstArgNode, tmplSym.defaultSetIndex, synthMode);
	immutable explicitBoundCount = deduceLeading ? 0 : leadTypes;
	size_t argCursor = 0;
	size_t preCursor = 0;
	bool usedUfcs = false;
	bool usedSyntheticStr = false;
	foreach (index; 0 .. paramCount) {
		immutable stage = index < fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).paramStages)
			? creek.types.typeOf(*state.types, fnTypeId).paramStages[index]
			: creek.types.ParamStage.runtime_;
		immutable pattern = creek.types.typeOf(*state.types, fnTypeId).parameters[index];
		const pName = index < fp.dynarray.size(creek.types.typeOf(*state.types, fnTypeId).paramNames)
			? fp.string.slice(creek.types.typeOf(*state.types, fnTypeId).paramNames[index])
			: "";
		if (stage == creek.types.ParamStage.deducedType || (deduceLeading && index < leadTypes)) {
			if (!fp.dynarray.pushBack(binding.tpNames, pName) || !fp.dynarray.pushBack(binding.tpBindings, creek.types.invalidType))
				return false;
			continue;
		}
		if (stage == creek.types.ParamStage.comptime_) {
			if (!bindTemplateComptimeParam(state, pName, pattern, index, defSet, extra, usedSyntheticStr, argNodes, argCursor, binding, depth, false))
				return false;
			continue;
		}
		creek.types.TypeId actualType = creek.types.invalidType;
		if ((ufcsReceiverType !is null && !usedUfcs) || preCursor < extra.preTypes.length || argCursor < argNodes.length) {
			actualType = inferTemplateArgActualType(state, pattern, ufcsReceiverType, ufcsIsArrow, usedUfcs, extra, preCursor, argNodes, argCursor, depth);
		} else if (index < defSet.length && defSet[index].hasDefault) {
			immutable savedDefRoot = state.cstRoot;
			if (defSet[index].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[index].cstRoot;
			scope(exit) state.cstRoot = savedDefRoot;
			actualType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, defSet[index].initNode, depth + 1));
		}
		if (actualType == creek.types.invalidType) return false;
		if (creek.types.containsTypeParam(*state.types, pattern)
			&& !matchPatternType(*state.types, pattern, actualType, fp.dynarray.slice(binding.tpNames), fp.dynarray.slice(binding.tpBindings), 0, explicitBoundCount))
			return false;
		immutable concreteParamType = substituteTemplateType(state, pattern, fp.dynarray.slice(binding.tpNames), fp.dynarray.slice(binding.tpBindings), depth + 1);
		immutable isConst = index < fp.dynarray.size(paramConsts) && paramConsts[index];
		const pnCopy = fp.string.clone(pName);
		if (pnCopy.isNull || !fp.dynarray.pushBack(binding.runtimeParamTypes, concreteParamType)
			|| !fp.dynarray.pushBack(binding.runtimeParamConsts, isConst)
			|| !fp.dynarray.pushBack(binding.runtimeParamNames, cast(fp.string.String) pnCopy.get)) {
			if (!pnCopy.isNull) { auto owned = cast(fp.string.String) pnCopy.get; fp.string.free(owned); }
			return false;
		}
	}
	if (argCursor != argNodes.length || !allTypeParamsBound(fp.dynarray.slice(binding.tpBindings))) return false;
	return buildTemplateSpecKey(binding);
}

private creek.types.TypeId coerceSliceMatchActualType(ref creek.emit_state.EmitState state, creek.types.TypeId rawType, bool isVla, bool isStringLit) {
	if (rawType == creek.types.invalidType) return rawType;
	if (isStringLit)
		return creek.types.makeSlice(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_), creek.types.ArrayElementMutability.constant_);
	if (isVla && creek.types.typeOf(*state.types, rawType).kind == creek.types.TypeKind.pointer) {
		const ptrInfo = creek.types.typeOf(*state.types, rawType);
		immutable elemMut = (cast(ubyte) ptrInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0
			? creek.types.ArrayElementMutability.constant_
			: creek.types.ArrayElementMutability.mutable_;
		return creek.types.makeSlice(*state.types, ptrInfo.inner, elemMut);
	}
	return rawType;
}

private bool buildTemplateSpecKey(ref TemplateCallBinding binding) @trusted {
	foreach (boundType; fp.dynarray.slice(binding.tpBindings)) {
		if (!fp.string.concatenate(binding.specKey, "t") || !fp.string.numbers.appendUnsigned(binding.specKey, cast(ulong) boundType)
			|| !fp.string.concatenate(binding.specKey, ";"))
			return false;
	}
	foreach (ref cv; fp.dynarray.slice(binding.ctValues)) {
		if (cv.kind == creek.emit_types.ConstantKind.stringBytes) {
			const strSlice = fp.string.slice(cv.textValue);
			if (!fp.string.concatenate(binding.specKey, "s") || !fp.string.numbers.appendUnsigned(binding.specKey, strSlice.length)
				|| !fp.string.concatenate(binding.specKey, ":") || !fp.string.concatenate(binding.specKey, strSlice)
				|| !fp.string.concatenate(binding.specKey, ";"))
				return false;
		} else if (cv.kind == creek.emit_types.ConstantKind.floating) {
			immutable bits = *cast(const(ulong)*) &cv.floatValue;
			if (!fp.string.concatenate(binding.specKey, "f") || !fp.string.numbers.appendUnsigned(binding.specKey, bits)
				|| !fp.string.concatenate(binding.specKey, ";"))
				return false;
		} else {
			if (!fp.string.concatenate(binding.specKey, "i") || !fp.string.numbers.appendUnsigned(binding.specKey, cast(ulong) cv.signedValue)
				|| !fp.string.concatenate(binding.specKey, ";"))
				return false;
		}
	}
	foreach (rtType; fp.dynarray.slice(binding.runtimeParamTypes)) {
		if (!fp.string.concatenate(binding.specKey, "r") || !fp.string.numbers.appendUnsigned(binding.specKey, cast(ulong) rtType)
			|| !fp.string.concatenate(binding.specKey, ";"))
			return false;
	}
	return true;
}

private bool ensureTemplateSpecialization(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, ref const TemplateCallBinding binding, ref doir.core.strings.StringId calleeIdOut, ref creek.types.TypeId concreteFnTypeOut, size_t depth) @trusted {
	const keySlice = fp.string.slice(binding.specKey);
	foreach (ref inst; fp.dynarray.slice(state.templateFnInstances)) {
		if (inst.templateNode == tmplSym.templateNode && fp.string.slice(inst.specKey) == keySlice) {
			calleeIdOut = doir.core.strings.intern(*state.strings, fp.string.slice(inst.doirName));
			concreteFnTypeOut = inst.concreteFnType;
			return calleeIdOut != doir.core.strings.refused;
		}
	}
	return instantiateTemplateSpecialization(state, tmplSym, binding, calleeIdOut, concreteFnTypeOut, depth);
}

private bool bindSpecializationComptimeScope(ref creek.emit_state.EmitState state, ref const TemplateCallBinding binding) {
	const tpNames = fp.dynarray.slice(binding.tpNames);
	const tpBindings = fp.dynarray.slice(binding.tpBindings);
	foreach (index; 0 .. tpNames.length) {
		if (tpNames[index].length == 0 || tpBindings[index] == creek.types.invalidType) continue;
		if (!creek.emit_state.registerTypedef(state, tpNames[index], tpBindings[index])) return false;
		if (!registerComptimeTypeSymbol(state, tpNames[index], tpBindings[index])) return false;
	}
	foreach (ref cv; fp.dynarray.slice(binding.ctValues)) {
		creek.emit_state.SymbolEntry entry;
		const nCopy = fp.string.clone(fp.string.slice(cv.name));
		if (nCopy.isNull) return false;
		entry.name = cast(fp.string.String) nCopy.get;
		entry.typeId = cv.typeId;
		entry.kind = creek.emit_state.SymbolKind.comptimeConstant;
		entry.hasConstexprValue = true;
		entry.doirMaterialized = true;
		if (cv.kind == creek.emit_types.ConstantKind.stringBytes) {
			const sCopy = fp.string.clone(fp.string.slice(cv.textValue));
			if (sCopy.isNull) { fp.string.free(entry.name); return false; }
			entry.comptimeStringVal = cast(fp.string.String) sCopy.get;
			entry.hasStringConstant = true;
		} else if (cv.kind == creek.emit_types.ConstantKind.floating) {
			entry.hasFloatConstant = true;
			entry.floatConstantValue = cv.floatValue;
		} else {
			entry.constantValue = cv.signedValue;
			entry.isUnsignedConstant = cv.isUnsigned;
		}
		if (creek.emit_state.registerSymbol(state, entry) is null) return false;
	}
	return true;
}

private bool emitAndCacheSpecializationBlock(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, ref const TemplateCallBinding binding, ecrs.registry.EntityId bodyNode, ref doir.core.strings.StringId calleeIdOut, ref creek.types.TypeId concreteFnTypeOut) @trusted {
	immutable origVariadic = creek.types.typeOf(*state.types, tmplSym.typeId).variadic;
	immutable origStage = creek.types.typeOf(*state.types, tmplSym.typeId).fnStage;
	immutable origInner = creek.types.typeOf(*state.types, tmplSym.typeId).inner;
	immutable finalRet = substituteTemplateType(state, origInner, fp.dynarray.slice(binding.tpNames), fp.dynarray.slice(binding.tpBindings), 0);
	immutable savedFnInst = state.currentFnInstanceId;
	state.currentFnInstanceId = state.nextFnInstanceId++;
	scope(exit) state.currentFnInstanceId = savedFnInst;
	immutable concreteFnType = creek.types.withFunctionStage(*state.types, creek.types.makeFunction(*state.types, finalRet, fp.dynarray.slice(binding.runtimeParamTypes), origVariadic), origStage);
	immutable fnDoirType = creek.types.ensureDoirType(*state.types, concreteFnType, state.typesBlock, *state.strings);
	if (fnDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting specialized function type");

	immutable specFnId = creek.emit_state.freshName(state, "_ck_spec_");
	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, specFnId, fnDoirType);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting specialized function block");

	const keyCopy = fp.string.clone(fp.string.slice(binding.specKey));
	const doirCopy = fp.string.clone(doir.core.strings.text(*state.strings, specFnId));
	if (keyCopy.isNull || doirCopy.isNull || !fp.dynarray.pushBack(state.templateFnInstances, creek.emit_state.TemplateFnInstance(tmplSym.templateNode, cast(fp.string.String) keyCopy.get, cast(fp.string.String) doirCopy.get, concreteFnType))) {
		if (!keyCopy.isNull) { auto owned = cast(fp.string.String) keyCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory caching template specialization");
	}
	state.activeFunctionEntity = fnBlock.block;
	if (!creek.emit_stmt.emitSpecializedFunctionBody(state, fnBlock, concreteFnType, fp.dynarray.slice(binding.runtimeParamNames), fp.dynarray.slice(binding.runtimeParamConsts), bodyNode))
		return false;

	calleeIdOut = specFnId;
	concreteFnTypeOut = concreteFnType;
	return true;
}

private struct TemplateIsolationGuard {
	fp.dynarray.DynamicArray!(creek.emit_state.ScopeFrame) callerScopes;
	fp.dynarray.DynamicArray!(creek.emit_state.LoopTargets) callerLoops;
	fp.dynarray.DynamicArray!(creek.emit_state.SwitchFrame) callerSwitches;
	ecrs.registry.EntityId savedRoot = ecrs.registry.invalidEntity;
	size_t savedNs = 0;
	bool savedInFn = false;
	ecrs.registry.EntityId savedBlock = ecrs.registry.invalidEntity;
	bool savedTerm = false;
	ecrs.registry.EntityId savedFnEnt = ecrs.registry.invalidEntity;
	uint savedActiveDeferId = 0;
	bool savedInDeferBody = false;
	bool savedInLambda = false;
	size_t savedLambdaFloor = 0;
	creek.types.TypeId savedExpectedTarget = creek.types.invalidType;
	bool savedAllowDiverging = false;
	bool savedDiscarding = false;
	bool scopesIsolated = false;
}

private bool enterTemplateIsolation(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, ref TemplateIsolationGuard guard) {
	guard.savedRoot = state.cstRoot;
	guard.savedNs = state.currentNamespace;
	guard.savedInFn = state.inFunction;
	guard.savedBlock = state.activeBlock.block;
	guard.savedTerm = state.blockTerminated;
	guard.savedFnEnt = state.activeFunctionEntity;
	guard.savedActiveDeferId = state.activeDeferId;
	guard.savedInDeferBody = state.inDeferBody;
	guard.savedInLambda = state.inLambda;
	guard.savedLambdaFloor = state.lambdaScopeFloor;
	guard.savedExpectedTarget = state.expectedTargetType;
	guard.savedAllowDiverging = state.allowDivergingOr;
	guard.savedDiscarding = state.discardingExprValue;
	if (fp.dynarray.size(state.scopes) > 1) {
		guard.callerScopes = state.scopes;
		state.scopes = typeof(state.scopes).init;
		if (!fp.dynarray.pushBack(state.scopes, guard.callerScopes[0])) {
			state.scopes = guard.callerScopes;
			guard.callerScopes = typeof(guard.callerScopes).init;
			return creek.emit_state.failEmit(state, "out of memory isolating template scope");
		}
		guard.callerScopes[0] = creek.emit_state.ScopeFrame.init;
		guard.scopesIsolated = true;
	}
	guard.callerLoops = state.loopStack;
	state.loopStack = typeof(state.loopStack).init;
	guard.callerSwitches = state.switchStack;
	state.switchStack = typeof(state.switchStack).init;
	if (tmplSym.templateCstRoot != ecrs.registry.invalidEntity) state.cstRoot = tmplSym.templateCstRoot;
	state.currentNamespace = tmplSym.ownerNamespace;
	state.inFunction = false;
	state.activeDeferId = 0;
	state.inDeferBody = false;
	state.inLambda = false;
	state.lambdaScopeFloor = 0;
	state.expectedTargetType = creek.types.invalidType;
	state.allowDivergingOr = false;
	state.discardingExprValue = false;
	return true;
}

private void leaveTemplateIsolation(ref creek.emit_state.EmitState state, ref TemplateIsolationGuard guard) {
	if (guard.scopesIsolated) {
		while (fp.dynarray.size(state.scopes) > 1)
			creek.emit_state.popScope(state);
		guard.callerScopes[0] = state.scopes[0];
		state.scopes[0] = creek.emit_state.ScopeFrame.init;
		fp.dynarray.free(state.scopes);
		state.scopes = guard.callerScopes;
	}
	fp.dynarray.free(state.loopStack);
	state.loopStack = guard.callerLoops;
	fp.dynarray.free(state.switchStack);
	state.switchStack = guard.callerSwitches;
	state.cstRoot = guard.savedRoot;
	state.currentNamespace = guard.savedNs;
	state.inFunction = guard.savedInFn;
	state.activeBlock.block = guard.savedBlock;
	state.blockTerminated = guard.savedTerm;
	state.activeFunctionEntity = guard.savedFnEnt;
	state.activeDeferId = guard.savedActiveDeferId;
	state.inDeferBody = guard.savedInDeferBody;
	state.inLambda = guard.savedInLambda;
	state.lambdaScopeFloor = guard.savedLambdaFloor;
	state.expectedTargetType = guard.savedExpectedTarget;
	state.allowDivergingOr = guard.savedAllowDiverging;
	state.discardingExprValue = guard.savedDiscarding;
}

private bool instantiateTemplateSpecialization(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry tmplSym, ref const TemplateCallBinding binding, ref doir.core.strings.StringId calleeIdOut, ref creek.types.TypeId concreteFnTypeOut, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "generic/template instantiation depth exceeded");

	TemplateIsolationGuard guard;
	if (!enterTemplateIsolation(state, tmplSym, guard)) return false;
	scope(exit) leaveTemplateIsolation(state, guard);

	immutable bodyNode = creek.emit_types.findDirectChild(state, tmplSym.templateNode, state.grammar.rules.blockExpression);
	if (bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed template function body");

	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);
	if (!bindSpecializationComptimeScope(state, binding)) return false;
	return emitAndCacheSpecializationBlock(state, tmplSym, binding, bodyNode, calleeIdOut, concreteFnTypeOut);
}

private creek.emit_state.EmittedValue emitConcreteTemplateCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeId, creek.types.TypeId concreteFnType, ref const TemplateCallBinding binding) {
	immutable dtorMark = fp.dynarray.size(state.pendingCallDtors);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	const paramTypes = fp.dynarray.slice(binding.runtimeParamTypes);
	const argVals = fp.dynarray.slice(binding.runtimeArgs);
	foreach (index; 0 .. argVals.length) {
		immutable targetType = index < paramTypes.length ? paramTypes[index] : argVals[index].typeId;
		immutable conv = creek.emit_lambda.convertArgPreservingFnRef(state, argVals[index], targetType, ecrs.registry.invalidEntity, creek.emit_lambda.ArgConvertContext.callArg);
		if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv))
			return creek.emit_state.EmittedValue.init;
	}
	immutable retType = creek.types.typeOf(*state.types, concreteFnType).inner;
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_spec_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!creek.emit_cxx.flushPendingNonTrivialDtors(state, dtorMark))
		return creek.emit_state.EmittedValue.init;
	doir.core.strings.StringId finalRes = resName;
	if (!isVoid && fp.dynarray.size(callArgs) == 0 && !state.inComptimeExpr && !state.emitPureComptime
		&& creek.types.typeOf(*state.types, concreteFnType).fnStage == creek.types.FunctionStage.dual) {
		finalRes = creek.emit_state.emitUnaryCall(state, retDoir, "std.comptime_to_runtime", resName);
		if (finalRes == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	}
	return creek.emit_state.EmittedValue(finalRes, retType, false, isVoid, true);
}

private doir.core.strings.StringId emitComptimeScalarArg(ref creek.emit_state.EmitState state, creek.types.TypeId paramType, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	auto folded = creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.pointer
		? creek.emit_types.evaluateConstantExpr(state, argNode, depth + 1)
		: creek.emit_types.evaluateComptimeOrFold(state, argNode, paramType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	immutable kind = creek.types.typeOf(*state.types, paramType).kind;
	if (folded.kind == creek.emit_types.ConstantKind.invalid && kind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "argument to `constexpr` parameter must be known at compile time");
		return doir.core.strings.refused;
	}
	if ((kind == creek.types.TypeKind.pointer) != (folded.kind == creek.emit_types.ConstantKind.nullPointer)) {
		cast(void) creek.emit_state.failEmit(state, kind == creek.types.TypeKind.pointer
			? "argument to a `constexpr` pointer parameter must be `nullptr`"
			: "argument to `constexpr` parameter must be known at compile time");
		return doir.core.strings.refused;
	}
	immutable ctTypeId = creek.types.ensureDoirType(*state.types, paramType, state.typesBlock, *state.strings);
	if (ctTypeId == doir.core.strings.refused) return doir.core.strings.refused;
	immutable argName = creek.emit_state.freshName(state, "_ct_arg_");
	if (kind == creek.types.TypeKind.pointer) {
		immutable doir.core.strings.StringId[0] noArguments;
		if (doir.core.builders.pushCall(state.activeBlock, argName, ctTypeId, doir.core.strings.intern(*state.strings, "std.pointers.null"), noArguments[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return argName;
	}
	doir.core.components.ast.ConstantVal astVal;
	if (folded.kind == creek.emit_types.ConstantKind.floating) {
		astVal = doir.core.components.ast.floatConstant(folded.floatValue);
	} else {
		immutable isNeg = creek.types.isSignedKind(kind) && !folded.isUnsigned && folded.signedValue < 0;
		immutable magnitude = isNeg ? (0UL - cast(ulong) folded.signedValue) : cast(ulong) folded.signedValue;
		astVal = isNeg
			? doir.core.components.ast.negativeIntegerConstant(magnitude)
			: doir.core.components.ast.integerConstant(magnitude);
	}
	if (doir.core.builders.pushConstant(state.activeBlock, argName, ctTypeId, astVal) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return argName;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Type expressions and `comptime type` constructors instantiate and memoize canonical record types.
	static import creek.syntax.grammar;
	static import ecrs.context;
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

	auto parsed = creek.syntax.grammar.parseInto(grammar, store, "type(int *)", creek.syntax.grammar.GrammarEntry.standaloneExpression);
	assert(parsed.ok, "type(int *) parses");
	state.cstRoot = parsed.root;
	immutable ptrType = resolveTypeExpression(state, parsed.root);
	assert(ptrType == creek.types.makePointer(types, creek.types.builtinType(types, creek.types.TypeKind.int_)), "type(int *) resolves to int*");
}
