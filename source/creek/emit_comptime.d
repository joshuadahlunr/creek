/// Creek `comptime` lowering, `comptime if`/`for`/`while` splicing (`CK-Splice`), first-class `type` expressions, `comptime type` constructors (`TF-Local`), and DOIR-specialized parameterized functions (`C-Specialize`, `D-Deduce`).
module creek.emit_comptime;

static import creek.comptime_eval;
static import creek.driver;
static import creek.emit_expr;
static import creek.emit_ns;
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

	if (rule == rules.typeName) return creek.emit_types.resolveTypeName(state, node, depth + 1);
	if (rule == rules.concreteTypeName) return resolveConcreteTypeNameNode(state, node, depth + 1);
	if (rule == rules.typedefOrTypeCall) return resolveTypeCallNode(state, node, depth + 1);
	if (rule == rules.structOrUnionSpecifier || rule == rules.structOrUnionDefinition)
		return creek.emit_types.resolveRecordSpecifier(state, node, depth + 1);
	if (rule == rules.enumSpecifier || rule == rules.enumDefinition)
		return creek.emit_types.resolveEnumSpecifier(state, node, depth + 1);
	if (rule == rules.typeExpression || rule == rules.typeArgument || rule == rules.typeCallArgument || rule == rules.argumentExpression) {
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable resolved = resolveTypeExpression(state, child, depth + 1);
			if (resolved != creek.types.invalidType) return resolved;
		}
		return creek.types.invalidType;
	}
	if (rule == rules.ifExpression) return evalTypeIfExpr(state, node, depth + 1);
	if (rule == rules.blockExpression) return evalTypeBlock(state, node, depth + 1);
	if (rule == rules.postfixExpression) return resolvePostfixTypeExpr(state, node, depth + 1);
	if (rule == rules.qualifiedIdentifier) return lookupTypeByName(state, creek.emit_types.extractIdentifierText(state, node));

	const kids = parse.cst.childrenOf(*state.store, node);
	if (kids.length == 1) return resolveTypeExpression(state, kids[0], depth + 1);
	return creek.types.invalidType;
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
	if (!fp.string.contains(creek.emit_types.cstTrimmedText(state, node), "("))
		return lookupTypeByName(state, ctorName);
	return instantiateTypeConstructor(state, ctorName, fp.dynarray.slice(argNodes), depth + 1);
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
	const sym = creek.emit_state.lookupSymbol(state, ctorName);
	if (sym is null || sym.kind != creek.emit_state.SymbolKind.typeConstructor || sym.templateNode == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "unknown `comptime type` constructor");
		return creek.types.invalidType;
	}
	immutable fnDefNode = sym.templateNode;
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarator);
	immutable bodyNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.blockExpression);
	if (declNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	fp.dynarray.DynamicArray!TypeCtorParam ctorParams;
	scope(exit) fp.dynarray.free(ctorParams);
	immutable paramList = findParamListInDeclarator(state, declNode, 0);
	if (paramList != ecrs.registry.invalidEntity)
		collectTypeCtorParams(state, paramList, ctorParams, depth + 1);
	if (argNodes.length != fp.dynarray.size(ctorParams)) {
		cast(void) creek.emit_state.failEmit(state, "argument count mismatch calling `comptime type` constructor");
		return creek.types.invalidType;
	}

	fp.dynarray.DynamicArray!(creek.types.TypeId) evalTypes;
	scope(exit) fp.dynarray.free(evalTypes);
	fp.dynarray.DynamicArray!long evalVals;
	scope(exit) fp.dynarray.free(evalVals);
	if (!evalTypeCtorArgs(state, fp.dynarray.slice(ctorParams), argNodes, evalTypes, evalVals, depth + 1))
		return creek.types.invalidType;

	immutable cached = findCachedTypeCtor(state, ctorName, fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals));
	if (cached != creek.types.invalidType) return cached;

	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	if (!bindTypeCtorScope(state, fp.dynarray.slice(ctorParams), fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals)))
		return creek.types.invalidType;

	immutable savedNs = state.currentNamespace;
	state.currentNamespace = sym.ownerNamespace;
	scope(exit) state.currentNamespace = savedNs;
	immutable produced = evalTypeBlock(state, bodyNode, depth + 1);
	if (produced == creek.types.invalidType) return creek.types.invalidType;
	cast(void) cacheTypeCtorInstance(state, ctorName, fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals), produced);
	return produced;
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
	immutable bodyNode = creek.emit_types.findDirectChild(state, ctorSym.templateNode, rules.blockExpression);
	if (declNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.types.invalidType;

	fp.dynarray.DynamicArray!TypeCtorParam ctorParams;
	scope(exit) fp.dynarray.free(ctorParams);
	immutable paramList = findParamListInDeclarator(state, declNode, 0);
	if (paramList != ecrs.registry.invalidEntity)
		collectTypeCtorParams(state, paramList, ctorParams, depth + 1);
	if (fp.dynarray.size(ctorParams) == 0 || !ctorParams[0].isTypeParam) {
		cast(void) creek.emit_state.failEmit(state, "type-use attribute transformer must take `comptime type` as its first parameter");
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
	if (!fp.dynarray.pushBack(evalTypes, baseType) || !fp.dynarray.pushBack(evalVals, 0L))
		return creek.types.invalidType;
	if (extraArgNodes.length > 0) {
		immutable savedRoot = state.cstRoot;
		if (argCstRoot != ecrs.registry.invalidEntity) state.cstRoot = argCstRoot;
		immutable argsOk = evalTypeCtorArgs(state, fp.dynarray.slice(ctorParams)[1 .. $], extraArgNodes, evalTypes, evalVals, depth + 1);
		state.cstRoot = savedRoot;
		if (!argsOk) return creek.types.invalidType;
	}

	if (!creek.emit_state.pushScope(state)) return creek.types.invalidType;
	scope(exit) creek.emit_state.popScope(state);
	if (!bindTypeCtorScope(state, fp.dynarray.slice(ctorParams), fp.dynarray.slice(evalTypes), fp.dynarray.slice(evalVals)))
		return creek.types.invalidType;

	immutable savedNs = state.currentNamespace;
	state.currentNamespace = ctorSym.ownerNamespace;
	scope(exit) state.currentNamespace = savedNs;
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
bool emitComptimeMemberItem(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, creek.types.RecordKind recordKind, ecrs.registry.EntityId node, ref creek.emit_types.BitfieldPackState packState, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenBranch = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseBranch = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.comptimeMemberBlock || rule == rules.comptimeMemberItem) {
			if (thenBranch == ecrs.registry.invalidEntity) thenBranch = child;
			else elseBranch = child;
		}
	}
	auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(condVal);
	if (condVal.kind != creek.emit_types.ConstantKind.integer)
		return creek.emit_state.failEmit(state, "`comptime if` condition in struct/union must be a compile-time constant");

	immutable chosen = condVal.signedValue != 0 ? thenBranch : elseBranch;
	if (chosen == ecrs.registry.invalidEntity) return true;
	if (parse.cst.syntaxNodeOf(*state.store, chosen).ruleId == rules.comptimeMemberItem)
		return emitComptimeMemberItem(state, recordId, recordKind, chosen, packState, depth + 1);
	foreach (member; parse.cst.childrenOf(*state.store, chosen)) {
		if (parse.cst.syntaxNodeOf(*state.store, member).ruleId == rules.memberDeclaration) {
			if (!creek.emit_types.emitRecordMemberNode(state, recordId, recordKind, member, packState, depth + 1))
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
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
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
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (childRule == rules.selectionStatement || childRule == rules.blockExpression)
				return emitComptimeExprValue(state, child, expectedType, depth + 1);
		}
		return creek.emit_state.EmittedValue.init;
	}
	if (rule == rules.ifExpression || rule == rules.selectionStatement)
		return emitComptimeIfExpr(state, node, expectedType, depth + 1);

	creek.types.TypeId targetType = expectedType;
	if (targetType == creek.types.invalidType)
		targetType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, node, depth + 1));
	if (targetType == creek.types.invalidType)
		targetType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);

	auto folded = creek.emit_types.evaluateComptimeOrFold(state, node, targetType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.invalid) {
		if (!state.failed)
			cast(void) creek.emit_state.failEmit(state, "expression in `comptime` could not be evaluated at compile time");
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
		return creek.emit_state.failEmit(state, "`comptime` declaration requires a name and initializer");

	immutable isTypeVar = (varType != creek.types.invalidType && creek.types.typeOf(*state.types, varType).kind == creek.types.TypeKind.type_)
		|| (spec.isAuto && !spec.hasTypeSpec && looksLikeTypeInit(state, initNode));
	if (isTypeVar) {
		immutable resolvedType = resolveTypeExpression(state, initNode, depth + 1);
		if (resolvedType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "cannot resolve `comptime type` initializer");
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
		return state.failed ? false : creek.emit_state.failEmit(state, "`comptime` variable initializer must evaluate at compile time");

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
creek.types.TypeId inferParameterizedCallType(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, ecrs.registry.EntityId suffixNode, size_t depth = 0) @trusted {
	if (fnType == creek.types.invalidType || suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectCallArgNodes(state, suffixNode, argNodes, depth + 1);
	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	scope(exit) fp.dynarray.free(tpNames);
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	scope(exit) fp.dynarray.free(tpBindings);
	if (!solveTypeParamsForCall(state, fnType, fp.dynarray.slice(argNodes), tpNames, tpBindings, depth + 1))
		return creek.types.invalidType;
	return creek.types.substituteTypeParam(*state.types, creek.types.typeOf(*state.types, fnType).inner, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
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
creek.emit_state.EmittedValue emitParameterizedCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeName, creek.types.TypeId fnType, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (calleeName == doir.core.strings.unnamed || fnType == creek.types.invalidType || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;

	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	scope(exit) fp.dynarray.free(tpNames);
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	scope(exit) fp.dynarray.free(tpBindings);
	if (!solveTypeParamsForCall(state, fnType, argNodes, tpNames, tpBindings, depth + 1)) {
		if (!state.failed)
			cast(void) creek.emit_state.failEmit(state, "failed solving type arguments for parameterized function call");
		return creek.emit_state.EmittedValue.init;
	}

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	if (!buildParameterizedCallArgs(state, fnType, argNodes, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), callArgs, depth + 1))
		return creek.emit_state.EmittedValue.init;

	immutable retType = creek.types.substituteTypeParam(*state.types, creek.types.typeOf(*state.types, fnType).inner, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_call_");
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeName, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity) {
		cast(void) creek.emit_state.failEmit(state, "out of memory emitting parameterized function call");
		return creek.emit_state.EmittedValue.init;
	}
	return creek.emit_state.EmittedValue(resName, retType, false, isVoid, true);
}


// --- internal helpers: prebinding & type expressions -------------------------

private struct TypeCtorParam {
	const(char)[] name;
	creek.types.TypeId typeId = creek.types.invalidType;
	bool isTypeParam = false;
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
	return creek.types.invalidType;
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
		else if (rule == rules.branchExpression || rule == rules.statement) {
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
		if (rule == rules.tailExpression)
			return resolveTypeExpression(state, child, depth + 1);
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
		if (rule == rules.standaloneTypeDefinition) {
			cast(void) creek.emit_types.resolveStandaloneTypeDef(state, child, depth + 1);
			return creek.types.invalidType;
		}
		immutable unwrapped = creek.emit_types.unwrapControlStatement(state, child);
		immutable uRule = parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId;
		if (uRule == rules.jumpStatement && fp.string.startsWith(creek.emit_types.cstTrimmedText(state, unwrapped), "return")) {
			immutable exprNode = creek.emit_types.findDirectChild(state, unwrapped, rules.expression);
			return resolveTypeExpression(state, exprNode, depth + 1);
		}
		if (uRule == rules.selectionStatement || uRule == rules.ifExpression)
			return evalTypeIfExpr(state, unwrapped, depth + 1);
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
		cast(void) fp.dynarray.pushBack(output, paramEntry);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectTypeCtorParams(state, child, output, depth + 1);
}

private bool evalTypeCtorArgs(ref creek.emit_state.EmitState state, const(TypeCtorParam)[] ctorParams, const(ecrs.registry.EntityId)[] argNodes, ref fp.dynarray.DynamicArray!(creek.types.TypeId) evalTypes, ref fp.dynarray.DynamicArray!long evalVals, size_t depth) @trusted {
	foreach (index, ref paramEntry; ctorParams) {
		if (paramEntry.isTypeParam) {
			immutable resolved = resolveTypeExpression(state, argNodes[index], depth + 1);
			if (resolved == creek.types.invalidType)
				return creek.emit_state.failEmit(state, "invalid type argument to `comptime type` constructor");
			if (!fp.dynarray.pushBack(evalTypes, resolved) || !fp.dynarray.pushBack(evalVals, 0L)) return false;
		} else {
			auto folded = creek.emit_types.evaluateComptimeOrFold(state, argNodes[index], paramEntry.typeId, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer)
				return creek.emit_state.failEmit(state, "non-constant value argument to `comptime type` constructor");
			if (!fp.dynarray.pushBack(evalTypes, creek.types.invalidType) || !fp.dynarray.pushBack(evalVals, folded.signedValue)) return false;
		}
	}
	return true;
}

private creek.types.TypeId findCachedTypeCtor(ref const creek.emit_state.EmitState state, const(char)[] ctorName, const(creek.types.TypeId)[] argTypes, const(long)[] argVals) {
	foreach (ref inst; fp.dynarray.slice(state.typeCtorInstances)) {
		if (fp.string.slice(inst.ctorName) != ctorName) continue;
		if (fp.dynarray.slice(inst.argTypes) == argTypes && fp.dynarray.slice(inst.argValues) == argVals)
			return inst.resultType;
	}
	return creek.types.invalidType;
}

private bool cacheTypeCtorInstance(ref creek.emit_state.EmitState state, const(char)[] ctorName, const(creek.types.TypeId)[] argTypes, const(long)[] argVals, creek.types.TypeId resultType) {
	creek.emit_state.TypeCtorInstance inst;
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

// bounded: `creek.emit_state.maxEmitDepth`, file-scope `comptime if` (`CK-Splice`)
private bool emitComptimeIfTop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenBranch = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseBranch = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.comptimeTopBlock || rule == rules.comptimeIfTop) {
			if (thenBranch == ecrs.registry.invalidEntity) thenBranch = child;
			else elseBranch = child;
		}
	}
	auto condVal = creek.emit_types.evaluateComptimeOrFold(state, condNode, creek.types.invalidType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(condVal);
	if (condVal.kind != creek.emit_types.ConstantKind.integer)
		return creek.emit_state.failEmit(state, "`comptime if` condition must evaluate to a compile-time integer");

	immutable chosen = condVal.signedValue != 0 ? thenBranch : elseBranch;
	if (chosen == ecrs.registry.invalidEntity) return true;
	if (parse.cst.syntaxNodeOf(*state.store, chosen).ruleId == rules.comptimeIfTop)
		return emitComptimeIfTop(state, chosen, depth + 1);
	foreach (ext; parse.cst.childrenOf(*state.store, chosen)) {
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
		return creek.emit_stmt.emitComptimeDoirIfExpr(state, node, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), depth + 1).valid;
	return creek.emit_state.failEmit(state, "`comptime if` condition must evaluate at compile time");
}

// bounded: `creek.emit_state.maxEmitDepth`, expression-position `comptime if (c) a else b`
private creek.emit_state.EmittedValue emitComptimeIfExpr(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, creek.types.TypeId expectedType, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId thenNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId elseNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.expression && condNode == ecrs.registry.invalidEntity) condNode = child;
		else if (rule == rules.branchExpression || rule == rules.statement) {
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
		if (parse.cst.syntaxNodeOf(*state.store, unwrapped).ruleId == rules.blockExpression)
			return creek.emit_stmt.emitBlockExprValue(state, unwrapped, null, expectedType, depth + 1);
		return creek.emit_expr.emitRvalue(state, unwrapped, depth + 1);
	}
	if (state.inParameterizedFn)
		return creek.emit_stmt.emitComptimeDoirIfExpr(state, node, expectedType, depth + 1);
	cast(void) creek.emit_state.failEmit(state, "`comptime if` condition must evaluate at compile time");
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
				return creek.emit_state.failEmit(state, "`comptime` loop condition must evaluate at compile time");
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
	return creek.emit_state.failEmit(state, "`comptime` loop exceeded 4096 compile-time unroll limit");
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
			immutable declNode = creek.emit_types.findDirectChild(state, child, rules.declaration);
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
							return creek.emit_state.failEmit(state, "`comptime for` initializer must be a compile-time integer");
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
	creek.emit_types.ConstantValue cv;
	cv.kind = creek.emit_types.ConstantKind.integer;
	cv.signedValue = value;
	cv.isUnsigned = !creek.types.isSignedKind(creek.types.typeOf(*state.types, iterType).kind);
	cv.typeId = iterType;
	return registerComptimeConstSymbol(state, nameSlice, iterType, cv, doir.core.strings.unnamed);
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
				else return creek.emit_state.failEmit(state, "unsupported step operator in `comptime for`");
				return true;
			}
		}
	}
	return creek.emit_state.failEmit(state, "unsupported step expression in `comptime for`");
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
		}
	}
	return true;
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
	entry.hasConstexprValue = true;
	entry.doirMaterialized = true;
	if (folded.kind == creek.emit_types.ConstantKind.floating) {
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
	immutable baseDoir = creek.types.ensureDoirType(*state.types, paramType, state.typesBlock, *state.strings);
	immutable rawParamId = doir.core.strings.intern(*state.strings, nameSlice);
	immutable unwrapped = creek.emit_state.emitUnaryCall(state, baseDoir, "std.reinterpret_bits", rawParamId);
	if (unwrapped == doir.core.strings.refused) return false;

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	const doirCopy = fp.string.clone(doir.core.strings.text(*state.strings, unwrapped));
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
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.numbers.u1");
	immutable sameId = creek.emit_state.emitBinaryCall(state, u1Doir, "std.types.is_same_type", ptId, expectedDoir);
	if (sameId == doir.core.strings.refused) return false;

	immutable msgName = creek.emit_state.freshName(state, "_da_msg_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
	immutable msgLit = doir.core.strings.intern(*state.strings, "parameter type does not match deduced type");
	if (doir.core.builders.pushConstant(state.activeBlock, msgName, cstrType, doir.core.components.ast.bytesConstant(msgLit)) == ecrs.registry.invalidEntity)
		return false;
	immutable doir.core.strings.StringId[2] assertArgs = [sameId, msgName];
	return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "void"), doir.core.strings.intern(*state.strings, "std.diagnostics.assert"), assertArgs[]) != ecrs.registry.invalidEntity;
}

// bounded: `creek.emit_state.maxEmitDepth`, matching explicit and deduced type parameters at a parameterized call site
private bool solveTypeParamsForCall(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(ecrs.registry.EntityId)[] argNodes, ref fp.dynarray.DynamicArray!(const(char)[]) tpNames, ref fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings, size_t depth) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnType);
	immutable paramCount = fp.dynarray.size(fnInfo.parameters);
	size_t argCursor = 0;

	// Pass 1: record all type parameter slots (both explicit `comptime type` and deduced `auto type`).
	foreach (index; 0 .. paramCount) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType) {
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			if (!fp.dynarray.pushBack(tpNames, name) || !fp.dynarray.pushBack(tpBindings, creek.types.invalidType)) return false;
		} else if (stage == creek.types.ParamStage.comptime_ && creek.types.typeOf(*state.types, fnInfo.parameters[index]).kind == creek.types.TypeKind.type_) {
			if (argCursor >= argNodes.length) return false;
			immutable resolved = resolveTypeExpression(state, argNodes[argCursor++], depth + 1);
			if (resolved == creek.types.invalidType) return false;
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			if (!fp.dynarray.pushBack(tpNames, name) || !fp.dynarray.pushBack(tpBindings, resolved)) return false;
		} else {
			if (argCursor >= argNodes.length) return false;
			immutable argNode = argNodes[argCursor++];
			if (stage == creek.types.ParamStage.runtime_ && creek.types.containsTypeParam(*state.types, fnInfo.parameters[index])) {
				immutable argType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, argNode, depth + 1));
				matchPatternType(*state.types, fnInfo.parameters[index], argType, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0);
			}
		}
	}
	return argCursor == argNodes.length;
}

// bounded: `32`, unifying a parameterized pattern (`T`, `T *`) against a concrete call argument type
private void matchPatternType(ref const creek.types.TypeTable types, creek.types.TypeId pattern, creek.types.TypeId actual, const(char)[][] tpNames, creek.types.TypeId[] tpBindings, size_t depth) {
	if (depth >= 32 || pattern == creek.types.invalidType || actual == creek.types.invalidType) return;
	const patInfo = creek.types.typeOf(types, pattern);
	if (patInfo.kind == creek.types.TypeKind.typeParam) {
		const name = fp.string.slice(patInfo.tagName);
		foreach (index; 0 .. tpNames.length)
			if (tpNames[index] == name && tpBindings[index] == creek.types.invalidType)
				tpBindings[index] = actual;
		return;
	}
	const actInfo = creek.types.typeOf(types, actual);
	if (patInfo.kind == creek.types.TypeKind.pointer && actInfo.kind == creek.types.TypeKind.pointer)
		matchPatternType(types, patInfo.inner, actInfo.inner, tpNames, tpBindings, depth + 1);
	else if (patInfo.kind == creek.types.TypeKind.array && actInfo.kind == creek.types.TypeKind.array)
		matchPatternType(types, patInfo.inner, actInfo.inner, tpNames, tpBindings, depth + 1);
}

private bool buildParameterizedCallArgs(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(ecrs.registry.EntityId)[] argNodes, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs, size_t depth) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnType);
	immutable paramCount = fp.dynarray.size(fnInfo.parameters);
	size_t argCursor = 0;

	foreach (index; 0 .. paramCount) {
		immutable paramType = fnInfo.parameters[index];
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType) continue;
		if (argCursor >= argNodes.length)
			return creek.emit_state.failEmit(state, "too few arguments in parameterized function call");
		immutable argNode = argNodes[argCursor++];

		if (stage == creek.types.ParamStage.comptime_ && creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_) {
			immutable concreteType = resolveTypeExpression(state, argNode, depth + 1);
			if (concreteType == creek.types.invalidType)
				return creek.emit_state.failEmit(state, "invalid type argument in parameterized call");
			immutable doirTypeName = creek.emit_state.emitTypeName(state, concreteType);
			if (doirTypeName == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, doirTypeName)) return false;
		} else if (stage == creek.types.ParamStage.comptime_) {
			immutable ctArgId = emitComptimeScalarArg(state, paramType, argNode, depth + 1);
			if (ctArgId == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, ctArgId)) return false;
		} else {
			immutable targetType = creek.types.substituteTypeParam(*state.types, paramType, tpNames, tpBindings);
			immutable argVal = creek.emit_expr.emitRvalue(state, argNode, depth + 1);
			if (!argVal.valid) return false;
			immutable conv = creek.emit_state.emitConvert(state, argVal.doirName, argVal.typeId, targetType);
			if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv)) return false;
		}
	}
	return true;
}

private doir.core.strings.StringId emitComptimeScalarArg(ref creek.emit_state.EmitState state, creek.types.TypeId paramType, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	auto folded = creek.emit_types.evaluateComptimeOrFold(state, argNode, paramType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.invalid) {
		cast(void) creek.emit_state.failEmit(state, "argument to `comptime` parameter must be known at compile time");
		return doir.core.strings.refused;
	}
	immutable kind = creek.types.typeOf(*state.types, paramType).kind;
	const ctTypeText = creek.types.comptimeValueDoirName(kind);
	immutable ctTypeId = ctTypeText.length > 0
		? doir.core.strings.intern(*state.strings, ctTypeText)
		: creek.types.ensureDoirType(*state.types, paramType, state.typesBlock, *state.strings);
	immutable argName = creek.emit_state.freshName(state, "_ct_arg_");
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
