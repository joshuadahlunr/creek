/// Leading-return Creek lambda expressions, frame-isolation and escape checks, captureless C function-pointer decay, and `creek::function_reference` views (`CK-Lambda`, `CK-LambdaEscape`, `CK-FnRef`).
module creek.emit_lambda;

static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_ns;
static import creek.emit_operator;
static import creek.emit_overload;
static import creek.emit_slice;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import parse.cst;
static import parse.grammar;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Context differentiating function call arguments (which enforce `[[creek::cxx::non_trivial]]` move-by-value rules) from value initializations and returns.
enum ArgConvertContext : ubyte {
	valueInit = 0, /// Variable initialization, `return`, assignment, or branch join.
	callArg = 1, /// Function/method/operator call argument position.
}

/// Result of attempting to bind a callable value to a `creek::function_reference` target (`CK-FnRef`).
enum FnRefConvertOutcome : ubyte {
	notApplicable, /// Target type is not a `creek::function_reference` (or source already has the exact same type).
	matched, /// Callable was bound into a `{ env, thunk }` `creek::function_reference` value.
	failed, /// Conversion was applicable but invalid (mutability/signature mismatch or allocation failure).
}


// --- lambda expression emission & type inference (`CK-Lambda`) ---------------

// bounded: `creek.emit_state.maxEmitDepth`, lowering a Creek lambda expression to a DOIR closure value
/// Lowers a `lambda_expression` CST node into a synthesized DOIR closure aggregate value (`CK-Lambda`).
///
/// Params:
///   state = Emitter state.
///   lambdaNode = `lambda_expression` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Constructed closure `EmittedValue`, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitLambdaExpression(state, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitLambdaExpression(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lambdaNode, size_t depth = 0) @trusted {
	if (state.store is null || lambdaNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	if (state.grammar.dialect != creek.driver.Dialect.creek) {
		cast(void) creek.emit_state.failEmit(state, "lambda expressions require Creek mode");
		return creek.emit_state.EmittedValue.init;
	}
	immutable siteIndex = ensureLambdaClosureSite(state, lambdaNode, depth + 1);
	if (siteIndex == fp.pointer.notFound) return creek.emit_state.EmittedValue.init;
	return emitClosureConstruction(state, siteIndex, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, inferring the synthesized closure `TypeId` of a lambda expression
/// Infers (and synthesizes once per lexical scope) the canonical closure `TypeId` of `lambdaNode` (`CK-Lambda`).
///
/// Params:
///   state = Emitter state.
///   lambdaNode = `lambda_expression` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Synthesized `SpecialRecordKind.lambdaClosure` `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(inferLambdaExpressionType(state, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId inferLambdaExpressionType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lambdaNode, size_t depth = 0) @trusted {
	if (state.store is null || lambdaNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	if (state.grammar.dialect != creek.driver.Dialect.creek) return creek.types.invalidType;
	immutable siteIndex = ensureLambdaClosureSite(state, lambdaNode, depth + 1);
	return siteIndex != fp.pointer.notFound ? state.lambdaSiteCache[siteIndex].envType : creek.types.invalidType;
}


// --- generic `auto`-parameter lambda specialization --------------------------

// bounded: `creek.emit_state.maxEmitDepth`, specializing and calling a generic `auto`-parameter lambda
/// Specializes (or reuses a memoized concrete instance of) generic lambda `tmplIndex` and invokes it (`CK-Lambda`).
///
/// Params:
///   state = Emitter state.
///   tmplIndex = Index into `state.lambdaTemplates`.
///   recvArg = Pre-evaluated `Env *` receiver argument.
///   argNodes = Call-site argument CST nodes.
///   depth = Recursion depth counter.
///
/// Returns: Emitted call result `EmittedValue`, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!specializeGenericLambdaCall(state, 0, null, null).valid);
/// ---
creek.emit_state.EmittedValue specializeGenericLambdaCall(ref creek.emit_state.EmitState state, size_t tmplIndex, const(creek.emit_state.EmittedValue)* recvArg, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (state.store is null || tmplIndex >= fp.dynarray.size(state.lambdaTemplates) || recvArg is null || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;

	fp.dynarray.DynamicArray!(creek.emit_state.EmittedValue) evaluatedArgs;
	scope(exit) fp.dynarray.free(evaluatedArgs);
	fp.dynarray.DynamicArray!(creek.types.TypeId) argTypes;
	scope(exit) fp.dynarray.free(argTypes);
	foreach (argNode; argNodes) {
		immutable evaluated = creek.emit_expr.emitRvalue(state, argNode, depth + 1);
		if (!evaluated.valid) return creek.emit_state.EmittedValue.init;
		if (!fp.dynarray.pushBack(evaluatedArgs, evaluated) || !fp.dynarray.pushBack(argTypes, evaluated.typeId))
			return creek.emit_state.EmittedValue.init;
	}
	doir.core.strings.StringId specCallee = doir.core.strings.refused;
	creek.types.TypeId concreteFnType = creek.types.invalidType;
	if (!ensureGenericLambdaSpec(state, tmplIndex, fp.dynarray.slice(argTypes), specCallee, concreteFnType, depth + 1))
		return creek.emit_state.EmittedValue.init;
	return emitSpecializedLambdaCall(state, specCallee, concreteFnType, *recvArg, fp.dynarray.slice(evaluatedArgs));
}

// bounded: `creek.emit_state.maxEmitDepth`, inferring the return type of a generic `auto`-parameter lambda call
/// Infers the concrete return `TypeId` of calling generic lambda `tmplIndex` with `argTypes` / `argNodes` (`CK-Lambda`).
///
/// Params:
///   state = Emitter state.
///   tmplIndex = Index into `state.lambdaTemplates`.
///   argTypes = Pre-inferred argument types (optional; `argNodes` are inferred when empty).
///   argNodes = Call-site argument CST nodes.
///   depth = Recursion depth counter.
///
/// Returns: Concrete deduced return `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(inferGenericLambdaReturnType(state, 0, null, null) == creek.types.invalidType);
/// ---
creek.types.TypeId inferGenericLambdaReturnType(ref creek.emit_state.EmitState state, size_t tmplIndex, const(creek.types.TypeId)[] argTypes, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (state.store is null || tmplIndex >= fp.dynarray.size(state.lambdaTemplates) || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!(creek.types.TypeId) concreteArgs;
	scope(exit) fp.dynarray.free(concreteArgs);
	if (argTypes.length > 0) {
		foreach (ty; argTypes)
			if (!fp.dynarray.pushBack(concreteArgs, creek.emit_types.decayType(*state.types, ty))) return creek.types.invalidType;
	} else {
		foreach (node; argNodes) {
			immutable inferred = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, node, depth + 1));
			if (inferred == creek.types.invalidType || !fp.dynarray.pushBack(concreteArgs, inferred)) return creek.types.invalidType;
		}
	}
	doir.core.strings.StringId unusedCallee = doir.core.strings.refused;
	creek.types.TypeId concreteFnType = creek.types.invalidType;
	if (!ensureGenericLambdaSpec(state, tmplIndex, fp.dynarray.slice(concreteArgs), unusedCallee, concreteFnType, depth + 1))
		return creek.types.invalidType;
	return creek.types.typeOf(*state.types, concreteFnType).inner;
}


// --- captureless C function-pointer decay (`CK-Lambda`) ----------------------

/// Converts a captureless lambda closure to a plain C function pointer via `std.functions.address`, rejecting capturing lambdas (`CK-Lambda`).
///
/// Params:
///   state = Emitter state.
///   lambdaType = Source `SpecialRecordKind.lambdaClosure` record `TypeId`.
///   fnPtrType = Target `TypeKind.pointer` to `TypeKind.function_` `TypeId`.
///   destDoirType = Interned DOIR type name of `fnPtrType`.
///
/// Returns: Interned DOIR SSA name of the C function pointer, or `doir.core.strings.refused` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(emitLambdaToFnPtr(state, creek.types.invalidType, creek.types.invalidType, doir.core.strings.unnamed) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitLambdaToFnPtr(ref creek.emit_state.EmitState state, creek.types.TypeId lambdaType, creek.types.TypeId fnPtrType, doir.core.strings.StringId destDoirType) @trusted {
	if (state.types is null || lambdaType == creek.types.invalidType || fnPtrType == creek.types.invalidType)
		return doir.core.strings.refused;
	const lamInfo = &creek.types.typeOf(*state.types, lambdaType);
	if (lamInfo.specialRecord != creek.types.SpecialRecordKind.lambdaClosure)
		return doir.core.strings.refused;
	if (!lamInfo.lambdaCaptureless) {
		cast(void) creek.emit_state.failEmit(state, "capturing lambda cannot convert to a plain C function pointer; use `creek::FunctionReference`");
		return doir.core.strings.refused;
	}
	immutable targetFnType = creek.types.typeOf(*state.types, fnPtrType).inner;
	const thunkName = ensureCapturelessCThunkForTarget(state, lambdaType, targetFnType);
	if (thunkName.length == 0) return doir.core.strings.refused;

	immutable thunkId = doir.core.strings.intern(*state.strings, thunkName);
	immutable compAddr = creek.emit_state.emitUnaryCall(state, destDoirType, "std.functions.address", thunkId);
	if (compAddr == doir.core.strings.refused) return doir.core.strings.refused;
	if (state.emitPureComptime) return compAddr;
	return creek.emit_state.emitUnaryCall(state, destDoirType, "std.comptime_to_runtime", compAddr);
}

/// Synthesizes a file-scope captureless lambda and returns its static C-ABI thunk function name for global function-pointer initializers (`CK-Lambda`).
///
/// Params:
///   state = Emitter state at file/global initializer scope.
///   lambdaNode = `lambda_expression` CST entity.
///   targetFnType = Target C function `TypeKind.function_` `TypeId`.
///   depth = Recursion depth counter.
///
/// Returns: Interned DOIR thunk function `StringId`, or `doir.core.strings.refused` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(resolveGlobalLambdaCThunk(state, ecrs.registry.invalidEntity, creek.types.invalidType) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId resolveGlobalLambdaCThunk(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lambdaNode, creek.types.TypeId targetFnType, size_t depth = 0) @trusted {
	if (state.store is null || lambdaNode == ecrs.registry.invalidEntity || targetFnType == creek.types.invalidType || depth >= creek.emit_state.maxEmitDepth)
		return doir.core.strings.refused;
	immutable siteIndex = ensureLambdaClosureSite(state, lambdaNode, depth + 1);
	if (siteIndex == fp.pointer.notFound) return doir.core.strings.refused;
	immutable envType = state.lambdaSiteCache[siteIndex].envType;
	if (!creek.types.typeOf(*state.types, envType).lambdaCaptureless) {
		cast(void) creek.emit_state.failEmit(state, "capturing lambda cannot initialize a plain C function pointer");
		return doir.core.strings.refused;
	}
	const thunkName = ensureCapturelessCThunkForTarget(state, envType, targetFnType);
	return thunkName.length > 0 ? doir.core.strings.intern(*state.strings, thunkName) : doir.core.strings.refused;
}

/// Converts a raw emitted call argument `rawArg` to `targetType`, preserving lvalue identity when `targetType` is a `creek::function_reference` (`CK-FnRef`).
///
/// Params:
///   state = Emitter state.
///   rawArg = Raw emitted argument value (before `toRvalue`).
///   targetType = Parameter destination `TypeId`.
///   argNode = Optional call-argument CST entity for RAII move-out tracking.
///   context = Whether the conversion is a function call argument (`callArg`) or value initialization (`valueInit`).
///
/// Returns: Interned DOIR SSA binding ready to pass to the callee, or `doir.core.strings.refused` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue callArg;
/// assert(convertArgPreservingFnRef(state, callArg, creek.types.invalidType) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId convertArgPreservingFnRef(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawArg, creek.types.TypeId targetType, ecrs.registry.EntityId argNode = ecrs.registry.invalidEntity, ArgConvertContext context = ArgConvertContext.valueInit) @trusted {
	if (rawArg.valid && rawArg.isRawDoirReturn) return rawArg.doirName;
	if (targetType != creek.types.invalidType && state.types !is null
		&& creek.types.typeOf(*state.types, targetType).kind == creek.types.TypeKind.slice)
		return creek.emit_slice.convertValueToSlice(state, rawArg, targetType);
	creek.emit_state.EmittedValue bound;
	immutable outcome = tryConvertToFunctionRef(state, rawArg, targetType, bound);
	if (outcome == FnRefConvertOutcome.matched) return bound.doirName;
	if (outcome == FnRefConvertOutcome.failed) return doir.core.strings.refused;
	doir.core.strings.StringId refConverted = doir.core.strings.refused;
	immutable refOutcome = creek.emit_cxx.tryConvertArgForCxxRef(state, rawArg, targetType, refConverted, argNode);
	if (refOutcome == creek.emit_cxx.RefConvertOutcome.matched) return refConverted;
	if (refOutcome == creek.emit_cxx.RefConvertOutcome.failed) return doir.core.strings.refused;
	if (context == ArgConvertContext.callArg) {
		doir.core.strings.StringId ntConverted = doir.core.strings.refused;
		immutable ntOutcome = creek.emit_cxx.tryConvertArgForNonTrivialByVal(state, rawArg, targetType, ntConverted);
		if (ntOutcome == creek.emit_cxx.RefConvertOutcome.matched) return ntConverted;
		if (ntOutcome == creek.emit_cxx.RefConvertOutcome.failed) return doir.core.strings.refused;
	}
	immutable rval = creek.emit_expr.toRvalue(state, rawArg);
	if (!rval.valid) return doir.core.strings.refused;
	return creek.emit_state.emitConvertValue(state, rval, targetType);
}

/// Converts a variadic or trailing call argument after preserving lvalue array qualifiers through `toRvalue`.
///
/// Params:
///   state = Emitter state.
///   rawArg = Unevaluated lvalue or rvalue call argument.
///   variadicKind = Whether the callee accepts variadic arguments requiring C23 default argument promotion.
///
/// Returns: Converted DOIR argument name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue callArg;
/// assert(convertVariadicCallArg(state, callArg, creek.types.VariadicKind.variadic) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId convertVariadicCallArg(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawArg, creek.types.VariadicKind variadicKind) @trusted {
	immutable argVal = creek.emit_expr.toRvalue(state, rawArg);
	if (!argVal.valid) return doir.core.strings.refused;
	creek.emit_state.checkParamPointerEscape(state, argVal, creek.types.invalidType);
	immutable baseTarget = (argVal.bitWidth > 0 && argVal.bitWidth < 32 && creek.types.typeOf(*state.types, argVal.typeId).kind != creek.types.TypeKind.bool_)
		? creek.types.builtinType(*state.types, creek.types.TypeKind.int_)
		: argVal.typeId;
	immutable targetType = variadicKind == creek.types.VariadicKind.variadic
		? creek.types.defaultArgumentPromotion(*state.types, baseTarget)
		: argVal.typeId;
	return creek.emit_state.emitConvertValue(state, argVal, targetType);
}

/// Reports whether initializing or assigning a `creek::function_reference` from `(rawInit, initNode)` binds local stack storage or a temporary (`CK-LambdaEscape`).
///
/// Params:
///   state = Emitter state.
///   rawInit = Raw source expression `EmittedValue` (before `toRvalue`).
///   initNode = Source expression CST node.
///
/// Returns: True when the resulting `creek::function_reference` points into the current function's stack frame.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue initVal;
/// assert(!isLocalBackedFnRefInit(state, initVal, ecrs.registry.invalidEntity));
/// ---
bool isLocalBackedFnRefInit(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawInit, ecrs.registry.EntityId initNode) @trusted {
	if (state.types is null || !rawInit.valid || rawInit.typeId == creek.types.invalidType) return false;
	if (rawInit.bindsLocalStorage) return true;
	const srcInfo = &creek.types.typeOf(*state.types, rawInit.typeId);
	if (srcInfo.specialRecord == creek.types.SpecialRecordKind.functionRef) {
		if (initNode == ecrs.registry.invalidEntity) return false;
		const ident = creek.emit_types.extractIdentifierText(state, initNode);
		if (ident.length > 0) {
			if (const sym = creek.emit_state.lookupSymbol(state, ident))
				return sym.isFnRefBindingLocal;
		}
		return false;
	}
	if (srcInfo.kind == creek.types.TypeKind.record)
		return isLocalBackedRecordSource(state, rawInit, initNode);
	return false;
}


// --- `creek::function_reference` type construction, binding, & calls ---------

/// Resolves `creek::function_reference(Ret(Params...))` or `creek::function_reference(Ret(Params...) mutable)` to its memoized 2-pointer C-ABI record type (`CK-FnRef`).
///
/// Params:
///   state = Emitter state.
///   argNodes = `type_call_argument` CST nodes (must contain exactly 1 function signature type).
///   depth = Recursion depth counter.
///
/// Returns: Canonical `SpecialRecordKind.functionRef` record `TypeId`, or `creek.types.invalidType` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(resolveFunctionRefType(state, null) == creek.types.invalidType);
/// ---
creek.types.TypeId resolveFunctionRefType(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (state.store is null || argNodes.length != 1) {
		if (state.store !is null)
			cast(void) creek.emit_state.failEmit(state, "`creek::FunctionReference` requires one function signature argument, e.g. `creek::FunctionReference(int(int))`");
		return creek.types.invalidType;
	}
	immutable typeNode = creek.emit_types.findDirectChild(state, argNodes[0], state.grammar.rules.typeName);
	immutable sigType = typeNode != ecrs.registry.invalidEntity
		? creek.emit_types.resolveTypeName(state, typeNode, depth + 1)
		: creek.emit_comptime.resolveTypeExpression(state, argNodes[0], depth + 1);
	if (sigType == creek.types.invalidType || creek.types.typeOf(*state.types, sigType).kind != creek.types.TypeKind.function_) {
		cast(void) creek.emit_state.failEmit(state, "`creek::FunctionReference` argument must be a function signature type `Ret(Params...) [const]`");
		return creek.types.invalidType;
	}
	immutable isMutable = !hasTrailingConstQualifier(state, argNodes[0]);
	return getOrCreateFunctionRefRecord(state, sigType, isMutable);
}

// bounded: `creek.emit_state.maxEmitDepth`, calling `cb(args...)` on a `creek::function_reference`
/// Lowers a call `cb(args...)` on a `creek::function_reference` directly to `cb.thunk(cb.env, args...)` (`CK-FnRef`).
///
/// Params:
///   state = Emitter state.
///   callee = Evaluated `creek::function_reference` value.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Call result `EmittedValue`, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue callee;
/// assert(!emitFunctionRefCall(state, callee, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitFunctionRefCall(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue callee, ecrs.registry.EntityId suffixNode, size_t depth = 0) @trusted {
	if (state.store is null || !callee.valid || callee.typeId == creek.types.invalidType || suffixNode == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	const refInfo = &creek.types.typeOf(*state.types, callee.typeId);
	if (refInfo.specialRecord != creek.types.SpecialRecordKind.functionRef)
		return creek.emit_state.EmittedValue.init;
	immutable sigType = refInfo.fnRefSignature;
	immutable returnType = creek.types.typeOf(*state.types, sigType).inner;
	immutable fixedCount = fp.dynarray.size(creek.types.typeOf(*state.types, sigType).parameters);
	immutable isVariadic = creek.types.typeOf(*state.types, sigType).variadic == creek.types.VariadicKind.variadic;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectFnRefCallArgs(state, suffixNode, argNodes, 0);
	if (fp.dynarray.size(argNodes) < fixedCount || (!isVariadic && fp.dynarray.size(argNodes) > fixedCount)) {
		cast(void) creek.emit_state.failEmit(state, "wrong number of arguments in `creek::FunctionReference` call");
		return creek.emit_state.EmittedValue.init;
	}

	doir.core.strings.StringId envVal = doir.core.strings.refused;
	doir.core.strings.StringId thunkVal = doir.core.strings.refused;
	if (!loadFunctionRefFields(state, callee, envVal, thunkVal))
		return creek.emit_state.EmittedValue.init;

	immutable dtorMark = fp.dynarray.size(state.pendingCallDtors);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	if (!fp.dynarray.pushBack(callArgs, envVal)) return creek.emit_state.EmittedValue.init;
	foreach (index, argNode; fp.dynarray.slice(argNodes)) {
		immutable rawArg = creek.emit_expr.emitExpression(state, argNode, depth + 1);
		if (!rawArg.valid) return creek.emit_state.EmittedValue.init;
		immutable converted = index < fixedCount
			? convertArgPreservingFnRef(state, rawArg, creek.types.typeOf(*state.types, sigType).parameters[index], argNode, ArgConvertContext.callArg)
			: convertVariadicCallArg(state, rawArg, creek.types.typeOf(*state.types, sigType).variadic);
		if (converted == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, converted))
			return creek.emit_state.EmittedValue.init;
	}
	immutable isVoid = creek.types.typeOf(*state.types, returnType).kind == creek.types.TypeKind.void_;
	immutable resultName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_fnr_");
	immutable returnDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, returnType);
	if (doir.core.builders.pushCall(state.activeBlock, resultName, returnDoir, thunkVal, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!creek.emit_cxx.flushPendingNonTrivialDtors(state, dtorMark))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resultName, returnType, false, isVoid, true);
}

/// Returns the return `TypeId` yielded by invoking a `creek::function_reference` value (`CK-FnRef`).
///
/// Params:
///   state = Emitter state.
///   fnRefType = `SpecialRecordKind.functionRef` record `TypeId`.
///
/// Returns: Return `TypeId` of the underlying signature, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(inferFunctionRefCallType(state, creek.types.invalidType) == creek.types.invalidType);
/// ---
creek.types.TypeId inferFunctionRefCallType(ref const creek.emit_state.EmitState state, creek.types.TypeId fnRefType) {
	if (state.types is null || fnRefType == creek.types.invalidType) return creek.types.invalidType;
	const info = &creek.types.typeOf(*state.types, fnRefType);
	if (info.specialRecord != creek.types.SpecialRecordKind.functionRef || info.fnRefSignature == creek.types.invalidType)
		return creek.types.invalidType;
	return creek.types.typeOf(*state.types, info.fnRefSignature).inner;
}

/// Attempts to implicitly bind `rawSource` (preserving lvalue identity when addressable) to `targetType` when `targetType` is a `creek::function_reference` (`CK-FnRef`).
///
/// Params:
///   state = Emitter state.
///   rawSource = Unevaluated-to-rvalue source callable (lambda closure, function, function pointer, or `operator()` struct).
///   targetType = Destination `TypeId`.
///   resultOut = Receives the constructed `{ env, thunk }` rvalue on `FnRefConvertOutcome.matched`.
///
/// Returns: `FnRefConvertOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue source;
/// creek.emit_state.EmittedValue bound;
/// assert(tryConvertToFunctionRef(state, source, creek.types.invalidType, bound) == FnRefConvertOutcome.notApplicable);
/// ---
FnRefConvertOutcome tryConvertToFunctionRef(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawSource, creek.types.TypeId targetType, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (state.types is null || !rawSource.valid || rawSource.typeId == creek.types.invalidType || targetType == creek.types.invalidType)
		return FnRefConvertOutcome.notApplicable;
	if (creek.types.typeOf(*state.types, targetType).specialRecord != creek.types.SpecialRecordKind.functionRef)
		return FnRefConvertOutcome.notApplicable;
	if (rawSource.typeId == targetType) return FnRefConvertOutcome.notApplicable;

	const srcInfo = &creek.types.typeOf(*state.types, rawSource.typeId);
	if (srcInfo.specialRecord == creek.types.SpecialRecordKind.functionRef) {
		cast(void) creek.emit_state.failEmit(state, "incompatible `creek::FunctionReference` signature or mutability");
		return FnRefConvertOutcome.failed;
	}
	if (srcInfo.kind == creek.types.TypeKind.record)
		return bindRecordToFunctionRef(state, rawSource, targetType, resultOut);
	if (srcInfo.kind == creek.types.TypeKind.function_
		|| (srcInfo.kind == creek.types.TypeKind.pointer && creek.types.typeOf(*state.types, srcInfo.inner).kind == creek.types.TypeKind.function_))
		return bindFunctionOrPtrToFunctionRef(state, rawSource, targetType, resultOut);

	cast(void) creek.emit_state.failEmit(state, "cannot bind non-callable value to `creek::FunctionReference`");
	return FnRefConvertOutcome.failed;
}

/// Validates that returning `rawValue` (converted to `targetReturnType`) does not escape a `[&local]` closure or local-backed `creek::function_reference` (`CK-LambdaEscape`).
///
/// Params:
///   state = Emitter state.
///   rawValue = Raw returned `EmittedValue` (before `toRvalue`).
///   targetReturnType = Function's concrete return `TypeId`.
///   sourceNode = Optional expression CST node of the return operand (for local `function_reference` variable provenance).
///
/// Returns: True when safe to return, or false after reporting a compile-time escape error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue probeValue;
/// assert(checkReturnEscape(state, probeValue, creek.types.invalidType, ecrs.registry.invalidEntity));
/// ---
bool checkReturnEscape(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawValue, creek.types.TypeId targetReturnType, ecrs.registry.EntityId sourceNode) @trusted {
	if (state.types is null || !rawValue.valid || rawValue.typeId == creek.types.invalidType)
		return true;
	const srcInfo = &creek.types.typeOf(*state.types, rawValue.typeId);
	if (srcInfo.specialRecord == creek.types.SpecialRecordKind.lambdaClosure
		&& srcInfo.lambdaCapturesLocalRef && srcInfo.lambdaOwnerFuncDepth >= state.currentFuncDepth)
		return creek.emit_state.failEmit(state, "cannot return lambda capturing local variable by reference from its defining function (CK-LambdaEscape)");
	if (rawValue.bindsLocalStorage)
		return creek.emit_state.failEmit(state, "cannot return `creek::FunctionReference` bound to local storage or temporary from its defining function (CK-LambdaEscape)");
	if (srcInfo.specialRecord == creek.types.SpecialRecordKind.functionRef && sourceNode != ecrs.registry.invalidEntity) {
		const ident = creek.emit_types.extractIdentifierText(state, sourceNode);
		if (ident.length > 0) {
			if (const sym = creek.emit_state.lookupSymbol(state, ident)) {
				if (sym.isFnRefBindingLocal)
					return creek.emit_state.failEmit(state, "cannot return `creek::FunctionReference` bound to local storage or temporary from its defining function (CK-LambdaEscape)");
			}
		}
	}
	if (targetReturnType != creek.types.invalidType
		&& creek.types.typeOf(*state.types, targetReturnType).specialRecord == creek.types.SpecialRecordKind.functionRef
		&& srcInfo.kind == creek.types.TypeKind.record
		&& srcInfo.specialRecord != creek.types.SpecialRecordKind.functionRef) {
		if (isLocalBackedRecordSource(state, rawValue, sourceNode))
			return creek.emit_state.failEmit(state, "cannot return `creek::FunctionReference` bound to local closure or temporary from its defining function (CK-LambdaEscape)");
	}
	return true;
}


// --- internal helpers: lambda CST parsing & capture analysis -----------------

private enum DefaultCaptureKind : ubyte {
	none,
	byValue,
	byRef,
}

private struct ParsedCaptureSpec {
	fp.string.String name;
	ecrs.registry.EntityId initExprNode = ecrs.registry.invalidEntity;
	bool isExplicitConst = false;
	bool isRef = false;
}

private struct ParsedLambdaHeader {
	fp.dynarray.DynamicArray!ParsedCaptureSpec explicitCaptures;
	ecrs.registry.EntityId returnTypeNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId paramsSuffixNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	fp.string.String selfName;
	DefaultCaptureKind defaultCapture = DefaultCaptureKind.none;
	bool isComptime = false;
}

private void freeParsedLambdaHeader(ref ParsedLambdaHeader header) {
	foreach (ref item; fp.dynarray.slice(header.explicitCaptures))
		fp.string.free(item.name);
	fp.dynarray.free(header.explicitCaptures);
	fp.string.free(header.selfName);
	header = ParsedLambdaHeader.init;
}

private bool parseLambdaHeader(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lambdaNode, ref ParsedLambdaHeader headerOut) @trusted {
	const rules = &state.grammar.rules;
	const rawText = creek.emit_types.cstTrimmedText(state, lambdaNode);
	if (fp.string.startsWith(rawText, "constexpr"))
		headerOut.isComptime = true;

	foreach (child; parse.cst.childrenOf(*state.store, lambdaNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.lambdaCaptureList) {
			if (!parseCaptureList(state, child, headerOut)) return false;
		} else if (rule == rules.lambdaReturnType) {
			headerOut.returnTypeNode = child;
		} else if (rule == rules.lambdaSelfName) {
			const ident = creek.emit_types.extractIdentifierText(state, child);
			const copy = fp.string.clone(ident);
			if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning lambda self name");
			headerOut.selfName = cast(fp.string.String) copy.get;
		} else if (rule == rules.functionDeclaratorSuffix) {
			headerOut.paramsSuffixNode = child;
		} else if (rule == rules.lambdaBody) {
			headerOut.bodyNode = child;
		}
	}
	if (headerOut.bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed lambda expression: missing body");
	return true;
}

private bool parseCaptureList(ref creek.emit_state.EmitState state, ecrs.registry.EntityId capListNode, ref ParsedLambdaHeader headerOut) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, capListNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.lambdaCaptureItem) {
			const raw = creek.emit_types.cstTrimmedText(state, child);
			if (raw == "=")
				return creek.emit_state.failEmit(state, "`[=]` default by-value capture is removed in Creek; capture explicitly `[x, y]` or use `[&]` for local callbacks");
			if (raw == "&") {
				if (headerOut.defaultCapture != DefaultCaptureKind.none)
					return creek.emit_state.failEmit(state, "duplicate default capture in lambda capture list");
				headerOut.defaultCapture = DefaultCaptureKind.byRef;
				continue;
			}
			ParsedCaptureSpec spec;
			if (!parseOneCaptureItem(state, child, spec)) return false;
			if (!fp.dynarray.pushBack(headerOut.explicitCaptures, spec)) {
				fp.string.free(spec.name);
				return creek.emit_state.failEmit(state, "out of memory recording lambda capture");
			}
		}
	}
	return true;
}

private bool parseOneCaptureItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, ref ParsedCaptureSpec specOut) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, itemNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.lambdaCaptureQual) {
			specOut.isExplicitConst = true;
		} else if (rule == rules.identifier && fp.string.size(specOut.name) == 0) {
			const ident = creek.emit_types.extractIdentifierText(state, child);
			const copy = fp.string.clone(ident);
			if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning capture name");
			specOut.name = cast(fp.string.String) copy.get;
		} else if (rule == rules.assignmentExpression) {
			specOut.initExprNode = child;
		}
	}
	const raw = creek.emit_types.cstTrimmedText(state, itemNode);
	if (specOut.initExprNode == ecrs.registry.invalidEntity && fp.string.contains(raw, "&"))
		specOut.isRef = true;
	return fp.string.size(specOut.name) > 0;
}

private struct LambdaParamSet {
	fp.dynarray.DynamicArray!(creek.types.TypeId) types;
	fp.dynarray.DynamicArray!(fp.string.String) names;
	fp.dynarray.DynamicArray!bool isConst;
	bool isGeneric = false;
	bool isVariadic = false;
}

private void freeLambdaParamSet(ref LambdaParamSet paramSet) {
	fp.dynarray.free(paramSet.types);
	foreach (ref item; fp.dynarray.slice(paramSet.names))
		fp.string.free(item);
	fp.dynarray.free(paramSet.names);
	fp.dynarray.free(paramSet.isConst);
	paramSet = LambdaParamSet.init;
}

private bool parseLambdaParameters(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, ref LambdaParamSet paramsOut, size_t depth) @trusted {
	if (suffixNode == ecrs.registry.invalidEntity) return true;
	const rawSuffix = creek.emit_types.cstTrimmedText(state, suffixNode);
	if (fp.string.contains(rawSuffix, "...")) paramsOut.isVariadic = true;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) paramDecls;
	scope(exit) fp.dynarray.free(paramDecls);
	collectParamDecls(state, suffixNode, paramDecls, 0);

	if (fp.dynarray.size(paramDecls) == 1) {
		const singleText = creek.emit_types.cstTrimmedText(state, paramDecls[0]);
		if (singleText == "void") return true;
	}
	const rules = &state.grammar.rules;
	foreach (paramDecl; fp.dynarray.slice(paramDecls)) {
		immutable specNode = creek.emit_types.findDirectChild(state, paramDecl, rules.declarationSpecifiers);
		if (specNode == ecrs.registry.invalidEntity) return creek.emit_state.failEmit(state, "malformed lambda parameter");
		immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode, depth + 1);
		immutable isAutoParam = spec.isAuto && !spec.hasTypeSpec;
		if (!spec.ok && !isAutoParam)
			return creek.emit_state.failEmit(state, "invalid lambda parameter type");
		immutable baseType = isAutoParam ? creek.types.makeTypeParam(*state.types, "auto") : spec.baseType;
		if (isAutoParam) paramsOut.isGeneric = true;
		immutable declNode = creek.emit_types.findDirectChild(state, paramDecl, rules.declarator);
		immutable absNode = declNode == ecrs.registry.invalidEntity
			? creek.emit_types.findDirectChild(state, paramDecl, rules.abstractDeclarator)
			: ecrs.registry.invalidEntity;
		creek.types.TypeId fullType = baseType;
		auto topQuals = creek.emit_types.specQualifiers(spec);
		fp.string.String paramName;
		if (declNode != ecrs.registry.invalidEntity) {
			auto resolved = creek.emit_types.resolveDeclarator(state, declNode, baseType, depth + 1, topQuals);
			scope(exit) creek.emit_types.freeDeclarator(resolved);
			if (!resolved.ok) return creek.emit_state.failEmit(state, "invalid lambda parameter declarator");
			fullType = creek.emit_types.decayType(*state.types, resolved.fullType);
			topQuals = resolved.topQuals;
			const nameCopy = fp.string.clone(fp.string.slice(resolved.name));
			if (nameCopy.isNull) return false;
			paramName = cast(fp.string.String) nameCopy.get;
		} else if (absNode != ecrs.registry.invalidEntity) {
			auto absResolved = creek.emit_types.resolveDeclarator(state, absNode, baseType, depth + 1, topQuals);
			scope(exit) creek.emit_types.freeDeclarator(absResolved);
			if (!absResolved.ok) return creek.emit_state.failEmit(state, "invalid lambda abstract parameter declarator");
			fullType = creek.emit_types.decayType(*state.types, absResolved.fullType);
			topQuals = absResolved.topQuals;
		}
		if (!fp.dynarray.pushBack(paramsOut.types, fullType)
			|| !fp.dynarray.pushBack(paramsOut.isConst, creek.emit_types.isConstBinding(state, topQuals))
			|| !fp.dynarray.pushBack(paramsOut.names, paramName)) {
			fp.string.free(paramName);
			return creek.emit_state.failEmit(state, "out of memory recording lambda parameter");
		}
	}
	return true;
}

// bounded: `16`, collecting `parameter_declaration` children inside a lambda's `function_declarator_suffix`
private void collectParamDecls(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.parameterDeclaration)
			cast(void) fp.dynarray.pushBack(output, child);
		else if (rule != rules.declarator && rule != rules.declarationSpecifiers)
			collectParamDecls(state, child, output, depth + 1);
	}
}

private creek.types.TypeId resolveLambdaReturnTypeNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId retNode, bool hasSelfName, size_t depth) @trusted {
	if (retNode == ecrs.registry.invalidEntity) {
		if (hasSelfName) {
			cast(void) creek.emit_state.failEmit(state, "self-named recursive lambda requires an explicit concrete leading return type");
			return creek.types.invalidType;
		}
		return creek.types.invalidType;
	}
	const rules = &state.grammar.rules;
	creek.types.TypeId retType = creek.types.invalidType;
	creek.types.PointerQualifiers pendingQuals = creek.types.PointerQualifiers.none;
	immutable qualIdent = creek.emit_types.findDirectChild(state, retNode, rules.qualifiedIdentifier);
	if (qualIdent != ecrs.registry.invalidEntity) {
		retType = creek.emit_comptime.resolveTypeCallNode(state, retNode, depth + 1);
		if (retType == creek.types.invalidType) {
			cast(void) creek.emit_state.failEmit(state, "unknown lambda return type (self-named lambdas require a concrete leading return type)");
			return creek.types.invalidType;
		}
		pendingQuals = extractLeadingQualifiers(state, retNode);
		creek.emit_types.DeclSpecResult brSpec;
		brSpec.baseType = retType;
		brSpec.hasTypeSpec = true;
		brSpec.isConst = (cast(ubyte) pendingQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (!creek.emit_types.applyTypeBrackets(state, retNode, brSpec, depth + 1))
			return creek.types.invalidType;
		retType = brSpec.baseType;
		pendingQuals = creek.emit_types.specQualifiers(brSpec);
	} else {
		creek.emit_types.DeclSpecResult spec = creek.emit_types.resolveDeclSpecifiers(state, retNode, depth + 1);
		if (!spec.ok) {
			cast(void) creek.emit_state.failEmit(state, "unknown lambda return type (self-named lambdas require a concrete leading return type)");
			return creek.types.invalidType;
		}
		retType = spec.baseType;
		pendingQuals = creek.emit_types.specQualifiers(spec);
	}
	if (!creek.emit_types.applyPointerAndBracketChildren(state, retNode, retType, pendingQuals, depth + 1, creek.emit_types.BracketScanMode.afterFirstPointer))
		return creek.types.invalidType;
	return retType;
}

private creek.types.PointerQualifiers extractLeadingQualifiers(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId retNode) @trusted {
	ubyte bits = 0;
	const raw = creek.emit_types.cstTrimmedText(state, retNode);
	if (fp.string.startsWith(raw, "const ") || fp.string.startsWith(raw, "constant "))
		bits |= cast(ubyte) creek.types.PointerQualifiers.const_;
	if (fp.string.startsWith(raw, "volatile "))
		bits |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
	return cast(creek.types.PointerQualifiers) bits;
}


// --- internal helpers: default-capture scanning & capture resolution ---------

private struct CaptureAnalysisFlags {
	bool hasMutableByValue = false;
	bool capturesLocalRef = false;
}

private bool resolveLambdaCaptures(ref creek.emit_state.EmitState state, ref const ParsedLambdaHeader header, ref const LambdaParamSet paramSet, ref fp.dynarray.DynamicArray!(creek.emit_state.LambdaCaptureDesc) capturesOut, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initExprsOut, ref CaptureAnalysisFlags flagsOut, size_t depth) @trusted {
	foreach (ref spec; fp.dynarray.slice(header.explicitCaptures)) {
		if (!resolveOneCapture(state, spec, header, capturesOut, initExprsOut, flagsOut, depth))
			return false;
	}
	if (header.defaultCapture == DefaultCaptureKind.none) return true;
	return resolveDefaultLambdaCaptures(state, header, paramSet, capturesOut, initExprsOut, flagsOut, depth);
}

private bool resolveDefaultLambdaCaptures(ref creek.emit_state.EmitState state, ref const ParsedLambdaHeader header, ref const LambdaParamSet paramSet, ref fp.dynarray.DynamicArray!(creek.emit_state.LambdaCaptureDesc) capturesOut, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initExprsOut, ref CaptureAnalysisFlags flagsOut, size_t depth) @trusted {
	FreeIdentScanner scanner;
	scope(exit) freeFreeIdentScanner(scanner);
	if (fp.string.size(header.selfName) > 0)
		cast(void) fp.dynarray.pushBack(scanner.boundStack, fp.string.slice(header.selfName));
	foreach (ref paramName; fp.dynarray.slice(paramSet.names))
		if (fp.string.size(paramName) > 0)
			cast(void) fp.dynarray.pushBack(scanner.boundStack, fp.string.slice(paramName));
	foreach (ref cap; fp.dynarray.slice(capturesOut))
		if (fp.string.size(cap.name) > 0)
			cast(void) fp.dynarray.pushBack(scanner.boundStack, fp.string.slice(cap.name));
	scanFreeIdents(state, header.bodyNode, scanner, 0);

	foreach (ident; fp.dynarray.slice(scanner.freeIdents)) {
		if (isAlreadyCaptured(ident, fp.dynarray.slice(capturesOut))) continue;
		const sym = findEnclosingLocalForCapture(state, ident);
		if (sym is null) continue;
		ParsedCaptureSpec synth;
		const copy = fp.string.clone(ident);
		if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory recording implicit lambda capture");
		synth.name = cast(fp.string.String) copy.get;
		synth.isRef = true;
		scope(exit) fp.string.free(synth.name);
		if (!resolveOneCapture(state, synth, header, capturesOut, initExprsOut, flagsOut, depth))
			return false;
	}
	return true;
}

private bool isAlreadyCaptured(const(char)[] ident, const(creek.emit_state.LambdaCaptureDesc)[] existing) {
	foreach (ref cap; existing)
		if (fp.string.slice(cap.name) == ident) return true;
	return false;
}

private struct FreeIdentScanner {
	fp.dynarray.DynamicArray!(const(char)[]) boundStack;
	fp.dynarray.DynamicArray!(const(char)[]) freeIdents;
}

private void freeFreeIdentScanner(ref FreeIdentScanner scanner) {
	fp.dynarray.free(scanner.boundStack);
	fp.dynarray.free(scanner.freeIdents);
}

private bool scannerIsBound(ref const FreeIdentScanner scanner, const(char)[] name) {
	foreach (bound; fp.dynarray.slice(scanner.boundStack))
		if (bound == name) return true;
	return false;
}

private void scannerRecordFree(ref FreeIdentScanner scanner, const(char)[] name) {
	if (name.length == 0 || scannerIsBound(scanner, name)) return;
	foreach (existing; fp.dynarray.slice(scanner.freeIdents))
		if (existing == name) return;
	cast(void) fp.dynarray.pushBack(scanner.freeIdents, name);
}

private const(char)[] findDeclaratorIdentName(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth = 0) @trusted {
	if (declNode == ecrs.registry.invalidEntity || depth >= 16) return null;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, declNode).ruleId;
	if (rule == rules.directDeclarator) {
		immutable qualNode = creek.emit_types.findDirectChild(state, declNode, rules.qualifiedIdentifier);
		if (qualNode != ecrs.registry.invalidEntity)
			return creek.emit_types.cstTrimmedText(state, qualNode);
		immutable idNode = creek.emit_types.findDirectChild(state, declNode, rules.identifier);
		if (idNode != ecrs.registry.invalidEntity)
			return creek.emit_types.cstTrimmedText(state, idNode);
	}
	foreach (child; parse.cst.childrenOf(*state.store, declNode)) {
		immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (cRule == rules.arrayDeclaratorSuffix || cRule == rules.functionDeclaratorSuffix || cRule == rules.parameterTypeList)
			continue;
		const found = findDeclaratorIdentName(state, child, depth + 1);
		if (found.length > 0) return found;
	}
	return null;
}

// bounded: `16`, collecting identifier names bound by a pattern or `or`/`error defer` binding CST subtree
private void collectBoundPatternNames(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(const(char)[]) output, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.orErrorBind) {
		const dName = findDeclaratorIdentName(state, node);
		if (dName.length > 0) {
			cast(void) fp.dynarray.pushBack(output, dName);
			return;
		}
		immutable idNode = creek.emit_types.findDirectChild(state, node, rules.identifier);
		if (idNode != ecrs.registry.invalidEntity)
			cast(void) fp.dynarray.pushBack(output, creek.emit_types.cstTrimmedText(state, idNode));
		return;
	}
	if (rule == rules.structFieldPattern) {
		immutable subList = creek.emit_types.findDirectChild(state, node, rules.switchPatternList);
		if (subList == ecrs.registry.invalidEntity) {
			immutable idNode = creek.emit_types.findDirectChild(state, node, rules.identifier);
			if (idNode != ecrs.registry.invalidEntity)
				cast(void) fp.dynarray.pushBack(output, creek.emit_types.cstTrimmedText(state, idNode));
		} else {
			collectBoundPatternNames(state, subList, output, depth + 1);
		}
		return;
	}
	if (rule == rules.variantPattern) {
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (cRule == rules.structPattern || cRule == rules.switchPatternList)
				collectBoundPatternNames(state, child, output, depth + 1);
		}
		return;
	}
	if (rule == rules.scalarPattern || rule == rules.typePattern) {
		const raw = creek.emit_types.cstTrimmedText(state, node);
		if (raw.length == 0 || raw == "_" || raw == "true" || raw == "false" || raw == "nullptr" || raw[0] == '.' || fp.string.contains(raw, "::"))
			return;
		size_t end = raw.length;
		size_t start = end;
		while (start > 0 && ((raw[start - 1] >= 'a' && raw[start - 1] <= 'z') || (raw[start - 1] >= 'A' && raw[start - 1] <= 'Z') || (raw[start - 1] >= '0' && raw[start - 1] <= '9') || raw[start - 1] == '_'))
			--start;
		if (start < end && ((raw[start] >= 'a' && raw[start] <= 'z') || (raw[start] >= 'A' && raw[start] <= 'Z') || raw[start] == '_')) {
			const candidate = raw[start .. end];
			if (candidate != "_" && candidate != "const" && candidate != "auto" && candidate != "true" && candidate != "false" && candidate != "nullptr")
				cast(void) fp.dynarray.pushBack(output, candidate);
		}
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectBoundPatternNames(state, child, output, depth + 1);
}

private const(creek.emit_state.SymbolEntry)* findEnclosingLocalForCapture(ref const creek.emit_state.EmitState state, const(char)[] name) {
	immutable scopeCount = fp.dynarray.size(state.scopes);
	if (scopeCount <= 1) return null;
	immutable floor = state.lambdaScopeFloor > 1 ? state.lambdaScopeFloor : 1;
	for (size_t index = scopeCount; index > floor; --index) {
		const frame = &state.scopes[index - 1];
		foreach (ref sym; fp.dynarray.slice(frame.symbols)) {
			if (fp.string.slice(sym.name) != name) continue;
			if (sym.kind == creek.emit_state.SymbolKind.localSlot
				|| (sym.kind == creek.emit_state.SymbolKind.globalSlot && sym.isStatic))
				return &sym;
			return null;
		}
	}
	return null;
}

private void scanRangeHeaderFreeIdents(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId rangeHeaderNode, ref FreeIdentScanner scanner, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable iterable = creek.emit_types.findDirectChild(state, rangeHeaderNode, rules.rangeIterable);
	if (iterable != ecrs.registry.invalidEntity)
		scanFreeIdents(state, iterable, scanner, depth + 1);
	immutable pat = creek.emit_types.findDirectChild(state, rangeHeaderNode, rules.structPattern);
	if (pat != ecrs.registry.invalidEntity)
		collectBoundPatternNames(state, pat, scanner.boundStack);
	immutable declaration = creek.emit_types.findDirectChild(state, rangeHeaderNode, rules.declarator);
	const dName = findDeclaratorIdentName(state, declaration);
	if (dName.length > 0) cast(void) fp.dynarray.pushBack(scanner.boundStack, dName);
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning free variable uses in a lambda body with lexical scoping
private void scanFreeIdents(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref FreeIdentScanner scanner, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.blockExpression || rule == rules.iterationStatement) {
		immutable saved = fp.dynarray.size(scanner.boundStack);
		scope(exit) cast(void) fp.dynarray.resize(scanner.boundStack, saved);
		foreach (child; parse.cst.childrenOf(*state.store, node))
			scanFreeIdents(state, child, scanner, depth + 1);
		return;
	}
	if (rule == rules.selectionStatement) { scanSelectionFreeIdents(state, node, scanner, depth + 1); return; }
	if (rule == rules.initDeclarator) { scanInitDeclaratorFreeIdents(state, node, scanner, depth + 1); return; }
	if (rule == rules.destructuringDeclaration) {
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.structPattern)
				scanFreeIdents(state, child, scanner, depth + 1);
		}
		immutable pat = creek.emit_types.findDirectChild(state, node, rules.structPattern);
		if (pat != ecrs.registry.invalidEntity) collectBoundPatternNames(state, pat, scanner.boundStack);
		return;
	}
	if (rule == rules.forRangeHeader) { scanRangeHeaderFreeIdents(state, node, scanner, depth + 1); return; }
	if (rule == rules.patternSwitchArm || rule == rules.orStep || rule == rules.deferStatement) {
		immutable saved = fp.dynarray.size(scanner.boundStack);
		scope(exit) cast(void) fp.dynarray.resize(scanner.boundStack, saved);
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (cRule == rules.switchPatternList || cRule == rules.orErrorBind || cRule == rules.errorDeferPrefix)
				collectBoundPatternNames(state, child, scanner.boundStack);
			else
				scanFreeIdents(state, child, scanner, depth + 1);
		}
		return;
	}
	if (rule == rules.lambdaExpression) { scanNestedLambdaFreeIdents(state, node, scanner, depth + 1); return; }
	if (rule == rules.postfixSuffix) {
		const raw = creek.emit_types.cstTrimmedText(state, node);
		if (fp.string.startsWith(raw, ".") || fp.string.startsWith(raw, "->") || fp.string.startsWith(raw, "?.") || fp.string.startsWith(raw, "?->"))
			return;
	}
	if (rule == rules.primaryExpression) {
		const kids = parse.cst.childrenOf(*state.store, node);
		if (kids.length == 1) {
			immutable childRule = parse.cst.syntaxNodeOf(*state.store, kids[0]).ruleId;
			if (childRule == rules.identifier || childRule == rules.qualifiedIdentifier) {
				const identText = creek.emit_types.cstTrimmedText(state, kids[0]);
				if (identText.length > 0 && !fp.string.contains(identText, "::"))
					scannerRecordFree(scanner, identText);
				return;
			}
		}
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		scanFreeIdents(state, child, scanner, depth + 1);
}

private void scanInitDeclaratorFreeIdents(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId initDeclNode, ref FreeIdentScanner scanner, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	const(char)[] declName;
	foreach (child; parse.cst.childrenOf(*state.store, initDeclNode)) {
		immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (cRule == rules.declarator) {
			declName = findDeclaratorIdentName(state, child);
			scanDeclaratorArrayExprs(state, child, scanner, depth + 1);
		} else {
			scanFreeIdents(state, child, scanner, depth + 1);
		}
	}
	if (declName.length > 0)
		cast(void) fp.dynarray.pushBack(scanner.boundStack, declName);
}

// bounded: `16`, scanning VLA/array size expressions inside a `declarator`
private void scanDeclaratorArrayExprs(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref FreeIdentScanner scanner, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.arrayDeclaratorSuffix) {
		scanFreeIdents(state, node, scanner, depth + 1);
		return;
	}
	if (rule == rules.functionDeclaratorSuffix || rule == rules.parameterTypeList)
		return;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		scanDeclaratorArrayExprs(state, child, scanner, depth + 1);
}

private void scanSelectionFreeIdents(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId selNode, ref FreeIdentScanner scanner, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable savedAll = fp.dynarray.size(scanner.boundStack);
	scope(exit) cast(void) fp.dynarray.resize(scanner.boundStack, savedAll);
	size_t patBindFloor = fp.pointer.notFound;
	size_t branchIdx = 0;
	foreach (child; parse.cst.childrenOf(*state.store, selNode)) {
		immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (cRule == rules.patternCond) {
			foreach (sub; parse.cst.childrenOf(*state.store, child)) {
				if (parse.cst.syntaxNodeOf(*state.store, sub).ruleId != rules.switchPatternList)
					scanFreeIdents(state, sub, scanner, depth + 1);
			}
			patBindFloor = fp.dynarray.size(scanner.boundStack);
			immutable patList = creek.emit_types.findDirectChild(state, child, rules.switchPatternList);
			if (patList != ecrs.registry.invalidEntity)
				collectBoundPatternNames(state, patList, scanner.boundStack);
		} else if (cRule == rules.statement || cRule == rules.blockExpression || cRule == rules.unlabeledStatement) {
			if (branchIdx > 0 && patBindFloor != fp.pointer.notFound)
				cast(void) fp.dynarray.resize(scanner.boundStack, patBindFloor);
			scanFreeIdents(state, child, scanner, depth + 1);
			++branchIdx;
		} else {
			scanFreeIdents(state, child, scanner, depth + 1);
		}
	}
}

private void scanNestedLambdaFreeIdents(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId lamNode, ref FreeIdentScanner scanner, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable saved = fp.dynarray.size(scanner.boundStack);
	scope(exit) cast(void) fp.dynarray.resize(scanner.boundStack, saved);
	bool hasDefaultRef = false;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, lamNode)) {
		immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (cRule == rules.lambdaCaptureList) {
			foreach (item; parse.cst.childrenOf(*state.store, child)) {
				if (parse.cst.syntaxNodeOf(*state.store, item).ruleId != rules.lambdaCaptureItem) continue;
				const raw = creek.emit_types.cstTrimmedText(state, item);
				if (raw == "&") { hasDefaultRef = true; continue; }
				immutable initExpr = creek.emit_types.findDirectChild(state, item, rules.assignmentExpression);
				immutable idNode = creek.emit_types.findDirectChild(state, item, rules.identifier);
				if (initExpr != ecrs.registry.invalidEntity) {
					scanFreeIdents(state, initExpr, scanner, depth + 1);
				} else if (idNode != ecrs.registry.invalidEntity) {
					scannerRecordFree(scanner, creek.emit_types.cstTrimmedText(state, idNode));
				}
				if (idNode != ecrs.registry.invalidEntity)
					cast(void) fp.dynarray.pushBack(scanner.boundStack, creek.emit_types.cstTrimmedText(state, idNode));
			}
		} else if (cRule == rules.lambdaSelfName) {
			const sName = creek.emit_types.cstTrimmedText(state, child);
			if (sName.length > 0) cast(void) fp.dynarray.pushBack(scanner.boundStack, sName);
		} else if (cRule == rules.functionDeclaratorSuffix) {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) pDecls;
			scope(exit) fp.dynarray.free(pDecls);
			collectParamDecls(state, child, pDecls, 0);
			foreach (pd; fp.dynarray.slice(pDecls)) {
				immutable declaration = creek.emit_types.findDirectChild(state, pd, rules.declarator);
				const pName = findDeclaratorIdentName(state, declaration);
				if (pName.length > 0) cast(void) fp.dynarray.pushBack(scanner.boundStack, pName);
			}
		} else if (cRule == rules.lambdaBody) {
			bodyNode = child;
		}
	}
	if (hasDefaultRef && bodyNode != ecrs.registry.invalidEntity)
		scanFreeIdents(state, bodyNode, scanner, depth + 1);
}

private bool resolveOneCapture(ref creek.emit_state.EmitState state, ref const ParsedCaptureSpec spec, ref const ParsedLambdaHeader header, ref fp.dynarray.DynamicArray!(creek.emit_state.LambdaCaptureDesc) capturesOut, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initExprsOut, ref CaptureAnalysisFlags flagsOut, size_t depth) @trusted {
	const nameSlice = fp.string.slice(spec.name);
	foreach (ref existing; fp.dynarray.slice(capturesOut))
		if (fp.string.slice(existing.name) == nameSlice)
			return creek.emit_state.failEmit(state, "duplicate variable in lambda capture list");

	creek.types.TypeId capturedType = creek.types.invalidType;
	bool outerIsConst = false;
	bool outerIsLocal = false;
	if (spec.initExprNode != ecrs.registry.invalidEntity) {
		capturedType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, spec.initExprNode, depth + 1));
		if (capturedType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "cannot deduce type for lambda init-capture");
	} else {
		const sym = creek.emit_state.lookupSymbol(state, nameSlice);
		if (sym is null)
			return creek.emit_state.failEmit(state, "unknown variable in lambda capture list");
		if (sym.kind != creek.emit_state.SymbolKind.localSlot && sym.kind != creek.emit_state.SymbolKind.globalSlot)
			return creek.emit_state.failEmit(state, "lambda capture must name a variable");
		capturedType = spec.isRef ? sym.typeId : creek.emit_types.decayType(*state.types, sym.typeId);
		outerIsConst = sym.isConst;
		outerIsLocal = sym.kind == creek.emit_state.SymbolKind.localSlot && !sym.isStatic;
	}

	bool captureIsMutable = false;
	if (spec.isRef) {
		captureIsMutable = !spec.isExplicitConst && !outerIsConst;
		if (outerIsLocal) flagsOut.capturesLocalRef = true;
	} else {
		immutable isPointerCapture = creek.types.typeOf(*state.types, capturedType).kind == creek.types.TypeKind.pointer;
		captureIsMutable = computeByValueCaptureMutability(state, spec, header, nameSlice, outerIsConst, isPointerCapture);
		if (captureIsMutable) flagsOut.hasMutableByValue = true;
	}

	creek.emit_state.LambdaCaptureDesc captureDesc;
	const copy = fp.string.clone(nameSlice);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory copying capture descriptor");
	captureDesc.name = cast(fp.string.String) copy.get;
	captureDesc.valueType = capturedType;
	captureDesc.fieldIndex = fp.dynarray.size(capturesOut);
	captureDesc.isRef = spec.isRef;
	captureDesc.isConst = !captureIsMutable;
	if (!fp.dynarray.pushBack(initExprsOut, spec.initExprNode) || !fp.dynarray.pushBack(capturesOut, captureDesc)) {
		fp.string.free(captureDesc.name);
		return creek.emit_state.failEmit(state, "out of memory appending lambda capture");
	}
	return true;
}

private bool computeByValueCaptureMutability(ref const creek.emit_state.EmitState state, ref const ParsedCaptureSpec spec, ref const ParsedLambdaHeader header, const(char)[] nameSlice, bool outerIsConst, bool isPointerCapture) @trusted {
	if (spec.isExplicitConst) return false;
	if (outerIsConst) return false;
	return nodeMutatesIdentifier(state, header.bodyNode, nameSlice, isPointerCapture, 0);
}

private const(char)[] stripOuterParens(const(char)[] text) @safe {
	auto current = text;
	while (current.length >= 2 && current[0] == '(' && current[$ - 1] == ')') {
		size_t parenDepth = 0;
		bool wrapsWhole = true;
		foreach (index, character; current) {
			if (character == '(') ++parenDepth;
			else if (character == ')') {
				if (parenDepth == 0) { wrapsWhole = false; break; }
				--parenDepth;
				if (parenDepth == 0 && index + 1 < current.length) { wrapsWhole = false; break; }
			}
		}
		if (!wrapsWhole || parenDepth != 0) break;
		current = current[1 .. $ - 1];
		while (current.length > 0 && (current[0] == ' ' || current[0] == '\t' || current[0] == '\n' || current[0] == '\r'))
			current = current[1 .. $];
		while (current.length > 0 && (current[$ - 1] == ' ' || current[$ - 1] == '\t' || current[$ - 1] == '\n' || current[$ - 1] == '\r'))
			current = current[0 .. $ - 1];
	}
	return current;
}

private bool textTargetsIdentifier(const(char)[] rawText, const(char)[] ident, bool isPointerCapture) @safe {
	const text = stripOuterParens(rawText);
	if (text == ident) return true;
	if (isPointerCapture) return false;
	if (!fp.string.startsWith(text, ident) || text.length <= ident.length) return false;
	immutable nextChar = text[ident.length];
	return nextChar == '.' || nextChar == '[' || (nextChar == '-' && text.length > ident.length + 1 && text[ident.length + 1] == '>');
}

private bool namesListContains(const(const(char)[])[] names, const(char)[] ident) @safe {
	foreach (name; names)
		if (name == ident) return true;
	return false;
}

// bounded: `16`, collecting `init_declarator` nodes under a `declaration` (descending through `init_declarator_list`)
private void collectDeclInitDecls(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (cRule == rules.initDeclarator)
			cast(void) fp.dynarray.pushBack(output, child);
		else if (cRule != rules.declarationSpecifiers && cRule != rules.initializer)
			collectDeclInitDecls(state, child, output, depth + 1);
	}
}

private bool blockMutatesIdent(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, const(char)[] ident, bool isPointerCapture, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		ecrs.registry.EntityId item = child;
		if (parse.cst.syntaxNodeOf(*state.store, item).ruleId == rules.blockItem) {
			const itemKids = parse.cst.childrenOf(*state.store, item);
			if (itemKids.length == 1) item = itemKids[0];
		}
		immutable itemRule = parse.cst.syntaxNodeOf(*state.store, item).ruleId;
		if (itemRule == rules.declaration) {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
			scope(exit) fp.dynarray.free(initDecls);
			collectDeclInitDecls(state, item, initDecls);
			foreach (sub; fp.dynarray.slice(initDecls)) {
				const dName = findDeclaratorIdentName(state, creek.emit_types.findDirectChild(state, sub, rules.declarator));
				foreach (part; parse.cst.childrenOf(*state.store, sub)) {
					if (parse.cst.syntaxNodeOf(*state.store, part).ruleId != rules.declarator
						&& nodeMutatesIdentifier(state, part, ident, isPointerCapture, depth + 1))
						return true;
				}
				if (dName == ident) return false;
			}
			continue;
		}
		if (itemRule == rules.destructuringDeclaration) {
			foreach (sub; parse.cst.childrenOf(*state.store, item)) {
				if (parse.cst.syntaxNodeOf(*state.store, sub).ruleId != rules.structPattern
					&& nodeMutatesIdentifier(state, sub, ident, isPointerCapture, depth + 1))
					return true;
			}
			fp.dynarray.DynamicArray!(const(char)[]) bound;
			scope(exit) fp.dynarray.free(bound);
			collectBoundPatternNames(state, creek.emit_types.findDirectChild(state, item, rules.structPattern), bound);
			if (namesListContains(fp.dynarray.slice(bound), ident)) return false;
			continue;
		}
		if (nodeMutatesIdentifier(state, item, ident, isPointerCapture, depth + 1))
			return true;
	}
	return false;
}

private bool nestedLambdaMutatesIdent(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId lamNode, const(char)[] ident, bool isPointerCapture, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	bool hasDefaultRef = false;
	bool shadowed = false;
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, lamNode)) {
		immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (cRule == rules.lambdaCaptureList) {
			foreach (item; parse.cst.childrenOf(*state.store, child)) {
				if (parse.cst.syntaxNodeOf(*state.store, item).ruleId != rules.lambdaCaptureItem) continue;
				const raw = creek.emit_types.cstTrimmedText(state, item);
				if (raw == "&") { hasDefaultRef = true; continue; }
				immutable initExpr = creek.emit_types.findDirectChild(state, item, rules.assignmentExpression);
				immutable idNode = creek.emit_types.findDirectChild(state, item, rules.identifier);
				if (initExpr != ecrs.registry.invalidEntity) {
					if (nodeMutatesIdentifier(state, initExpr, ident, isPointerCapture, depth + 1)) return true;
				} else if (idNode != ecrs.registry.invalidEntity && creek.emit_types.cstTrimmedText(state, idNode) == ident && fp.string.contains(raw, "&")) {
					return true;
				}
				if (idNode != ecrs.registry.invalidEntity && creek.emit_types.cstTrimmedText(state, idNode) == ident)
					shadowed = true;
			}
		} else if (cRule == rules.lambdaSelfName && creek.emit_types.cstTrimmedText(state, child) == ident) {
			shadowed = true;
		} else if (cRule == rules.functionDeclaratorSuffix) {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) pDecls;
			scope(exit) fp.dynarray.free(pDecls);
			collectParamDecls(state, child, pDecls, 0);
			foreach (pd; fp.dynarray.slice(pDecls))
				if (findDeclaratorIdentName(state, creek.emit_types.findDirectChild(state, pd, rules.declarator)) == ident)
					shadowed = true;
		} else if (cRule == rules.lambdaBody) {
			bodyNode = child;
		}
	}
	return hasDefaultRef && !shadowed && bodyNode != ecrs.registry.invalidEntity
		&& nodeMutatesIdentifier(state, bodyNode, ident, isPointerCapture, depth + 1);
}

private bool scopedClauseMutatesIdent(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(char)[] ident, bool isPointerCapture, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.patternSwitchArm || rule == rules.orStep || rule == rules.deferStatement) {
		fp.dynarray.DynamicArray!(const(char)[]) bound;
		scope(exit) fp.dynarray.free(bound);
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (cRule == rules.switchPatternList || cRule == rules.orErrorBind || cRule == rules.errorDeferPrefix)
				collectBoundPatternNames(state, child, bound);
		}
		if (namesListContains(fp.dynarray.slice(bound), ident)) return false;
	} else if (rule == rules.iterationStatement) {
		foreach (child; parse.cst.childrenOf(*state.store, node)) {
			immutable cRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (cRule == rules.forRangeHeader) {
				if (nodeMutatesIdentifier(state, creek.emit_types.findDirectChild(state, child, rules.rangeIterable), ident, isPointerCapture, depth + 1))
					return true;
				fp.dynarray.DynamicArray!(const(char)[]) bound;
				scope(exit) fp.dynarray.free(bound);
				collectBoundPatternNames(state, creek.emit_types.findDirectChild(state, child, rules.structPattern), bound);
				const dName = findDeclaratorIdentName(state, creek.emit_types.findDirectChild(state, child, rules.declarator));
				if (dName == ident || namesListContains(fp.dynarray.slice(bound), ident)) return false;
				continue;
			}
			if (cRule == rules.forHeader) {
				immutable fInit = creek.emit_types.findDirectChild(state, child, rules.forInit);
				if (fInit != ecrs.registry.invalidEntity) {
					fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
					scope(exit) fp.dynarray.free(initDecls);
					collectDeclInitDecls(state, fInit, initDecls);
					if (fp.dynarray.size(initDecls) > 0) {
						foreach (sub; fp.dynarray.slice(initDecls)) {
							foreach (part; parse.cst.childrenOf(*state.store, sub)) {
								if (parse.cst.syntaxNodeOf(*state.store, part).ruleId != rules.declarator
									&& nodeMutatesIdentifier(state, part, ident, isPointerCapture, depth + 1))
									return true;
							}
							if (findDeclaratorIdentName(state, creek.emit_types.findDirectChild(state, sub, rules.declarator)) == ident)
								return false;
						}
						continue;
					}
				}
			}
			if (nodeMutatesIdentifier(state, child, ident, isPointerCapture, depth + 1)) return true;
		}
		return false;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (nodeMutatesIdentifier(state, child, ident, isPointerCapture, depth + 1)) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether an explicit capture is mutated inside a lambda body
private bool nodeMutatesIdentifier(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(char)[] ident, bool isPointerCapture, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return false;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.blockExpression)
		return blockMutatesIdent(state, node, ident, isPointerCapture, depth + 1);
	if (rule == rules.lambdaExpression)
		return nestedLambdaMutatesIdent(state, node, ident, isPointerCapture, depth + 1);
	if (rule == rules.patternSwitchArm || rule == rules.orStep || rule == rules.deferStatement || rule == rules.iterationStatement)
		return scopedClauseMutatesIdent(state, node, ident, isPointerCapture, depth + 1);
	const children = parse.cst.childrenOf(*state.store, node);
	if (rule == rules.assignmentExpression && children.length == 3) {
		if (textTargetsIdentifier(creek.emit_types.cstTrimmedText(state, children[0]), ident, isPointerCapture)) return true;
	} else if (rule == rules.unaryExpression && children.length >= 1) {
		const raw = creek.emit_types.cstTrimmedText(state, node);
		if ((fp.string.startsWith(raw, "++") || fp.string.startsWith(raw, "--") || fp.string.startsWith(raw, "&"))
			&& textTargetsIdentifier(creek.emit_types.cstTrimmedText(state, children[$ - 1]), ident, isPointerCapture))
			return true;
	} else if (rule == rules.postfixExpression && children.length >= 2) {
		const headText = creek.emit_types.cstTrimmedText(state, children[0]);
		const lastText = creek.emit_types.cstTrimmedText(state, children[$ - 1]);
		if (textTargetsIdentifier(headText, ident, isPointerCapture)) {
			if ((lastText == "++" || lastText == "--") && (!isPointerCapture || children.length == 2))
				return true;
			if (!isPointerCapture) {
				foreach (suf; children[1 .. $])
					if (fp.string.startsWith(creek.emit_types.cstTrimmedText(state, suf), "->"))
						return true;
			}
		}
	}
	foreach (child; children)
		if (nodeMutatesIdentifier(state, child, ident, isPointerCapture, depth + 1)) return true;
	return false;
}


// --- internal helpers: closure env synthesis & DOIR emission -----------------

private size_t ensureLambdaClosureSite(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lambdaNode, size_t depth) @trusted {
	immutable fnInstanceId = state.currentFnInstanceId;
	foreach (index, ref cached; fp.dynarray.slice(state.lambdaSiteCache)) {
		if (cached.lambdaNode == lambdaNode && cached.cstRoot == state.cstRoot && cached.fnInstanceId == fnInstanceId) {
			if (!cached.operatorEmitted && !state.deducingReturnType) {
				if (!materializeDeferredLambdaSite(state, index, depth)) return fp.pointer.notFound;
			}
			return index;
		}
	}

	ParsedLambdaHeader header;
	scope(exit) freeParsedLambdaHeader(header);
	if (!parseLambdaHeader(state, lambdaNode, header)) return fp.pointer.notFound;

	LambdaParamSet paramSet;
	scope(exit) freeLambdaParamSet(paramSet);
	if (!parseLambdaParameters(state, header.paramsSuffixNode, paramSet, depth + 1)) return fp.pointer.notFound;

	fp.dynarray.DynamicArray!(creek.emit_state.LambdaCaptureDesc) captures;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initExprs;
	CaptureAnalysisFlags captureFlags;
	if (!resolveLambdaCaptures(state, header, paramSet, captures, initExprs, captureFlags, depth + 1)) {
		freeCaptureList(captures);
		fp.dynarray.free(initExprs);
		return fp.pointer.notFound;
	}

	immutable hasSelf = fp.string.size(header.selfName) > 0;
	immutable explicitRet = resolveLambdaReturnTypeNode(state, header.returnTypeNode, hasSelf, depth + 1);
	if (state.failed) {
		freeCaptureList(captures);
		fp.dynarray.free(initExprs);
		return fp.pointer.notFound;
	}

	immutable isMutable = captureFlags.hasMutableByValue;
	immutable isCaptureless = fp.dynarray.size(captures) == 0;
	immutable envType = synthesizeLambdaEnvRecord(state, fp.dynarray.slice(captures), isCaptureless, isMutable, captureFlags.capturesLocalRef);
	if (envType == creek.types.invalidType) {
		freeCaptureList(captures);
		fp.dynarray.free(initExprs);
		return fp.pointer.notFound;
	}

	immutable ok = paramSet.isGeneric
		? registerGenericLambdaOperator(state, lambdaNode, envType, explicitRet, header, paramSet, fp.dynarray.slice(captures), isMutable)
		: emitConcreteLambdaOperator(state, envType, explicitRet, header, paramSet, fp.dynarray.slice(captures), isCaptureless, isMutable);
	if (!ok) {
		freeCaptureList(captures);
		fp.dynarray.free(initExprs);
		return fp.pointer.notFound;
	}

	creek.emit_state.LambdaSiteCacheEntry site;
	site.lambdaNode = lambdaNode;
	site.cstRoot = state.cstRoot;
	site.fnInstanceId = fnInstanceId;
	site.envType = envType;
	site.captures = captures;
	site.initExprNodes = initExprs;
	site.operatorEmitted = paramSet.isGeneric || !state.deducingReturnType;
	immutable siteIndex = fp.dynarray.size(state.lambdaSiteCache);
	if (!fp.dynarray.pushBack(state.lambdaSiteCache, site)) {
		freeCaptureList(site.captures);
		fp.dynarray.free(site.initExprNodes);
		cast(void) creek.emit_state.failEmit(state, "out of memory caching lambda closure site");
		return fp.pointer.notFound;
	}
	return siteIndex;
}

private bool materializeDeferredLambdaSite(ref creek.emit_state.EmitState state, size_t siteIndex, size_t depth) @trusted {
	immutable lambdaNode = state.lambdaSiteCache[siteIndex].lambdaNode;
	immutable envType = state.lambdaSiteCache[siteIndex].envType;
	ParsedLambdaHeader header;
	scope(exit) freeParsedLambdaHeader(header);
	if (!parseLambdaHeader(state, lambdaNode, header)) return false;
	LambdaParamSet paramSet;
	scope(exit) freeLambdaParamSet(paramSet);
	if (!parseLambdaParameters(state, header.paramsSuffixNode, paramSet, depth + 1)) return false;
	immutable hasSelf = fp.string.size(header.selfName) > 0;
	immutable explicitRet = resolveLambdaReturnTypeNode(state, header.returnTypeNode, hasSelf, depth + 1);
	if (state.failed) return false;
	immutable isCaptureless = creek.types.typeOf(*state.types, envType).lambdaCaptureless;
	immutable isMutable = creek.types.typeOf(*state.types, envType).lambdaMutable;
	if (!emitConcreteLambdaOperator(state, envType, explicitRet, header, paramSet, fp.dynarray.slice(state.lambdaSiteCache[siteIndex].captures), isCaptureless, isMutable))
		return false;
	state.lambdaSiteCache[siteIndex].operatorEmitted = true;
	return true;
}

private void freeCaptureList(ref fp.dynarray.DynamicArray!(creek.emit_state.LambdaCaptureDesc) captures) {
	foreach (ref item; fp.dynarray.slice(captures))
		fp.string.free(item.name);
	fp.dynarray.free(captures);
}

private creek.types.TypeId synthesizeLambdaEnvRecord(ref creek.emit_state.EmitState state, const(creek.emit_state.LambdaCaptureDesc)[] captures, bool isCaptureless, bool isMutable, bool capturesLocalRef) @trusted {
	immutable envTagId = creek.emit_state.freshName(state, "_ck_lambda_env_");
	const envTag = doir.core.strings.text(*state.strings, envTagId);
	immutable envType = creek.types.createRecord(*state.types, creek.types.RecordKind.struct_, envTag);
	if (envType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating lambda closure type");
		return creek.types.invalidType;
	}
	state.types.entries[envType].ownerNamespace = state.currentNamespace;
	foreach (ref cap; captures) {
		immutable fieldType = cap.isRef
			? creek.types.makePointer(*state.types, cap.valueType, cap.isConst ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none)
			: cap.valueType;
		immutable fieldMut = cap.isConst ? creek.types.FieldMutability.constant_ : creek.types.FieldMutability.mutable_;
		if (!creek.types.addRecordField(*state.types, envType, fp.string.slice(cap.name), fieldType, fieldMut)) {
			cast(void) creek.emit_state.failEmit(state, "out of memory adding lambda capture field");
			return creek.types.invalidType;
		}
	}
	creek.types.markRecordComplete(*state.types, envType);
	auto info = &state.types.entries[envType];
	info.specialRecord = creek.types.SpecialRecordKind.lambdaClosure;
	info.lambdaCaptureless = isCaptureless;
	info.lambdaMutable = isMutable;
	info.lambdaCapturesLocalRef = capturesLocalRef;
	info.lambdaOwnerFuncDepth = state.currentFuncDepth;

	immutable envDoir = creek.types.ensureDoirType(*state.types, envType, state.typesBlock, *state.strings);
	if (envDoir == doir.core.strings.refused) {
		cast(void) creek.emit_state.failEmit(state, "out of memory emitting lambda closure aggregate");
		return creek.types.invalidType;
	}
	if (!stampLambdaTargetComponent(state, envDoir, isCaptureless, isMutable))
		return creek.types.invalidType;
	immutable typeNs = creek.emit_ns.getOrCreateTypeNamespace(state, envType, state.currentNamespace, envTag);
	if (typeNs == fp.pointer.notFound) return creek.types.invalidType;
	creek.types.setTypeNamespace(*state.types, envType, typeNs);
	immutable aggBlockEnt = creek.types.typeOf(*state.types, envType).doirBlock;
	if (!creek.emit_ns.bindTypeNamespaceDoirBlock(state, typeNs, aggBlockEnt, doir.core.strings.text(*state.strings, envDoir)))
		return creek.types.invalidType;
	return envType;
}

private bool stampLambdaTargetComponent(ref creek.emit_state.EmitState state, doir.core.strings.StringId envDoir, bool isCaptureless, bool isMutable) @trusted {
	immutable capConst = creek.emit_state.freshName(state, "_c_lt_c_");
	immutable mutConst = creek.emit_state.freshName(state, "_c_lt_m_");
	immutable valName = creek.emit_state.freshName(state, "_c_lt_v_");
	immutable u8Doir = doir.core.strings.intern(*state.strings, "std.u8");
	immutable tagDoir = doir.core.strings.intern(*state.strings, "creek.lambda_target");
	if (doir.core.builders.pushConstant(state.rootBlock, capConst, u8Doir, doir.core.components.ast.integerConstant(isCaptureless ? 1UL : 0UL)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(state.rootBlock, mutConst, u8Doir, doir.core.components.ast.integerConstant(isMutable ? 1UL : 0UL)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `creek.lambda_target` fields");
	immutable doir.core.strings.StringId[2] ctorArgs = [capConst, mutConst];
	immutable doir.core.strings.StringId[3] setArgs = [envDoir, tagDoir, valName];
	if (doir.core.builders.pushCall(state.rootBlock, valName, tagDoir, tagDoir, ctorArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, tagDoir, doir.core.strings.intern(*state.strings, "std.attributes.set"), setArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory stamping `creek.lambda_target` component");
	return true;
}

private bool emitConcreteLambdaOperator(ref creek.emit_state.EmitState state, creek.types.TypeId envType, creek.types.TypeId explicitRet, ref const ParsedLambdaHeader header, ref const LambdaParamSet paramSet, const(creek.emit_state.LambdaCaptureDesc)[] captures, bool isCaptureless, bool isMutable) @trusted {
	immutable selfQuals = isMutable ? creek.types.PointerQualifiers.none : creek.types.PointerQualifiers.const_;
	immutable selfPtrType = creek.types.makePointer(*state.types, envType, selfQuals);
	fp.dynarray.DynamicArray!(creek.types.TypeId) fullParams;
	scope(exit) fp.dynarray.free(fullParams);
	fp.dynarray.DynamicArray!(fp.string.String) fullNames;
	scope(exit) {
		foreach (ref item; fp.dynarray.slice(fullNames)) fp.string.free(item);
		fp.dynarray.free(fullNames);
	}
	fp.dynarray.DynamicArray!bool fullConst;
	scope(exit) fp.dynarray.free(fullConst);
	if (!buildLambdaCallParamLists(selfPtrType, paramSet, fullParams, fullNames, fullConst))
		return creek.emit_state.failEmit(state, "out of memory building lambda parameter list");

	immutable stage = creek.types.FunctionStage.dual;
	immutable zeroParamPolicy = header.isComptime ? creek.types.ZeroParamStage.preserveDual : creek.types.ZeroParamStage.runtimeDefault;
	immutable varKind = paramSet.isVariadic ? creek.types.VariadicKind.variadic : creek.types.VariadicKind.fixed;
	const lambdaCtx = creek.emit_stmt.LambdaBodyContext(envType, captures, fp.string.slice(header.selfName), isMutable);

	immutable savedFnInst = state.currentFnInstanceId;
	state.currentFnInstanceId = state.nextFnInstanceId++;
	scope(exit) state.currentFnInstanceId = savedFnInst;

	creek.types.TypeId returnType = explicitRet;
	if (returnType == creek.types.invalidType) {
		immutable probeFnType = creek.types.makeFunction(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), fp.dynarray.slice(fullParams), varKind, stage, zeroParamPolicy);
		returnType = creek.emit_stmt.deduceLambdaReturnType(state, probeFnType, fp.dynarray.slice(fullNames), fp.dynarray.slice(fullConst), header.bodyNode, lambdaCtx);
		if (returnType == creek.types.invalidType) return false;
	}

	immutable callFnType = creek.types.makeFunction(*state.types, returnType, fp.dynarray.slice(fullParams), varKind, stage, zeroParamPolicy);
	immutable bareSigType = creek.types.makeFunction(*state.types, returnType, fp.dynarray.slice(paramSet.types), varKind, creek.types.FunctionStage.neverComptime);
	state.types.entries[envType].fnRefSignature = bareSigType;

	if (state.deducingReturnType)
		return registerLambdaOperatorSymbol(state, envType, doir.core.strings.unnamed, callFnType, ecrs.registry.invalidEntity, false, fp.pointer.notFound);

	immutable fnDoirType = creek.types.ensureDoirType(*state.types, callFnType, state.typesBlock, *state.strings);
	immutable opFnId = creek.emit_state.freshName(state, "_ck_lam_op_");
	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, opFnId, fnDoirType);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting lambda `operator()`");

	if (!registerLambdaOperatorSymbol(state, envType, opFnId, callFnType, fnBlock.block, false, fp.pointer.notFound))
		return false;

	immutable savedLambdaCount = state.currentFnLambdaCount;
	immutable lamDiscriminator = state.currentFnLambdaCount++;
	state.currentFnLambdaCount = 0;
	immutable bodyOk = creek.emit_stmt.emitLambdaFunctionBody(state, fnBlock, callFnType, fp.dynarray.slice(fullNames), fp.dynarray.slice(fullConst), header.bodyNode, lambdaCtx);
	state.currentFnLambdaCount = savedLambdaCount + 1;
	if (!bodyOk) return false;

	if (isCaptureless && !paramSet.isVariadic && !header.isComptime) {
		if (!emitCapturelessCThunk(state, envType, opFnId, bareSigType)) return false;
	}
	if (shouldApplyCxxLambdaMangling(state) && !header.isComptime) {
		if (!doir.core.builders.addFlags(*state.store, fnBlock.block, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory marking inline lambda Export");
		const mangleSpec = creek.emit_ns.CxxLambdaMangleSpec(
			opFnId, fnDoirType, callFnType, lamDiscriminator, state.currentNamespace,
			fp.string.slice(state.currentGlobalInitVar), !isMutable, explicitRet == creek.types.invalidType);
		if (!creek.emit_ns.applyCxxLambdaMangling(state, mangleSpec)) return false;
	}
	return true;
}

private bool shouldApplyCxxLambdaMangling(ref const creek.emit_state.EmitState state) {
	if (state.inLambda) return false;
	if (state.inFunction) return state.enclosingFn.isInline && !state.enclosingFn.isStatic && !state.enclosingFn.isUnmangled;
	return state.currentGlobalInitInline && fp.string.size(state.currentGlobalInitVar) > 0;
}

private bool buildLambdaCallParamLists(creek.types.TypeId selfPtrType, ref const LambdaParamSet paramSet, ref fp.dynarray.DynamicArray!(creek.types.TypeId) fullParams, ref fp.dynarray.DynamicArray!(fp.string.String) fullNames, ref fp.dynarray.DynamicArray!bool fullConst) {
	fp.string.String emptySelfName;
	if (!fp.dynarray.pushBack(fullParams, selfPtrType) || !fp.dynarray.pushBack(fullNames, emptySelfName) || !fp.dynarray.pushBack(fullConst, true))
		return false;
	foreach (index; 0 .. fp.dynarray.size(paramSet.types)) {
		const copy = fp.string.clone(fp.string.slice(paramSet.names[index]));
		if (copy.isNull) return false;
		auto owned = cast(fp.string.String) copy.get;
		if (!fp.dynarray.pushBack(fullParams, paramSet.types[index])
			|| !fp.dynarray.pushBack(fullConst, paramSet.isConst[index])
			|| !fp.dynarray.pushBack(fullNames, owned)) {
			fp.string.free(owned);
			return false;
		}
	}
	return true;
}

private bool registerLambdaOperatorSymbol(ref creek.emit_state.EmitState state, creek.types.TypeId envType, doir.core.strings.StringId opFnId, creek.types.TypeId callFnType, ecrs.registry.EntityId defEntity, bool isTemplate, size_t tmplIndex) @trusted {
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, envType);
	if (typeNs == 0 || typeNs >= fp.dynarray.size(state.namespaces))
		return creek.emit_state.failEmit(state, "lambda closure missing type namespace");

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone("operator()");
	const doirText = opFnId != doir.core.strings.unnamed ? doir.core.strings.text(*state.strings, opFnId) : "";
	const doirCopy = fp.string.clone(doirText);
	const rootCopy = fp.string.clone(doirText);
	if (nameCopy.isNull || doirCopy.isNull || rootCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		if (!rootCopy.isNull) { auto owned = cast(fp.string.String) rootCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering lambda `operator()`");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) doirCopy.get;
	entry.rootDoirName = cast(fp.string.String) rootCopy.get;
	entry.typeId = callFnType;
	entry.kind = isTemplate ? creek.emit_state.SymbolKind.templateFunction : creek.emit_state.SymbolKind.functionDecl;
	entry.ownerNamespace = typeNs;
	entry.methodRecordType = envType;
	entry.doirDefEntity = defEntity;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	entry.isLambdaTemplate = isTemplate;
	entry.lambdaTemplateIndex = tmplIndex;
	foreach (ref existing; fp.dynarray.slice(state.namespaces[typeNs].symbols)) {
		if (fp.string.slice(existing.name) == "operator()") {
			creek.emit_state.freeSymbolEntry(existing);
			existing = entry;
			return true;
		}
	}
	if (!fp.dynarray.pushBack(state.namespaces[typeNs].symbols, entry)) {
		creek.emit_state.freeSymbolEntry(entry);
		return creek.emit_state.failEmit(state, "out of memory storing lambda `operator()` in type namespace");
	}
	return true;
}

private bool emitCapturelessCThunk(ref creek.emit_state.EmitState state, creek.types.TypeId envType, doir.core.strings.StringId opFnId, creek.types.TypeId bareSigType) @trusted {
	immutable thunkDoirType = creek.types.ensureDoirType(*state.types, bareSigType, state.typesBlock, *state.strings);
	immutable thunkId = creek.emit_state.freshName(state, "_ck_lam_cptr_");
	auto thunkBlock = doir.core.builders.pushBlock(state.rootBlock, thunkId, thunkDoirType);
	if (thunkBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting captureless lambda C thunk");

	immutable envDoir = creek.types.ensureDoirType(*state.types, envType, state.typesBlock, *state.strings);
	immutable envPtrType = creek.types.makePointer(*state.types, envType, creek.types.PointerQualifiers.const_);
	immutable envPtrDoir = creek.types.ensureDoirType(*state.types, envPtrType, state.typesBlock, *state.strings);
	immutable dummySlot = creek.emit_state.freshName(state, "_cenv_");
	immutable doir.core.strings.StringId[1] allocArgs = [envDoir];
	if (doir.core.builders.pushCall(thunkBlock, dummySlot, envPtrDoir, doir.core.strings.intern(*state.strings, "std.stack.allocate"), allocArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting captureless env slot");

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	if (!fp.dynarray.pushBack(callArgs, dummySlot)) return false;
	const sigInfo = &creek.types.typeOf(*state.types, bareSigType);
	foreach (index; 0 .. fp.dynarray.size(sigInfo.parameters)) {
		fp.string.String paramName;
		scope(exit) fp.string.free(paramName);
		if (!fp.string.concatenate(paramName, "_p") || !fp.string.numbers.appendUnsigned(paramName, index)) return false;
		if (!fp.dynarray.pushBack(callArgs, doir.core.strings.intern(*state.strings, fp.string.slice(paramName)))) return false;
	}
	if (!emitForwardingReturnCall(state, thunkBlock, opFnId, sigInfo.inner, fp.dynarray.slice(callArgs)))
		return false;

	const thunkCopy = fp.string.clone(doir.core.strings.text(*state.strings, thunkId));
	if (thunkCopy.isNull) return creek.emit_state.failEmit(state, "out of memory saving captureless thunk name");
	fp.string.free(state.types.entries[envType].lambdaStaticThunkName);
	state.types.entries[envType].lambdaStaticThunkName = cast(fp.string.String) thunkCopy.get;
	return true;
}

private bool emitForwardingReturnCall(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId calleeId, creek.types.TypeId returnType, const(doir.core.strings.StringId)[] callArgs) @trusted {
	immutable isVoid = creek.types.typeOf(*state.types, returnType).kind == creek.types.TypeKind.void_;
	immutable deducedId = doir.core.strings.intern(*state.strings, "_");
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	if (isVoid) {
		immutable voidId = doir.core.strings.intern(*state.strings, "void");
		immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
		return doir.core.builders.pushCall(block, doir.core.strings.unnamed, voidId, calleeId, callArgs) != ecrs.registry.invalidEntity
			&& doir.core.builders.pushCall(block, doir.core.strings.unnamed, deducedId, retCallee, nothingArgs[]) != ecrs.registry.invalidEntity;
	}
	immutable retDoir = creek.types.ensureDoirType(*state.types, returnType, state.typesBlock, *state.strings);
	immutable callOut = creek.emit_state.freshName(state, "_lfw_");
	immutable doir.core.strings.StringId[1] retArgs = [callOut];
	return doir.core.builders.pushCall(block, callOut, retDoir, calleeId, callArgs) != ecrs.registry.invalidEntity
		&& doir.core.builders.pushCall(block, doir.core.strings.unnamed, deducedId, retCallee, retArgs[]) != ecrs.registry.invalidEntity;
}


// --- internal helpers: generic `auto`-param lambda templates -----------------

private bool registerGenericLambdaOperator(ref creek.emit_state.EmitState state, ecrs.registry.EntityId lambdaNode, creek.types.TypeId envType, creek.types.TypeId explicitRet, ref const ParsedLambdaHeader header, ref const LambdaParamSet paramSet, const(creek.emit_state.LambdaCaptureDesc)[] captures, bool isMutable) @trusted {
	creek.emit_state.LambdaTemplateInfo info;
	info.lambdaNode = lambdaNode;
	info.cstRoot = state.cstRoot;
	info.envType = envType;
	info.explicitReturnType = explicitRet;
	info.ownerNamespace = state.currentNamespace;
	info.isMutable = isMutable;
	info.isComptime = header.isComptime;
	const selfCopy = fp.string.clone(fp.string.slice(header.selfName));
	if (selfCopy.isNull) return creek.emit_state.failEmit(state, "out of memory storing generic lambda self name");
	info.selfName = cast(fp.string.String) selfCopy.get;

	foreach (ref cap; captures) {
		creek.emit_state.LambdaCaptureDesc cloned;
		cloned.valueType = cap.valueType;
		cloned.fieldIndex = cap.fieldIndex;
		cloned.isRef = cap.isRef;
		cloned.isConst = cap.isConst;
		const nameCopy = fp.string.clone(fp.string.slice(cap.name));
		if (nameCopy.isNull) {
			freeLambdaTemplateInfo(info);
			return creek.emit_state.failEmit(state, "out of memory cloning generic lambda capture");
		}
		cloned.name = cast(fp.string.String) nameCopy.get;
		if (!fp.dynarray.pushBack(info.captures, cloned)) {
			fp.string.free(cloned.name);
			freeLambdaTemplateInfo(info);
			return creek.emit_state.failEmit(state, "out of memory recording generic lambda capture");
		}
	}

	immutable tmplIndex = fp.dynarray.size(state.lambdaTemplates);
	if (!fp.dynarray.pushBack(state.lambdaTemplates, info)) {
		freeLambdaTemplateInfo(info);
		return creek.emit_state.failEmit(state, "out of memory registering generic lambda template");
	}

	immutable selfQuals = isMutable ? creek.types.PointerQualifiers.none : creek.types.PointerQualifiers.const_;
	immutable selfPtrType = creek.types.makePointer(*state.types, envType, selfQuals);
	fp.dynarray.DynamicArray!(creek.types.TypeId) fullParams;
	scope(exit) fp.dynarray.free(fullParams);
	if (!fp.dynarray.pushBack(fullParams, selfPtrType)) return false;
	foreach (ty; fp.dynarray.slice(paramSet.types))
		if (!fp.dynarray.pushBack(fullParams, ty)) return false;
	immutable placeholderRet = explicitRet != creek.types.invalidType ? explicitRet : creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable templateFnType = creek.types.makeFunction(*state.types, placeholderRet, fp.dynarray.slice(fullParams), paramSet.isVariadic ? creek.types.VariadicKind.variadic : creek.types.VariadicKind.fixed, creek.types.FunctionStage.dual);
	return registerLambdaOperatorSymbol(state, envType, doir.core.strings.unnamed, templateFnType, ecrs.registry.invalidEntity, true, tmplIndex);
}

private void freeLambdaTemplateInfo(ref creek.emit_state.LambdaTemplateInfo info) {
	fp.string.free(info.selfName);
	freeCaptureList(info.captures);
	info = creek.emit_state.LambdaTemplateInfo.init;
}

private bool buildLambdaSpecKey(size_t tmplIndex, const(creek.types.TypeId)[] argTypes, ref fp.string.String keyOut) {
	if (!fp.string.concatenate(keyOut, "lam") || !fp.string.numbers.appendUnsigned(keyOut, tmplIndex)) return false;
	foreach (ty; argTypes) {
		if (!fp.string.concatenate(keyOut, "_") || !fp.string.numbers.appendUnsigned(keyOut, cast(ulong) ty)) return false;
	}
	return true;
}

private bool recordLambdaSpecMemo(ref creek.emit_state.EmitState state, ecrs.registry.EntityId tmplNode, const(char)[] keySlice, doir.core.strings.StringId specFnId, creek.types.TypeId concreteFnType) {
	creek.emit_state.TemplateFnInstance memo;
	const keyCopy = fp.string.clone(keySlice);
	const doirCopy = fp.string.clone(doir.core.strings.text(*state.strings, specFnId));
	if (keyCopy.isNull || doirCopy.isNull) {
		if (!keyCopy.isNull) { auto owned = cast(fp.string.String) keyCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory memoizing generic lambda specialization");
	}
	memo.templateNode = tmplNode;
	memo.specKey = cast(fp.string.String) keyCopy.get;
	memo.doirName = cast(fp.string.String) doirCopy.get;
	memo.concreteFnType = concreteFnType;
	if (!fp.dynarray.pushBack(state.templateFnInstances, memo)) {
		fp.string.free(memo.specKey);
		fp.string.free(memo.doirName);
		return false;
	}
	return true;
}

private bool ensureGenericLambdaSpec(ref creek.emit_state.EmitState state, size_t tmplIndex, const(creek.types.TypeId)[] argTypes, ref doir.core.strings.StringId calleeIdOut, ref creek.types.TypeId concreteFnTypeOut, size_t depth) @trusted {
	const tmplNode = state.lambdaTemplates[tmplIndex].lambdaNode;
	fp.string.String key;
	scope(exit) fp.string.free(key);
	if (!buildLambdaSpecKey(tmplIndex, argTypes, key)) return false;
	const keySlice = fp.string.slice(key);
	foreach (ref inst; fp.dynarray.slice(state.templateFnInstances)) {
		if (inst.templateNode == tmplNode && fp.string.slice(inst.specKey) == keySlice) {
			calleeIdOut = doir.core.strings.intern(*state.strings, fp.string.slice(inst.doirName));
			concreteFnTypeOut = inst.concreteFnType;
			return true;
		}
	}

	immutable savedRoot = state.cstRoot;
	state.cstRoot = state.lambdaTemplates[tmplIndex].cstRoot;
	scope(exit) state.cstRoot = savedRoot;

	ParsedLambdaHeader header;
	scope(exit) freeParsedLambdaHeader(header);
	if (!parseLambdaHeader(state, tmplNode, header)) return false;

	LambdaParamSet paramSet;
	scope(exit) freeLambdaParamSet(paramSet);
	if (!parseLambdaParameters(state, header.paramsSuffixNode, paramSet, depth + 1)) return false;

	immutable expectedCount = fp.dynarray.size(paramSet.types);
	if (argTypes.length < expectedCount || (!paramSet.isVariadic && argTypes.length > expectedCount))
		return creek.emit_state.failEmit(state, "wrong number of arguments in generic lambda call");
	foreach (index; 0 .. expectedCount) {
		if (creek.types.typeOf(*state.types, paramSet.types[index]).kind == creek.types.TypeKind.typeParam)
			paramSet.types[index] = argTypes[index];
	}
	return emitGenericLambdaSpecialization(state, tmplIndex, tmplNode, keySlice, header.bodyNode, paramSet, calleeIdOut, concreteFnTypeOut);
}

private bool emitGenericLambdaSpecialization(ref creek.emit_state.EmitState state, size_t tmplIndex, ecrs.registry.EntityId tmplNode, const(char)[] keySlice, ecrs.registry.EntityId bodyNode, ref const LambdaParamSet paramSet, ref doir.core.strings.StringId calleeIdOut, ref creek.types.TypeId concreteFnTypeOut) @trusted {
	immutable envType = state.lambdaTemplates[tmplIndex].envType;
	immutable isMutable = state.lambdaTemplates[tmplIndex].isMutable;
	immutable explicitRet = state.lambdaTemplates[tmplIndex].explicitReturnType;
	immutable selfPtrType = creek.types.makePointer(*state.types, envType, isMutable ? creek.types.PointerQualifiers.none : creek.types.PointerQualifiers.const_);

	fp.dynarray.DynamicArray!(creek.types.TypeId) fullParams;
	scope(exit) fp.dynarray.free(fullParams);
	fp.dynarray.DynamicArray!(fp.string.String) fullNames;
	scope(exit) {
		foreach (ref item; fp.dynarray.slice(fullNames)) fp.string.free(item);
		fp.dynarray.free(fullNames);
	}
	fp.dynarray.DynamicArray!bool fullConst;
	scope(exit) fp.dynarray.free(fullConst);
	if (!buildLambdaCallParamLists(selfPtrType, paramSet, fullParams, fullNames, fullConst)) return false;

	immutable stage = creek.types.FunctionStage.dual;
	immutable zeroParamPolicy = state.lambdaTemplates[tmplIndex].isComptime ? creek.types.ZeroParamStage.preserveDual : creek.types.ZeroParamStage.runtimeDefault;
	immutable varKind = paramSet.isVariadic ? creek.types.VariadicKind.variadic : creek.types.VariadicKind.fixed;
	const lambdaCtx = creek.emit_stmt.LambdaBodyContext(
		envType, fp.dynarray.slice(state.lambdaTemplates[tmplIndex].captures),
		fp.string.slice(state.lambdaTemplates[tmplIndex].selfName),
		isMutable);

	immutable savedFnInst = state.currentFnInstanceId;
	state.currentFnInstanceId = state.nextFnInstanceId++;
	scope(exit) state.currentFnInstanceId = savedFnInst;

	creek.types.TypeId returnType = explicitRet;
	if (returnType == creek.types.invalidType) {
		immutable probeFnType = creek.types.makeFunction(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), fp.dynarray.slice(fullParams), varKind, stage, zeroParamPolicy);
		returnType = creek.emit_stmt.deduceLambdaReturnType(state, probeFnType, fp.dynarray.slice(fullNames), fp.dynarray.slice(fullConst), bodyNode, lambdaCtx);
		if (returnType == creek.types.invalidType) return false;
	}

	immutable concreteFnType = creek.types.makeFunction(*state.types, returnType, fp.dynarray.slice(fullParams), varKind, stage, zeroParamPolicy);
	immutable fnDoirType = creek.types.ensureDoirType(*state.types, concreteFnType, state.typesBlock, *state.strings);
	immutable specFnId = creek.emit_state.freshName(state, "_ck_lam_spec_");
	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, specFnId, fnDoirType);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting generic lambda specialization");
	if (!recordLambdaSpecMemo(state, tmplNode, keySlice, specFnId, concreteFnType)) return false;
	if (!creek.emit_stmt.emitLambdaFunctionBody(state, fnBlock, concreteFnType, fp.dynarray.slice(fullNames), fp.dynarray.slice(fullConst), bodyNode, lambdaCtx))
		return false;
	calleeIdOut = specFnId;
	concreteFnTypeOut = concreteFnType;
	return true;
}

private creek.emit_state.EmittedValue emitSpecializedLambdaCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId specCallee, creek.types.TypeId concreteFnType, const creek.emit_state.EmittedValue recvArg, const(creek.emit_state.EmittedValue)[] evaluatedArgs) @trusted {
	const fnInfo = &creek.types.typeOf(*state.types, concreteFnType);
	immutable fixedCount = fp.dynarray.size(fnInfo.parameters);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	immutable convRecv = creek.emit_state.emitConvertValue(state, recvArg, fnInfo.parameters[0]);
	if (convRecv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, convRecv))
		return creek.emit_state.EmittedValue.init;
	foreach (index, argVal; evaluatedArgs) {
		immutable paramIdx = index + 1;
		immutable targetType = paramIdx < fixedCount ? fnInfo.parameters[paramIdx] : creek.types.defaultArgumentPromotion(*state.types, argVal.typeId);
		immutable conv = creek.emit_state.emitConvertValue(state, argVal, targetType);
		if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv))
			return creek.emit_state.EmittedValue.init;
	}
	immutable returnType = fnInfo.inner;
	immutable isVoid = creek.types.typeOf(*state.types, returnType).kind == creek.types.TypeKind.void_;
	immutable resultName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_lcall_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, returnType);
	if (doir.core.builders.pushCall(state.activeBlock, resultName, retDoir, specCallee, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resultName, returnType, false, isVoid, true);
}


// --- internal helpers: runtime/comptime closure value construction -----------

private creek.emit_state.EmittedValue emitClosureConstruction(ref creek.emit_state.EmitState state, size_t siteIndex, size_t depth) @trusted {
	immutable envType = state.lambdaSiteCache[siteIndex].envType;
	immutable capCount = fp.dynarray.size(state.lambdaSiteCache[siteIndex].captures);
	immutable envDoir = creek.types.ensureDoirType(*state.types, envType, state.typesBlock, *state.strings);
	if (envDoir == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) fieldValues;
	scope(exit) fp.dynarray.free(fieldValues);
	foreach (index; 0 .. capCount) {
		const capName = fp.string.slice(state.lambdaSiteCache[siteIndex].captures[index].name);
		immutable capIsRef = state.lambdaSiteCache[siteIndex].captures[index].isRef;
		immutable initExpr = state.lambdaSiteCache[siteIndex].initExprNodes[index];
		immutable fieldType = creek.types.typeOf(*state.types, envType).fields[index].fieldType;
		immutable valId = evaluateOneCaptureValue(state, capName, capIsRef, initExpr, fieldType, depth);
		if (valId == doir.core.strings.refused || !fp.dynarray.pushBack(fieldValues, valId))
			return creek.emit_state.EmittedValue.init;
	}

	if (state.emitPureComptime || !state.inFunction) {
		immutable aggName = creek.emit_state.freshName(state, "_lagg_");
		if (doir.core.builders.pushCall(state.activeBlock, aggName, envDoir, envDoir, fp.dynarray.slice(fieldValues)) == ecrs.registry.invalidEntity)
			return creek.emit_state.EmittedValue.init;
		auto pureVal = creek.emit_state.EmittedValue(aggName, envType, false, false, true);
		pureVal.isComptimeValue = true;
		return pureVal;
	}
	immutable ptrType = creek.types.makePointer(*state.types, envType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable slotId = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", envDoir);
	if (slotId == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	foreach (index; 0 .. capCount) {
		immutable fieldType = creek.types.typeOf(*state.types, envType).fields[index].fieldType;
		immutable fieldDoir = creek.types.ensureDoirType(*state.types, fieldType, state.typesBlock, *state.strings);
		immutable fPtrType = creek.types.makePointer(*state.types, fieldType);
		immutable fPtrDoir = creek.types.ensureDoirType(*state.types, fPtrType, state.typesBlock, *state.strings);
		immutable fieldEntity = creek.emit_state.ensureFieldEntity(state, envType, index);
		immutable fieldAddr = creek.emit_state.emitBinaryCall(state, fPtrDoir, "std.types.field_pointer", slotId, fieldEntity);
		if (fieldAddr == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, fieldDoir, "std.pointers.store", fieldAddr, fieldValues[index]) == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
	}
	immutable loaded = creek.emit_state.emitUnaryCall(state, envDoir, "std.pointers.load", slotId);
	return creek.emit_state.EmittedValue(loaded, envType, false, false, loaded != doir.core.strings.refused);
}

private doir.core.strings.StringId evaluateOneCaptureValue(ref creek.emit_state.EmitState state, const(char)[] capName, bool capIsRef, ecrs.registry.EntityId initExpr, creek.types.TypeId fieldType, size_t depth) @trusted {
	if (initExpr != ecrs.registry.invalidEntity) {
		immutable eval = creek.emit_expr.emitRvalue(state, initExpr, depth + 1);
		if (!eval.valid) return doir.core.strings.refused;
		return creek.emit_state.emitConvertValue(state, eval, fieldType);
	}
	immutable symVal = creek.emit_expr.emitNamedSymbolValue(state, capName);
	if (!symVal.valid) return doir.core.strings.refused;
	if (capIsRef) {
		if (!symVal.isLvalue) {
			cast(void) creek.emit_state.failEmit(state, "reference lambda capture requires an addressable lvalue");
			return doir.core.strings.refused;
		}
		ubyte quals = 0;
		if (symVal.isConst) quals |= cast(ubyte) creek.types.PointerQualifiers.const_;
		if (symVal.isVolatile) quals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
		immutable srcPtrType = creek.types.makePointer(*state.types, symVal.typeId, cast(creek.types.PointerQualifiers) quals);
		return creek.emit_state.emitConvert(state, symVal.doirName, srcPtrType, fieldType);
	}
	immutable rval = creek.emit_expr.toRvalue(state, symVal);
	if (!rval.valid) return doir.core.strings.refused;
	return creek.emit_state.emitConvertValue(state, rval, fieldType);
}


// --- internal helpers: captureless generic/concrete C thunk lookup -----------

private const(char)[] ensureCapturelessCThunkForTarget(ref creek.emit_state.EmitState state, creek.types.TypeId lambdaType, creek.types.TypeId targetFnType) @trusted {
	const lamInfo = &creek.types.typeOf(*state.types, lambdaType);
	if (fp.string.size(lamInfo.lambdaStaticThunkName) > 0) {
		if (!sameFunctionSignatureExact(*state.types, lamInfo.fnRefSignature, targetFnType)) {
			cast(void) creek.emit_state.failEmit(state, "captureless lambda signature does not match target C function pointer type");
			return null;
		}
		return fp.string.slice(lamInfo.lambdaStaticThunkName);
	}
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, lambdaType);
	if (typeNs == 0 || typeNs >= fp.dynarray.size(state.namespaces)) return null;
	foreach (ref sym; fp.dynarray.slice(state.namespaces[typeNs].symbols)) {
		if (fp.string.slice(sym.name) == "operator()" && sym.isLambdaTemplate) {
			fp.dynarray.DynamicArray!(creek.types.TypeId) targetParams;
			scope(exit) fp.dynarray.free(targetParams);
			foreach (paramType; fp.dynarray.slice(creek.types.typeOf(*state.types, targetFnType).parameters))
				if (!fp.dynarray.pushBack(targetParams, paramType)) return null;
			immutable targetVariadic = creek.types.typeOf(*state.types, targetFnType).variadic;
			doir.core.strings.StringId specCallee = doir.core.strings.refused;
			creek.types.TypeId concreteFnType = creek.types.invalidType;
			if (!ensureGenericLambdaSpec(state, sym.lambdaTemplateIndex, fp.dynarray.slice(targetParams), specCallee, concreteFnType, 1))
				return null;
			immutable bareSpec = creek.types.makeFunction(*state.types, creek.types.typeOf(*state.types, concreteFnType).inner, fp.dynarray.slice(targetParams), targetVariadic, creek.types.FunctionStage.neverComptime);
			if (!sameFunctionSignatureExact(*state.types, bareSpec, targetFnType)) {
				cast(void) creek.emit_state.failEmit(state, "generic lambda return type does not match target C function pointer type");
				return null;
			}
			if (!emitCapturelessCThunk(state, lambdaType, specCallee, bareSpec)) return null;
			return fp.string.slice(state.types.entries[lambdaType].lambdaStaticThunkName);
		}
	}
	cast(void) creek.emit_state.failEmit(state, "lambda cannot decay to C function pointer");
	return null;
}

private bool sameFunctionSignatureExact(ref const creek.types.TypeTable types, creek.types.TypeId firstFn, creek.types.TypeId secondFn) {
	if (firstFn == creek.types.invalidType || secondFn == creek.types.invalidType) return false;
	const firstInfo = &creek.types.typeOf(types, firstFn);
	const secondInfo = &creek.types.typeOf(types, secondFn);
	if (firstInfo.kind != creek.types.TypeKind.function_ || secondInfo.kind != creek.types.TypeKind.function_) return false;
	if (firstInfo.inner != secondInfo.inner || firstInfo.variadic != secondInfo.variadic) return false;
	return fp.dynarray.slice(firstInfo.parameters) == fp.dynarray.slice(secondInfo.parameters);
}


// --- internal helpers: `creek::function_reference` synthesis & binding -------

private bool hasTrailingConstQualifier(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	return fp.string.endsWith(raw, "const") || fp.string.endsWith(raw, "__const__") || fp.string.endsWith(raw, "__const");
}

private creek.types.TypeId getOrCreateFunctionRefRecord(ref creek.emit_state.EmitState state, creek.types.TypeId sigType, bool isMutable) @trusted {
	const sigInfo = &creek.types.typeOf(*state.types, sigType);
	immutable normSig = creek.types.makeFunction(*state.types, sigInfo.inner, fp.dynarray.slice(sigInfo.parameters), sigInfo.variadic, creek.types.FunctionStage.neverComptime);
	foreach (ref cached; fp.dynarray.slice(state.fnRefCache)) {
		if (cached.fnSigType == normSig && cached.isMutable == isMutable)
			return cached.recordType;
	}
	immutable tagId = creek.emit_state.freshName(state, "_ck_fnref_");
	immutable recType = creek.types.createRecord(*state.types, creek.types.RecordKind.struct_, doir.core.strings.text(*state.strings, tagId));
	if (recType == creek.types.invalidType) return creek.types.invalidType;

	immutable envQuals = isMutable ? creek.types.PointerQualifiers.none : creek.types.PointerQualifiers.const_;
	immutable envPtrType = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), envQuals);

	fp.dynarray.DynamicArray!(creek.types.TypeId) thunkParams;
	scope(exit) fp.dynarray.free(thunkParams);
	if (!fp.dynarray.pushBack(thunkParams, envPtrType)) return creek.types.invalidType;
	foreach (paramType; fp.dynarray.slice(creek.types.typeOf(*state.types, normSig).parameters))
		if (!fp.dynarray.pushBack(thunkParams, paramType)) return creek.types.invalidType;
	immutable thunkFnType = creek.types.makeFunction(*state.types, creek.types.typeOf(*state.types, normSig).inner, fp.dynarray.slice(thunkParams), creek.types.typeOf(*state.types, normSig).variadic, creek.types.FunctionStage.neverComptime);
	immutable thunkPtrType = creek.types.makePointer(*state.types, thunkFnType);

	if (!creek.types.addRecordField(*state.types, recType, "environment", envPtrType)
		|| !creek.types.addRecordField(*state.types, recType, "thunk", thunkPtrType))
		return creek.types.invalidType;
	creek.types.markRecordComplete(*state.types, recType);
	state.types.entries[recType].specialRecord = creek.types.SpecialRecordKind.functionRef;
	state.types.entries[recType].fnRefSignature = normSig;
	state.types.entries[recType].fnRefMutable = isMutable;
	if (creek.types.ensureDoirType(*state.types, recType, state.typesBlock, *state.strings) == doir.core.strings.refused)
		return creek.types.invalidType;
	cast(void) fp.dynarray.pushBack(state.fnRefCache, creek.emit_state.FnRefCacheEntry(normSig, recType, isMutable));
	return recType;
}

// bounded: `16`, collecting `argument_expression` children inside a `function_reference` call suffix
private void collectFnRefCallArgs(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= 16) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.argumentExpression)
			cast(void) fp.dynarray.pushBack(output, child);
		else if (rule != rules.expression && rule != rules.assignmentExpression)
			collectFnRefCallArgs(state, child, output, depth + 1);
	}
}

private bool loadFunctionRefFields(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue callee, ref doir.core.strings.StringId envValOut, ref doir.core.strings.StringId thunkValOut) @trusted {
	immutable recType = callee.typeId;
	creek.emit_state.EmittedValue addrVal = callee;
	if (!addrVal.isLvalue) {
		immutable recDoir = creek.types.ensureDoirType(*state.types, recType, state.typesBlock, *state.strings);
		immutable ptrType = creek.types.makePointer(*state.types, recType);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
		immutable slot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", recDoir);
		if (slot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", slot, callee.doirName) == doir.core.strings.refused)
			return false;
		addrVal = creek.emit_state.EmittedValue(slot, recType, true, false, true);
	}
	immutable envType = creek.types.typeOf(*state.types, recType).fields[0].fieldType;
	immutable thunkType = creek.types.typeOf(*state.types, recType).fields[1].fieldType;
	immutable envPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, envType), state.typesBlock, *state.strings);
	immutable thunkPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, thunkType), state.typesBlock, *state.strings);
	immutable envDoir = creek.types.ensureDoirType(*state.types, envType, state.typesBlock, *state.strings);
	immutable thunkDoir = creek.types.ensureDoirType(*state.types, thunkType, state.typesBlock, *state.strings);
	immutable envAddr = creek.emit_state.emitBinaryCall(state, envPtrDoir, "std.types.field_pointer", addrVal.doirName, creek.emit_state.ensureFieldEntity(state, recType, 0));
	immutable thunkAddr = creek.emit_state.emitBinaryCall(state, thunkPtrDoir, "std.types.field_pointer", addrVal.doirName, creek.emit_state.ensureFieldEntity(state, recType, 1));
	envValOut = creek.emit_state.emitUnaryCall(state, envDoir, "std.pointers.load", envAddr);
	thunkValOut = creek.emit_state.emitUnaryCall(state, thunkDoir, "std.pointers.load", thunkAddr);
	return envValOut != doir.core.strings.refused && thunkValOut != doir.core.strings.refused;
}

private FnRefConvertOutcome bindRecordToFunctionRef(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawSource, creek.types.TypeId fnRefType, ref creek.emit_state.EmittedValue resultOut) @trusted {
	immutable srcType = rawSource.typeId;
	const srcInfo = &creek.types.typeOf(*state.types, srcType);
	const refInfo = &creek.types.typeOf(*state.types, fnRefType);
	immutable targetSig = refInfo.fnRefSignature;
	immutable targetMut = refInfo.fnRefMutable;

	if (srcInfo.specialRecord == creek.types.SpecialRecordKind.lambdaClosure && !targetMut && srcInfo.lambdaMutable) {
		cast(void) creek.emit_state.failEmit(state, "cannot bind mutating lambda to `const` `creek::FunctionReference`");
		return FnRefConvertOutcome.failed;
	}
	if (rawSource.isConst && targetMut && srcInfo.specialRecord == creek.types.SpecialRecordKind.lambdaClosure && srcInfo.lambdaMutable) {
		cast(void) creek.emit_state.failEmit(state, "cannot bind `const` mutating lambda to `creek::FunctionReference`");
		return FnRefConvertOutcome.failed;
	}

	doir.core.strings.StringId opCallee = doir.core.strings.refused;
	creek.types.TypeId opFnType = creek.types.invalidType;
	if (!resolveRecordCallOpForFnRef(state, srcType, targetSig, targetMut, opCallee, opFnType))
		return FnRefConvertOutcome.failed;

	immutable envPtrType = creek.types.typeOf(*state.types, fnRefType).fields[0].fieldType;
	immutable envPtrDoir = creek.types.ensureDoirType(*state.types, envPtrType, state.typesBlock, *state.strings);
	doir.core.strings.StringId rawObjAddr = rawSource.doirName;
	if (!rawSource.isLvalue) {
		immutable recDoir = creek.types.ensureDoirType(*state.types, srcType, state.typesBlock, *state.strings);
		immutable recPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, srcType), state.typesBlock, *state.strings);
		rawObjAddr = creek.emit_state.emitUnaryCall(state, recPtrDoir, "std.stack.allocate", recDoir);
		if (rawObjAddr == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, recDoir, "std.pointers.store", rawObjAddr, rawSource.doirName) == doir.core.strings.refused)
			return FnRefConvertOutcome.failed;
	}
	immutable erasedEnv = creek.emit_state.emitUnaryCall(state, envPtrDoir, "std.reinterpret_bits", rawObjAddr);
	immutable thunkName = getOrEmitRecordFnRefThunk(state, srcType, opCallee, opFnType, fnRefType);
	if (erasedEnv == doir.core.strings.refused || thunkName == doir.core.strings.refused)
		return FnRefConvertOutcome.failed;
	if (!emitConstructFunctionRefValue(state, fnRefType, erasedEnv, thunkName, !rawSource.isLvalue, resultOut))
		return FnRefConvertOutcome.failed;
	return FnRefConvertOutcome.matched;
}

private bool resolveRecordCallOpForFnRef(ref creek.emit_state.EmitState state, creek.types.TypeId recordType, creek.types.TypeId targetSig, bool targetMut, ref doir.core.strings.StringId calleeOut, ref creek.types.TypeId opFnTypeOut) @trusted {
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, recordType);
	if (typeNs == 0 || typeNs >= fp.dynarray.size(state.namespaces))
		return creek.emit_state.failEmit(state, "struct has no `operator()` matching `creek::FunctionReference`");
	const targetInfo = &creek.types.typeOf(*state.types, targetSig);
	foreach (ref sym; fp.dynarray.slice(state.namespaces[typeNs].symbols)) {
		if (fp.string.slice(sym.name) != "operator()") continue;
		if (sym.kind == creek.emit_state.SymbolKind.overloadSet) {
			if (sym.overloadSetIndex >= fp.dynarray.size(state.overloadSets)) continue;
			foreach (ref mem; fp.dynarray.slice(state.overloadSets[sym.overloadSetIndex].members)) {
				if (matchRecordOpSymbol(state, mem, targetSig, targetMut, calleeOut, opFnTypeOut)) return true;
			}
		} else if (matchRecordOpSymbol(state, sym, targetSig, targetMut, calleeOut, opFnTypeOut)) {
			return true;
		}
	}
	cast(void) targetInfo;
	return creek.emit_state.failEmit(state, "callable `operator()` signature or mutability does not match `creek::FunctionReference`");
}

private bool matchRecordOpSymbol(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry sym, creek.types.TypeId targetSig, bool targetMut, ref doir.core.strings.StringId calleeOut, ref creek.types.TypeId opFnTypeOut) @trusted {
	const targetInfo = &creek.types.typeOf(*state.types, targetSig);
	if (sym.isLambdaTemplate) {
		if (!ensureGenericLambdaSpec(state, sym.lambdaTemplateIndex, fp.dynarray.slice(targetInfo.parameters), calleeOut, opFnTypeOut, 1))
			return false;
		return checkOpFnCompatibleWithSig(*state.types, opFnTypeOut, targetSig, targetMut);
	}
	if (sym.kind != creek.emit_state.SymbolKind.functionDecl) return false;
	if (!checkOpFnCompatibleWithSig(*state.types, sym.typeId, targetSig, targetMut)) return false;
	const nameSlice = fp.string.size(sym.rootDoirName) > 0 ? fp.string.slice(sym.rootDoirName) : fp.string.slice(sym.doirName);
	calleeOut = doir.core.strings.intern(*state.strings, nameSlice);
	opFnTypeOut = sym.typeId;
	return true;
}

private bool checkOpFnCompatibleWithSig(ref const creek.types.TypeTable types, creek.types.TypeId opFnType, creek.types.TypeId targetSig, bool targetMut) {
	const opInfo = &creek.types.typeOf(types, opFnType);
	const sigInfo = &creek.types.typeOf(types, targetSig);
	if (opInfo.kind != creek.types.TypeKind.function_ || fp.dynarray.size(opInfo.parameters) != fp.dynarray.size(sigInfo.parameters) + 1)
		return false;
	immutable param0 = opInfo.parameters[0];
	if (creek.types.typeOf(types, param0).kind == creek.types.TypeKind.pointer) {
		immutable wantsMut = (cast(ubyte) creek.types.typeOf(types, param0).pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) == 0;
		if (wantsMut && !targetMut) return false;
	}
	if (opInfo.inner != sigInfo.inner) {
		immutable bothVoid = creek.types.typeOf(types, sigInfo.inner).kind == creek.types.TypeKind.void_;
		if (!bothVoid) return false;
	}
	foreach (index; 0 .. fp.dynarray.size(sigInfo.parameters)) {
		if (opInfo.parameters[index + 1] != sigInfo.parameters[index]) return false;
	}
	return true;
}

private doir.core.strings.StringId getOrEmitRecordFnRefThunk(ref creek.emit_state.EmitState state, creek.types.TypeId srcType, doir.core.strings.StringId opCallee, creek.types.TypeId opFnType, creek.types.TypeId fnRefType) @trusted {
	fp.string.String key;
	scope(exit) fp.string.free(key);
	if (!fp.string.concatenate(key, "rec:") || !fp.string.concatenate(key, doir.core.strings.text(*state.strings, opCallee))
		|| !fp.string.concatenate(key, ":") || !fp.string.numbers.appendUnsigned(key, cast(ulong) fnRefType))
		return doir.core.strings.refused;
	const keySlice = fp.string.slice(key);
	foreach (ref item; fp.dynarray.slice(state.fnRefThunks)) {
		if (fp.string.slice(item.key) == keySlice)
			return doir.core.strings.intern(*state.strings, fp.string.slice(item.thunkDoirName));
	}

	immutable thunkPtrType = creek.types.typeOf(*state.types, fnRefType).fields[1].fieldType;
	immutable thunkFnType = creek.types.typeOf(*state.types, thunkPtrType).inner;
	immutable thunkDoirType = creek.types.ensureDoirType(*state.types, thunkFnType, state.typesBlock, *state.strings);
	immutable thunkId = creek.emit_state.freshName(state, "_ck_fnr_t_");
	auto block = doir.core.builders.pushBlock(state.rootBlock, thunkId, thunkDoirType);
	if (block.block == ecrs.registry.invalidEntity) return doir.core.strings.refused;

	immutable selfParamType = creek.types.typeOf(*state.types, opFnType).parameters[0];
	immutable selfParamIsPtr = creek.types.typeOf(*state.types, selfParamType).kind == creek.types.TypeKind.pointer;
	immutable recPtrType = selfParamIsPtr ? selfParamType : creek.types.makePointer(*state.types, srcType, creek.types.PointerQualifiers.const_);
	immutable recPtrDoir = creek.types.ensureDoirType(*state.types, recPtrType, state.typesBlock, *state.strings);
	immutable p0Id = doir.core.strings.intern(*state.strings, "_p0");
	immutable typedPtr = creek.emit_state.freshName(state, "_envp_");
	immutable doir.core.strings.StringId[1] castArgs = [p0Id];
	if (doir.core.builders.pushCall(block, typedPtr, recPtrDoir, doir.core.strings.intern(*state.strings, "std.reinterpret_bits"), castArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	doir.core.strings.StringId arg0 = typedPtr;
	if (!selfParamIsPtr) {
		immutable recDoir = creek.types.ensureDoirType(*state.types, srcType, state.typesBlock, *state.strings);
		arg0 = creek.emit_state.freshName(state, "_envv_");
		immutable doir.core.strings.StringId[1] loadArgs = [typedPtr];
		if (doir.core.builders.pushCall(block, arg0, recDoir, doir.core.strings.intern(*state.strings, "std.pointers.load"), loadArgs[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
	}

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	if (!fp.dynarray.pushBack(callArgs, arg0)) return doir.core.strings.refused;
	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, thunkFnType).parameters);
	foreach (index; 1 .. paramCount) {
		fp.string.String paramName;
		scope(exit) fp.string.free(paramName);
		if (!fp.string.concatenate(paramName, "_p") || !fp.string.numbers.appendUnsigned(paramName, index)) return doir.core.strings.refused;
		if (!fp.dynarray.pushBack(callArgs, doir.core.strings.intern(*state.strings, fp.string.slice(paramName)))) return doir.core.strings.refused;
	}
	if (!emitForwardingReturnCall(state, block, opCallee, creek.types.typeOf(*state.types, thunkFnType).inner, fp.dynarray.slice(callArgs)))
		return doir.core.strings.refused;
	if (!cacheFnRefThunk(state, keySlice, thunkId)) return doir.core.strings.refused;
	return thunkId;
}

private FnRefConvertOutcome bindFunctionOrPtrToFunctionRef(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawSource, creek.types.TypeId fnRefType, ref creek.emit_state.EmittedValue resultOut) @trusted {
	immutable srcType = rawSource.typeId;
	const srcInfo = &creek.types.typeOf(*state.types, srcType);
	immutable srcFnType = srcInfo.kind == creek.types.TypeKind.function_ ? srcType : srcInfo.inner;
	immutable targetSig = creek.types.typeOf(*state.types, fnRefType).fnRefSignature;
	if (!sameFunctionSignatureExact(*state.types, srcFnType, targetSig)) {
		cast(void) creek.emit_state.failEmit(state, "function signature does not match `creek::FunctionReference`");
		return FnRefConvertOutcome.failed;
	}
	immutable rval = creek.emit_expr.toRvalue(state, rawSource);
	if (!rval.valid) return FnRefConvertOutcome.failed;
	immutable envPtrType = creek.types.typeOf(*state.types, fnRefType).fields[0].fieldType;
	immutable envPtrDoir = creek.types.ensureDoirType(*state.types, envPtrType, state.typesBlock, *state.strings);
	immutable erasedFnPtr = creek.emit_state.emitUnaryCall(state, envPtrDoir, "std.reinterpret_bits", rval.doirName);
	immutable thunkId = getOrEmitFnPtrThunk(state, srcFnType, fnRefType);
	if (erasedFnPtr == doir.core.strings.refused || thunkId == doir.core.strings.refused)
		return FnRefConvertOutcome.failed;
	if (!emitConstructFunctionRefValue(state, fnRefType, erasedFnPtr, thunkId, false, resultOut))
		return FnRefConvertOutcome.failed;
	return FnRefConvertOutcome.matched;
}

private doir.core.strings.StringId getOrEmitFnPtrThunk(ref creek.emit_state.EmitState state, creek.types.TypeId srcFnType, creek.types.TypeId fnRefType) @trusted {
	fp.string.String key;
	scope(exit) fp.string.free(key);
	if (!fp.string.concatenate(key, "fnp:") || !fp.string.numbers.appendUnsigned(key, cast(ulong) srcFnType)
		|| !fp.string.concatenate(key, ":") || !fp.string.numbers.appendUnsigned(key, cast(ulong) fnRefType))
		return doir.core.strings.refused;
	const keySlice = fp.string.slice(key);
	foreach (ref item; fp.dynarray.slice(state.fnRefThunks)) {
		if (fp.string.slice(item.key) == keySlice)
			return doir.core.strings.intern(*state.strings, fp.string.slice(item.thunkDoirName));
	}

	immutable thunkPtrType = creek.types.typeOf(*state.types, fnRefType).fields[1].fieldType;
	immutable thunkFnType = creek.types.typeOf(*state.types, thunkPtrType).inner;
	immutable thunkDoirType = creek.types.ensureDoirType(*state.types, thunkFnType, state.typesBlock, *state.strings);
	immutable thunkId = creek.emit_state.freshName(state, "_ck_fnr_p_");
	auto block = doir.core.builders.pushBlock(state.rootBlock, thunkId, thunkDoirType);
	if (block.block == ecrs.registry.invalidEntity) return doir.core.strings.refused;

	immutable fnPtrType = creek.types.makePointer(*state.types, srcFnType);
	immutable fnPtrDoir = creek.types.ensureDoirType(*state.types, fnPtrType, state.typesBlock, *state.strings);
	immutable calleeVar = creek.emit_state.freshName(state, "_fnv_");
	immutable doir.core.strings.StringId[1] castArgs = [doir.core.strings.intern(*state.strings, "_p0")];
	if (doir.core.builders.pushCall(block, calleeVar, fnPtrDoir, doir.core.strings.intern(*state.strings, "std.reinterpret_bits"), castArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, thunkFnType).parameters);
	foreach (index; 1 .. paramCount) {
		fp.string.String paramName;
		scope(exit) fp.string.free(paramName);
		if (!fp.string.concatenate(paramName, "_p") || !fp.string.numbers.appendUnsigned(paramName, index)) return doir.core.strings.refused;
		if (!fp.dynarray.pushBack(callArgs, doir.core.strings.intern(*state.strings, fp.string.slice(paramName)))) return doir.core.strings.refused;
	}
	if (!emitForwardingReturnCall(state, block, calleeVar, creek.types.typeOf(*state.types, thunkFnType).inner, fp.dynarray.slice(callArgs)))
		return doir.core.strings.refused;
	if (!cacheFnRefThunk(state, keySlice, thunkId)) return doir.core.strings.refused;
	return thunkId;
}

private bool cacheFnRefThunk(ref creek.emit_state.EmitState state, const(char)[] keySlice, doir.core.strings.StringId thunkId) {
	creek.emit_state.FnRefThunkEntry entry;
	const keyCopy = fp.string.clone(keySlice);
	const nameCopy = fp.string.clone(doir.core.strings.text(*state.strings, thunkId));
	if (keyCopy.isNull || nameCopy.isNull) {
		if (!keyCopy.isNull) { auto owned = cast(fp.string.String) keyCopy.get; fp.string.free(owned); }
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		return false;
	}
	entry.key = cast(fp.string.String) keyCopy.get;
	entry.thunkDoirName = cast(fp.string.String) nameCopy.get;
	if (!fp.dynarray.pushBack(state.fnRefThunks, entry)) {
		fp.string.free(entry.key);
		fp.string.free(entry.thunkDoirName);
		return false;
	}
	return true;
}

private bool emitConstructFunctionRefValue(ref creek.emit_state.EmitState state, creek.types.TypeId fnRefType, doir.core.strings.StringId envVal, doir.core.strings.StringId thunkId, bool bindsLocal, ref creek.emit_state.EmittedValue resultOut) @trusted {
	immutable recDoir = creek.types.ensureDoirType(*state.types, fnRefType, state.typesBlock, *state.strings);
	immutable envType = creek.types.typeOf(*state.types, fnRefType).fields[0].fieldType;
	immutable thunkType = creek.types.typeOf(*state.types, fnRefType).fields[1].fieldType;
	immutable envDoir = creek.types.ensureDoirType(*state.types, envType, state.typesBlock, *state.strings);
	immutable thunkDoir = creek.types.ensureDoirType(*state.types, thunkType, state.typesBlock, *state.strings);
	immutable compThunkAddr = creek.emit_state.emitUnaryCall(state, thunkDoir, "std.functions.address", thunkId);
	immutable rtThunkAddr = state.emitPureComptime ? compThunkAddr : creek.emit_state.emitUnaryCall(state, thunkDoir, "std.comptime_to_runtime", compThunkAddr);
	if (rtThunkAddr == doir.core.strings.refused) return false;

	immutable recPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, fnRefType), state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, recPtrDoir, "std.stack.allocate", recDoir);
	immutable envPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, envType), state.typesBlock, *state.strings);
	immutable thunkPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, thunkType), state.typesBlock, *state.strings);
	immutable envField = creek.emit_state.emitBinaryCall(state, envPtrDoir, "std.types.field_pointer", slot, creek.emit_state.ensureFieldEntity(state, fnRefType, 0));
	immutable thunkField = creek.emit_state.emitBinaryCall(state, thunkPtrDoir, "std.types.field_pointer", slot, creek.emit_state.ensureFieldEntity(state, fnRefType, 1));
	if (creek.emit_state.emitBinaryCall(state, envDoir, "std.pointers.store", envField, envVal) == doir.core.strings.refused
		|| creek.emit_state.emitBinaryCall(state, thunkDoir, "std.pointers.store", thunkField, rtThunkAddr) == doir.core.strings.refused)
		return false;
	immutable loaded = creek.emit_state.emitUnaryCall(state, recDoir, "std.pointers.load", slot);
	if (loaded == doir.core.strings.refused) return false;
	resultOut = creek.emit_state.EmittedValue(loaded, fnRefType, false, false, true);
	resultOut.bindsLocalStorage = bindsLocal;
	return true;
}

private bool isLocalBackedRecordSource(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawValue, ecrs.registry.EntityId sourceNode) @trusted {
	if (!rawValue.isLvalue) return true;
	if (sourceNode == ecrs.registry.invalidEntity) return true;
	const ident = creek.emit_types.extractIdentifierText(state, sourceNode);
	if (ident.length == 0) return true;
	if (const sym = creek.emit_state.lookupSymbol(state, ident))
		return sym.kind == creek.emit_state.SymbolKind.localSlot && !sym.isStatic;
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// `creek::function_reference` canonical memoization distinguishes const vs mutable signatures.
	static import creek.syntax.grammar;
	static import doir.core.builders;
	static import ecrs.context;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek), "creek grammar loads");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "type table initializes");
	auto root = doir.core.builders.createRoot(store);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "emit state initializes");

	immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
	immutable creek.types.TypeId[1] oneInt = [intId];
	immutable sigId = creek.types.makeFunction(types, intId, oneInt[], creek.types.VariadicKind.fixed);
	immutable constRef = getOrCreateFunctionRefRecord(state, sigId, false);
	immutable mutRef = getOrCreateFunctionRefRecord(state, sigId, true);
	assert(constRef != creek.types.invalidType, "const function_reference creates record");
	assert(mutRef != creek.types.invalidType, "mutable function_reference creates record");
	assert(constRef != mutRef, "const and mutable function_reference have distinct TypeIds");
	assert(getOrCreateFunctionRefRecord(state, sigId, false) == constRef, "const function_reference memoizes identically");
	assert(inferFunctionRefCallType(state, constRef) == intId, "function_reference infers return type");
}
