/// Statement, block, declaration, function, and translation-unit lowering over `libparse` CSTs (`SYN-Typedef`, `CK-Store`).
module creek.emit_stmt;

static import creek.emit_expr;
static import creek.emit_state;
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


// --- public entry points -----------------------------------------------------

/// Lowers every `external_declaration` under `tuRoot` into `state.rootBlock`.
/// In `EmitMode.headerModule`, sets `state.unresolvedType = true` and returns false if any declaration references a type undefined in this header (triggering textual `#include` fallback).
///
/// Params:
///   state = Initialized emitter state with `state.cstRoot` set to `tuRoot`.
///   tuRoot = `translation_unit` CST root entity in `state.store`.
///
/// Returns: True on success, or false on error, allocation refusal, or unresolved header type.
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
/// assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.objectFile));
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int add(int a, int b) { return a + b; }");
/// state.cstRoot = parsed.root;
/// assert(emitTranslationUnit(state, parsed.root));
/// ---
bool emitTranslationUnit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId tuRoot) @trusted {
	assert(creek.emit_state.validateInvariants(state), "emit state valid before translation unit");

	state.cstRoot = tuRoot;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, tuRoot)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId != rules.externalDeclaration) continue;
		if (!emitExternalDeclaration(state, child)) return false;
	}
	return true;
}

/// Appends the standalone ELF program entry sequence calling `main` and terminating with `std.os.process.exit`.
///
/// Params:
///   state = Emitter state after lowering the translation unit in `EmitMode.executable`.
///
/// Returns: True on success, or false if `main` was not defined or allocation failed.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int main(void) { return 0; }");
/// state.cstRoot = parsed.root;
/// assert(emitTranslationUnit(state, parsed.root));
/// assert(emitProgramEntry(state));
/// ---
bool emitProgramEntry(ref creek.emit_state.EmitState state) {
	if (!state.sawMain)
		return creek.emit_state.failEmit(state, "executable build requires a `main` function");

	state.activeBlock = state.rootBlock;
	state.inFunction = false;
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable u8Doir = doir.core.strings.intern(*state.strings, "std.numbers.u8");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable mainCallee = doir.core.strings.intern(*state.strings, "main");
	immutable rcName = doir.core.strings.intern(*state.strings, "_creek_main_rc");

	if (state.mainTakesArgs) {
		immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		immutable argcVal = creek.emit_state.emitRuntimeInteger(state, intId, 0UL, creek.emit_state.SignKind.positive);
		immutable charPtrPtr = creek.types.makePointer(*state.types, creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.char_)));
		immutable argvType = creek.types.ensureDoirType(*state.types, charPtrPtr, state.typesBlock, *state.strings);
		immutable argvNullComp = creek.emit_state.freshName(state, "_c_argv_c_");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.rootBlock, argvNullComp, argvType, doir.core.strings.intern(*state.strings, "std.pointers.null"), emptyArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting argv null");
		immutable argvVal = creek.emit_state.emitUnaryCall(state, argvType, "std.comptime_to_runtime", argvNullComp);
		immutable doir.core.strings.StringId[2] mainArgs = [argcVal, argvVal];
		if (doir.core.builders.pushCall(state.rootBlock, rcName, intDoir, mainCallee, mainArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting main(argc, argv) call");
	} else {
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.rootBlock, rcName, intDoir, mainCallee, emptyArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting main() call");
	}
	immutable statusName = creek.emit_state.emitUnaryCall(state, u8Doir, "std.numbers.truncate", rcName);
	immutable exitCallee = doir.core.strings.intern(*state.strings, "std.os.process.exit");
	immutable doir.core.strings.StringId[1] exitArgs = [statusName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, voidDoir, exitCallee, exitArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting std.os.process.exit");
	return true;
}


// --- top-level declarations --------------------------------------------------

private bool emitExternalDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId extNode) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, extNode)) {
		immutable childRule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (childRule == rules.functionDefinition)
			return emitFunctionDefinition(state, child);
		if (childRule == rules.declaration)
			return emitFileDeclaration(state, child);
	}
	return true;
}

private bool emitFileDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode) @trusted {
	const rules = &state.grammar.rules;
	immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return true;
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode);
	if (!spec.ok) {
		if (state.unresolvedType) return false;
		return creek.emit_state.failEmit(state, "invalid file-scope declaration specifiers");
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
	scope(exit) fp.dynarray.free(initDecls);
	collectInitDeclarators(state, declNode, initDecls);

	foreach (initDecl; fp.dynarray.slice(initDecls)) {
		if (!emitFileInitDeclarator(state, spec, initDecl)) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting init_declarator list
private void collectInitDeclarators(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.initDeclarator)
			cast(void) fp.dynarray.pushBack(output, child);
		else if (rule != rules.declarationSpecifiers && rule != rules.initializer)
			collectInitDeclarators(state, child, output, depth + 1);
	}
}

private bool emitFileInitDeclarator(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, ecrs.registry.EntityId initDecl) @trusted {
	const rules = &state.grammar.rules;
	immutable declNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
	if (declNode == ecrs.registry.invalidEntity) return true;
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType);
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok) {
		if (state.unresolvedType) return false;
		return creek.emit_state.failEmit(state, "invalid file-scope declarator");
	}
	const nameSlice = fp.string.slice(resolved.name);
	if (nameSlice.length == 0) return true;
	if (spec.isTypedef)
		return creek.emit_state.registerTypedef(state, nameSlice, resolved.fullType);

	immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
	immutable typeKind = creek.types.typeOf(*state.types, resolved.fullType).kind;
	if (typeKind == creek.types.TypeKind.function_)
		return registerFunctionPrototype(state, spec, nameSlice, resolved.fullType, initDecl);
	if (spec.isExtern && initNode == ecrs.registry.invalidEntity)
		return registerExternGlobal(state, nameSlice, resolved.fullType, initDecl);
	return emitGlobalVariable(state, spec, nameSlice, resolved.fullType, initNode);
}

private bool registerFunctionPrototype(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType, ecrs.registry.EntityId initDecl) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning function name");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = fnType;
	entry.kind = creek.emit_state.SymbolKind.functionDecl;
	entry.isStatic = spec.isStatic;
	if (state.mode == creek.emit_state.EmitMode.headerModule) {
		entry.moduleBlock = state.rootBlock.block;
		const qualified = fp.string.joined(fp.string.slice(state.modulePrefix), ".", nameSlice);
		if (qualified.isNull) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory building qualified header symbol name");
		}
		entry.doirName = cast(fp.string.String) qualified.get;
	} else {
		const doirCopy = fp.string.clone(nameSlice);
		if (doirCopy.isNull) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory cloning function DOIR name");
		}
		entry.doirName = cast(fp.string.String) doirCopy.get;
	}
	cast(void) creek.emit_types.extractAsmRename(state, initDecl, entry.linkName);
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool registerExternGlobal(ref creek.emit_state.EmitState state, const(char)[] nameSlice, creek.types.TypeId varType, ecrs.registry.EntityId initDecl) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning extern global name");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.externGlobal;
	if (state.mode == creek.emit_state.EmitMode.headerModule) {
		entry.moduleBlock = state.rootBlock.block;
		const qualified = fp.string.joined(fp.string.slice(state.modulePrefix), ".", nameSlice);
		if (qualified.isNull) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory building qualified extern global name");
		}
		entry.doirName = cast(fp.string.String) qualified.get;
	} else {
		const doirCopy = fp.string.clone(nameSlice);
		if (doirCopy.isNull) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory cloning extern global DOIR name");
		}
		entry.doirName = cast(fp.string.String) doirCopy.get;
	}
	cast(void) creek.emit_types.extractAsmRename(state, initDecl, entry.linkName);
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool emitGlobalVariable(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId varType, ecrs.registry.EntityId initNode) {
	if (state.mode == creek.emit_state.EmitMode.headerModule)
		return registerExternGlobal(state, nameSlice, varType, initNode);

	immutable valDoirType = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoirType = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (valDoirType == doir.core.strings.refused || ptrDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting global variable type");

	immutable symId = doir.core.strings.intern(*state.strings, nameSlice);
	immutable allocCallee = doir.core.strings.intern(*state.strings, "std.static.allocate");
	immutable doir.core.strings.StringId[1] allocArgs = [valDoirType];
	immutable entity = doir.core.builders.pushCall(state.rootBlock, symId, ptrDoirType, allocCallee, allocArgs[]);
	if (entity == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting static allocation");
	if (!spec.isStatic && state.mode == creek.emit_state.EmitMode.objectFile) {
		if (!doir.core.builders.addFlags(*state.store, entity, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory exporting global symbol");
	}
	if (initNode != ecrs.registry.invalidEntity) {
		auto folded = creek.emit_types.evaluateConstantExpr(state, initNode);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind == creek.emit_types.ConstantKind.integer)
			if (!emitComptimeGlobalInit(state, symId, ptrDoirType, valDoirType, folded.signedValue, folded.isUnsigned))
				return false;
	}
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	const doirCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering global variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) doirCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.globalSlot;
	entry.isStatic = spec.isStatic;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool emitComptimeGlobalInit(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotName, doir.core.strings.StringId ptrType, doir.core.strings.StringId valType, long value, bool isUnsigned) {
	immutable fnTypeName = creek.emit_state.freshName(state, "_c_ginit_t_");
	immutable fnName = creek.emit_state.freshName(state, "_c_ginit_");
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable fnTypeEntity = doir.core.builders.pushFunctionType(state.rootBlock, fnTypeName, typeId);
	if (fnTypeEntity == ecrs.registry.invalidEntity) return false;
	immutable slotParam = doir.core.strings.intern(*state.strings, "slot");
	if (doir.core.builders.pushParameter(*state.store, fnTypeEntity, slotParam, ptrType) == ecrs.registry.invalidEntity)
		return false;
	if (!doir.core.builders.setReturnType(*state.store, fnTypeEntity, intDoir)) return false;
	immutable alwaysComp = doir.core.strings.intern(*state.strings, "std.types.always_comptime");
	immutable doir.core.strings.StringId[1] flagArgs = [fnTypeName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, typeId, alwaysComp, flagArgs[]) == ecrs.registry.invalidEntity)
		return false;

	auto bodyBlock = doir.core.builders.pushBlock(state.rootBlock, fnName, fnTypeName);
	if (bodyBlock.block == ecrs.registry.invalidEntity) return false;
	immutable valName = doir.core.strings.intern(*state.strings, "val");
	immutable isNeg = !isUnsigned && value < 0;
	immutable magnitude = isNeg ? (0UL - cast(ulong) value) : cast(ulong) value;
	immutable constVal = isNeg ? doir.core.components.ast.negativeIntegerConstant(magnitude) : doir.core.components.ast.integerConstant(magnitude);
	if (doir.core.builders.pushConstant(bodyBlock, valName, valType, constVal) == ecrs.registry.invalidEntity)
		return false;
	immutable storeCallee = doir.core.strings.intern(*state.strings, "std.pointers.store");
	immutable doir.core.strings.StringId[2] storeArgs = [slotParam, valName];
	if (doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, valType, storeCallee, storeArgs[]) == ecrs.registry.invalidEntity)
		return false;
	immutable okName = doir.core.strings.intern(*state.strings, "ok");
	if (doir.core.builders.pushConstant(bodyBlock, okName, intDoir, doir.core.components.ast.integerConstant(1)) == ecrs.registry.invalidEntity)
		return false;
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable doir.core.strings.StringId[1] retArgs = [okName];
	if (doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), retCallee, retArgs[]) == ecrs.registry.invalidEntity)
		return false;

	immutable doir.core.strings.StringId[1] callArgs = [slotName];
	return doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, intDoir, fnName, callArgs[]) != ecrs.registry.invalidEntity;
}


// --- function definitions ----------------------------------------------------

private bool emitFunctionDefinition(ref creek.emit_state.EmitState state, ecrs.registry.EntityId fnDefNode) @trusted {
	const rules = &state.grammar.rules;
	immutable specNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarationSpecifiers);
	immutable declNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.declarator);
	immutable bodyNode = creek.emit_types.findDirectChild(state, fnDefNode, rules.blockExpression);
	if (specNode == ecrs.registry.invalidEntity || declNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed function definition");

	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode);
	if (!spec.ok) return state.unresolvedType ? false : creek.emit_state.failEmit(state, "invalid function return specifiers");
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType);
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok || creek.types.typeOf(*state.types, resolved.fullType).kind != creek.types.TypeKind.function_)
		return state.unresolvedType ? false : creek.emit_state.failEmit(state, "invalid function declarator");

	const nameSlice = fp.string.slice(resolved.name);
	if (state.mode == creek.emit_state.EmitMode.headerModule)
		return registerFunctionPrototype(state, spec, nameSlice, resolved.fullType, fnDefNode);

	immutable fnDoirType = creek.types.ensureDoirType(*state.types, resolved.fullType, state.typesBlock, *state.strings);
	if (fnDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting function type");

	if (!registerDefinedFunctionSymbol(state, spec, nameSlice, resolved.fullType)) return false;

	immutable fnNameId = doir.core.strings.intern(*state.strings, nameSlice);
	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, fnNameId, fnDoirType);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting function body block");
	if (!spec.isStatic && state.mode == creek.emit_state.EmitMode.objectFile) {
		if (!doir.core.builders.addFlags(*state.store, fnBlock.block, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory marking function Export");
	}
	if (nameSlice == "main") {
		state.sawMain = true;
		state.mainTakesArgs = fp.dynarray.size(creek.types.typeOf(*state.types, resolved.fullType).parameters) >= 2;
	}
	return emitFunctionBody(state, fnBlock, resolved.fullType, fp.dynarray.slice(resolved.parameterNames), nameSlice == "main", bodyNode);
}

private bool registerDefinedFunctionSymbol(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId fnType) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	const doirCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering function symbol");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) doirCopy.get;
	entry.typeId = fnType;
	entry.kind = creek.emit_state.SymbolKind.functionDecl;
	entry.isStatic = spec.isStatic;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool emitFunctionBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder fnBlock, creek.types.TypeId fnType, const(fp.string.String)[] paramNames, bool isMain, ecrs.registry.EntityId bodyNode) {
	immutable savedBlock = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedRet = state.currentReturnType;
	immutable savedTerm = state.blockTerminated;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.inFunction = savedInFn;
		state.currentReturnType = savedRet;
		state.blockTerminated = savedTerm;
	}

	state.activeBlock = fnBlock;
	state.inFunction = true;
	state.currentReturnType = creek.types.typeOf(*state.types, fnType).inner;
	state.blockTerminated = false;

	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	immutable paramCount = fp.dynarray.size(creek.types.typeOf(*state.types, fnType).parameters);
	foreach (index; 0 .. paramCount) {
		immutable paramType = creek.types.typeOf(*state.types, fnType).parameters[index];
		const cName = index < paramNames.length ? fp.string.slice(paramNames[index]) : "";
		if (!spillParameterToSlot(state, index, cName, paramType)) return false;
	}
	if (!emitBlockBody(state, bodyNode, true, 0)) return false;

	if (!state.blockTerminated) {
		immutable retKind = creek.types.typeOf(*state.types, state.currentReturnType).kind;
		if (retKind == creek.types.TypeKind.void_) {
			return emitVoidReturn(state);
		}
		if (isMain) {
			immutable zero = creek.emit_state.emitRuntimeInteger(state, state.currentReturnType, 0UL, creek.emit_state.SignKind.positive);
			return emitValueReturn(state, zero);
		}
		immutable zero = creek.emit_state.emitRuntimeInteger(state, state.currentReturnType, 0UL, creek.emit_state.SignKind.positive);
		return emitValueReturn(state, zero);
	}
	return true;
}

private bool spillParameterToSlot(ref creek.emit_state.EmitState state, size_t index, const(char)[] cName, creek.types.TypeId paramType) {
	if (cName.length == 0) return true;
	immutable valDoir = creek.types.ensureDoirType(*state.types, paramType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, paramType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable slotId = creek.emit_state.freshName(state, "_p_slot_");
	immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
	immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
	if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating parameter slot");

	fp.string.String doirParamName;
	scope(exit) fp.string.free(doirParamName);
	if (!fp.string.concatenate(doirParamName, "_p") || !fp.string.numbers.appendUnsigned(doirParamName, index))
		return creek.emit_state.failEmit(state, "out of memory naming parameter");
	immutable paramRef = doir.core.strings.intern(*state.strings, fp.string.slice(doirParamName));
	if (creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotId, paramRef) == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory storing parameter");

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering parameter symbol");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = paramType;
	entry.kind = creek.emit_state.SymbolKind.localSlot;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}


// --- statements & blocks -----------------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, nested compound block lowering
private bool emitBlockBody(ref creek.emit_state.EmitState state, ecrs.registry.EntityId blockNode, bool isFunctionBody, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "statement nesting limit exceeded");
	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, blockNode)) {
		if (state.blockTerminated) break;
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockItem) {
			if (!emitBlockItem(state, child, depth + 1)) return false;
		} else if (rule == rules.tailExpression && isFunctionBody) {
			immutable tailVal = creek.emit_expr.emitRvalue(state, child, depth + 1);
			if (!tailVal.valid) return false;
			if (creek.types.typeOf(*state.types, state.currentReturnType).kind == creek.types.TypeKind.void_) {
				if (!emitVoidReturn(state)) return false;
			} else {
				immutable converted = creek.emit_state.emitConvert(state, tailVal.doirName, tailVal.typeId, state.currentReturnType);
				if (!emitValueReturn(state, converted)) return false;
			}
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, block item lowering
private bool emitBlockItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId itemNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, itemNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.declaration) return emitLocalDeclaration(state, child, depth + 1);
		return emitStatement(state, child, depth + 1);
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, statement lowering
private bool emitStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.failEmit(state, "statement nesting limit exceeded");
	if (state.blockTerminated) return true;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;

	if (rule == rules.blockExpression) return emitBlockBody(state, node, false, depth + 1);
	if (rule == rules.expressionStatement) return emitExpressionStatement(state, node, depth + 1);
	if (rule == rules.selectionStatement) return emitSelectionStatement(state, node, depth + 1);
	if (rule == rules.iterationStatement) return emitIterationStatement(state, node, depth + 1);
	if (rule == rules.jumpStatement) return emitJumpStatement(state, node, depth + 1);

	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (state.blockTerminated) break;
		if (!emitStatement(state, child, depth + 1)) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, local declaration & SYN-Typedef disambiguation
private bool emitExpressionStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId stmtNode, size_t depth) @trusted {
	immutable exprNode = creek.emit_types.findDirectChild(state, stmtNode, state.grammar.rules.expression);
	if (exprNode == ecrs.registry.invalidEntity) return true;

	// `SYN-Typedef` point 1 & 2: `T * x;` or `T (x);` inside a block parses as expression_statement in context-free PEG.
	if (tryEmitDisambiguatedLocalDecl(state, exprNode)) return !state.failed;

	immutable evaluated = creek.emit_expr.emitExpression(state, exprNode, depth);
	return evaluated.valid;
}

private bool tryEmitDisambiguatedLocalDecl(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode) @trusted {
	const text = creek.emit_types.cstTrimmedText(state, exprNode);
	size_t identEnd = 0;
	while (identEnd < text.length && isIdentByte(text[identEnd])) ++identEnd;
	if (identEnd == 0) return false;
	const leadName = text[0 .. identEnd];
	immutable typedefId = creek.emit_state.lookupTypedef(state, leadName);
	if (typedefId == creek.types.invalidType) return false;

	size_t cursor = identEnd;
	while (cursor < text.length && (text[cursor] == ' ' || text[cursor] == '\t')) ++cursor;
	if (cursor >= text.length) return false;

	// Case 1: `T * x` (with optional extra `*` levels).
	if (text[cursor] == '*') {
		creek.types.TypeId ptrType = typedefId;
		while (cursor < text.length && text[cursor] == '*') {
			ptrType = creek.types.makePointer(*state.types, ptrType);
			++cursor;
			while (cursor < text.length && (text[cursor] == ' ' || text[cursor] == '\t')) ++cursor;
		}
		immutable varStart = cursor;
		while (cursor < text.length && isIdentByte(text[cursor])) ++cursor;
		if (cursor == text.length && cursor > varStart) {
			cast(void) allocateLocalVariable(state, text[varStart .. cursor], ptrType, ecrs.registry.invalidEntity, 0);
			return true;
		}
	}
	// Case 2: `T (x)`.
	if (text[cursor] == '(' && text.length > 0 && text[$ - 1] == ')') {
		const trimmed = text[0 .. $ - 1];
		++cursor;
		while (cursor < trimmed.length && (trimmed[cursor] == ' ' || trimmed[cursor] == '\t')) ++cursor;
		immutable varStart = cursor;
		while (cursor < trimmed.length && isIdentByte(trimmed[cursor])) ++cursor;
		size_t tail = cursor;
		while (tail < trimmed.length && (trimmed[tail] == ' ' || trimmed[tail] == '\t')) ++tail;
		if (tail == trimmed.length && cursor > varStart) {
			cast(void) allocateLocalVariable(state, trimmed[varStart .. cursor], typedefId, ecrs.registry.invalidEntity, 0);
			return true;
		}
	}
	return false;
}

private bool isIdentByte(char byteChar) @safe {
	return (byteChar >= 'a' && byteChar <= 'z') || (byteChar >= 'A' && byteChar <= 'Z')
		|| (byteChar >= '0' && byteChar <= '9') || byteChar == '_';
}

// bounded: `creek.emit_state.maxEmitDepth`, local declaration lowering
private bool emitLocalDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable specNode = creek.emit_types.findDirectChild(state, declNode, rules.declarationSpecifiers);
	if (specNode == ecrs.registry.invalidEntity) return true;
	immutable spec = creek.emit_types.resolveDeclSpecifiers(state, specNode, depth);
	if (!spec.ok) return creek.emit_state.failEmit(state, "invalid local declaration specifiers");

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
	scope(exit) fp.dynarray.free(initDecls);
	collectInitDeclarators(state, declNode, initDecls);

	foreach (initDecl; fp.dynarray.slice(initDecls)) {
		immutable declaratorNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
		if (declaratorNode == ecrs.registry.invalidEntity) continue;
		auto resolved = creek.emit_types.resolveDeclarator(state, declaratorNode, spec.baseType, depth);
		scope(exit) creek.emit_types.freeDeclarator(resolved);
		if (!resolved.ok) return creek.emit_state.failEmit(state, "invalid local declarator");
		const nameSlice = fp.string.slice(resolved.name);
		if (nameSlice.length == 0) continue;
		if (spec.isTypedef) {
			if (!creek.emit_state.registerTypedef(state, nameSlice, resolved.fullType)) return false;
			continue;
		}
		immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
		if (!allocateLocalVariable(state, nameSlice, resolved.fullType, initNode, depth)) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, local stack allocation and initializer
private bool allocateLocalVariable(ref creek.emit_state.EmitState state, const(char)[] cName, creek.types.TypeId varType, ecrs.registry.EntityId initNode, size_t depth) {
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable slotId = creek.emit_state.freshName(state, "_loc_");
	immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
	immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
	if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating local stack slot");

	if (initNode != ecrs.registry.invalidEntity) {
		immutable initValue = creek.emit_expr.emitRvalue(state, initNode, depth + 1);
		if (!initValue.valid) return false;
		immutable converted = creek.emit_state.emitConvert(state, initValue.doirName, initValue.typeId, varType);
		if (creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slotId, converted) == doir.core.strings.refused)
			return creek.emit_state.failEmit(state, "out of memory storing local initializer");
	}
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering local variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.localSlot;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

// bounded: `creek.emit_state.maxEmitDepth`, `if`/`else` lowering
private bool emitSelectionStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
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
	if (condNode == ecrs.registry.invalidEntity || thenNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "unsupported selection statement");

	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth);
	if (!condVal.valid) return false;
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", flag);
	immutable falseLabel = creek.emit_state.freshName(state, "_if_else_");
	immutable endLabel = elseNode != ecrs.registry.invalidEntity ? creek.emit_state.freshName(state, "_if_end_") : falseLabel;

	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", notFlag, falseLabel);
	if (!emitStatement(state, thenNode, depth + 1)) return false;
	immutable thenTerminated = state.blockTerminated;

	if (elseNode != ecrs.registry.invalidEntity) {
		if (!thenTerminated) emitJumpTo(state, endLabel);
		emitPlaceLabel(state, falseLabel);
		state.blockTerminated = false;
		if (!emitStatement(state, elseNode, depth + 1)) return false;
		immutable elseTerminated = state.blockTerminated;
		if (!thenTerminated || !elseTerminated) {
			emitPlaceLabel(state, endLabel);
			state.blockTerminated = false;
		} else {
			state.blockTerminated = true;
		}
	} else {
		emitPlaceLabel(state, falseLabel);
		state.blockTerminated = false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `while`, `for`, `do ... while` lowering
private bool emitIterationStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	if (fp.string.startsWith(raw, "while")) return emitWhileLoop(state, node, depth);
	if (fp.string.startsWith(raw, "for")) return emitForLoop(state, node, depth);
	if (fp.string.startsWith(raw, "do")) return emitDoWhileLoop(state, node, depth);
	return creek.emit_state.failEmit(state, "unsupported iteration statement");
}

// bounded: `creek.emit_state.maxEmitDepth`, `while` loop lowering
private bool emitWhileLoop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable condNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.statement);
	immutable condLabel = creek.emit_state.freshName(state, "_wh_cond_");
	immutable endLabel = creek.emit_state.freshName(state, "_wh_end_");

	emitPlaceLabel(state, condLabel);
	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth);
	if (!condVal.valid) return false;
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", flag);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", notFlag, endLabel);

	if (!fp.dynarray.pushBack(state.loopStack, creek.emit_state.LoopTargets(endLabel, condLabel)))
		return creek.emit_state.failEmit(state, "out of memory pushing loop targets");
	scope(exit) fp.dynarray.removeAt(state.loopStack, fp.dynarray.size(state.loopStack) - 1);

	if (!emitStatement(state, bodyNode, depth + 1)) return false;
	if (!state.blockTerminated) emitJumpTo(state, condLabel);
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `for` loop lowering
private bool emitForLoop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable headerNode = creek.emit_types.findDirectChild(state, node, rules.forHeader);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.statement);
	if (headerNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed for loop");

	if (!creek.emit_state.pushScope(state)) return false;
	scope(exit) creek.emit_state.popScope(state);

	ecrs.registry.EntityId initNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId condNode = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId stepNode = ecrs.registry.invalidEntity;
	splitForHeader(state, headerNode, initNode, condNode, stepNode);

	if (initNode != ecrs.registry.invalidEntity) {
		if (!emitForInit(state, initNode, depth + 1)) return false;
	}
	immutable condLabel = creek.emit_state.freshName(state, "_for_cond_");
	immutable stepLabel = creek.emit_state.freshName(state, "_for_step_");
	immutable endLabel = creek.emit_state.freshName(state, "_for_end_");

	emitPlaceLabel(state, condLabel);
	if (condNode != ecrs.registry.invalidEntity) {
		immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth + 1);
		if (!condVal.valid) return false;
		immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
		immutable notFlag = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.numbers.u1"), "std.logical_not", flag);
		cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", notFlag, endLabel);
	}

	if (!fp.dynarray.pushBack(state.loopStack, creek.emit_state.LoopTargets(endLabel, stepLabel)))
		return creek.emit_state.failEmit(state, "out of memory pushing for-loop targets");
	scope(exit) fp.dynarray.removeAt(state.loopStack, fp.dynarray.size(state.loopStack) - 1);

	if (!emitStatement(state, bodyNode, depth + 1)) return false;
	emitPlaceLabel(state, stepLabel);
	state.blockTerminated = false;
	if (stepNode != ecrs.registry.invalidEntity) {
		if (!creek.emit_expr.emitExpression(state, stepNode, depth + 1).valid) return false;
	}
	emitJumpTo(state, condLabel);
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

private void splitForHeader(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId headerNode, ref ecrs.registry.EntityId initNode, ref ecrs.registry.EntityId condNode, ref ecrs.registry.EntityId stepNode) @trusted {
	const rules = &state.grammar.rules;
	const headerText = creek.emit_types.cstTrimmedText(state, headerNode);
	size_t firstSemi = fp.pointer.notFound;
	size_t secondSemi = fp.pointer.notFound;
	immutable headerStart = parse.cst.spanOf(*state.store, headerNode).startByte;
	foreach (offset, byteChar; headerText) {
		if (byteChar == ';') {
			if (firstSemi == fp.pointer.notFound) firstSemi = offset;
			else if (secondSemi == fp.pointer.notFound) secondSemi = offset;
		}
	}
	foreach (child; parse.cst.childrenOf(*state.store, headerNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.forInit) {
			initNode = child;
		} else if (rule == rules.expression) {
			immutable relPos = parse.cst.spanOf(*state.store, child).startByte - headerStart;
			if (secondSemi != fp.pointer.notFound && relPos > secondSemi) stepNode = child;
			else condNode = child;
		}
	}
}

// bounded: `creek.emit_state.maxEmitDepth`, `for` initializer
private bool emitForInit(ref creek.emit_state.EmitState state, ecrs.registry.EntityId forInitNode, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, forInitNode)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.declaration) return emitLocalDeclaration(state, child, depth);
		if (rule == rules.expression) return creek.emit_expr.emitExpression(state, child, depth).valid;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `do ... while` loop lowering
private bool emitDoWhileLoop(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.statement);
	immutable condNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable topLabel = creek.emit_state.freshName(state, "_do_top_");
	immutable condLabel = creek.emit_state.freshName(state, "_do_cond_");
	immutable endLabel = creek.emit_state.freshName(state, "_do_end_");

	emitPlaceLabel(state, topLabel);
	if (!fp.dynarray.pushBack(state.loopStack, creek.emit_state.LoopTargets(endLabel, condLabel)))
		return creek.emit_state.failEmit(state, "out of memory pushing do-while targets");
	scope(exit) fp.dynarray.removeAt(state.loopStack, fp.dynarray.size(state.loopStack) - 1);

	if (!emitStatement(state, bodyNode, depth + 1)) return false;
	emitPlaceLabel(state, condLabel);
	state.blockTerminated = false;
	immutable condVal = creek.emit_expr.emitRvalue(state, condNode, depth + 1);
	if (!condVal.valid) return false;
	immutable flag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	cast(void) creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to_if", flag, topLabel);
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `return`, `break`, `continue`
private bool emitJumpStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	if (fp.string.startsWith(raw, "break")) {
		immutable loopDepth = fp.dynarray.size(state.loopStack);
		if (loopDepth == 0) return creek.emit_state.failEmit(state, "`break` outside loop");
		emitJumpTo(state, state.loopStack[loopDepth - 1].breakLabel);
		return true;
	}
	if (fp.string.startsWith(raw, "continue")) {
		immutable loopDepth = fp.dynarray.size(state.loopStack);
		if (loopDepth == 0) return creek.emit_state.failEmit(state, "`continue` outside loop");
		emitJumpTo(state, state.loopStack[loopDepth - 1].continueLabel);
		return true;
	}
	if (fp.string.startsWith(raw, "return")) {
		immutable exprNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.expression);
		if (exprNode == ecrs.registry.invalidEntity || creek.types.typeOf(*state.types, state.currentReturnType).kind == creek.types.TypeKind.void_) {
			if (exprNode != ecrs.registry.invalidEntity && !creek.emit_expr.emitExpression(state, exprNode, depth).valid)
				return false;
			return emitVoidReturn(state);
		}
		immutable returnValue = creek.emit_expr.emitRvalue(state, exprNode, depth);
		if (!returnValue.valid) return false;
		immutable converted = creek.emit_state.emitConvert(state, returnValue.doirName, returnValue.typeId, state.currentReturnType);
		return emitValueReturn(state, converted);
	}
	return creek.emit_state.failEmit(state, "unsupported jump statement");
}

private void emitPlaceLabel(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelName) {
	immutable labelType = doir.core.strings.intern(*state.strings, "std.label");
	immutable placeCallee = doir.core.strings.intern(*state.strings, "std.place_label");
	immutable doir.core.strings.StringId[0] emptyArgs;
	cast(void) doir.core.builders.pushCall(state.activeBlock, labelName, labelType, placeCallee, emptyArgs[]);
}

private void emitJumpTo(ref creek.emit_state.EmitState state, doir.core.strings.StringId labelName) {
	cast(void) creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.jump_to", labelName);
	state.blockTerminated = true;
}

private bool emitVoidReturn(ref creek.emit_state.EmitState state) {
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable nothingArg = doir.core.strings.intern(*state.strings, "std.nothing");
	immutable doir.core.strings.StringId[1] arguments = [nothingArg];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, retCallee, arguments[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting void return");
	state.blockTerminated = true;
	return true;
}

private bool emitValueReturn(ref creek.emit_state.EmitState state, doir.core.strings.StringId valueName) {
	if (valueName == doir.core.strings.refused) return false;
	immutable deduced = doir.core.strings.intern(*state.strings, "_");
	immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
	immutable doir.core.strings.StringId[1] arguments = [valueName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, deduced, retCallee, arguments[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting return");
	state.blockTerminated = true;
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Statements, loops, SYN-Typedef local declarations, and program entry lower cleanly into DOIR IR.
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

	static immutable string program =
		"typedef int my_int;\n" ~
		"int sum_to(int n) {\n" ~
		"	my_int acc = 0;\n" ~
		"	my_int *ptr;\n" ~
		"	ptr = &acc;\n" ~
		"	for (int i = 1; i <= n; i++) {\n" ~
		"		*ptr += i;\n" ~
		"	}\n" ~
		"	return acc;\n" ~
		"}\n" ~
		"int main(void) { return sum_to(5); }\n";
	auto parsed = creek.syntax.grammar.parseInto(grammar, store, program);
	assert(parsed.ok, "program parses");
	assert(emitTranslationUnit(state, parsed.root), "program lowers to DOIR");
	assert(emitProgramEntry(state), "program entry emits");
}
