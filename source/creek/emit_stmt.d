/// Statement, block, declaration, function, and translation-unit lowering over `libparse` CSTs (`SYN-Typedef`, `CK-Store`).
module creek.emit_stmt;

static import creek.emit_expr;
static import creek.emit_init;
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

/// Scans `tuRoot` before lowering and records every non-static function definition and global variable definition in `state.definedAcrossUnits` so forward cross-TU `extern` references resolve cleanly.
///
/// Params:
///   state = Emitter state.
///   tuRoot = `translation_unit` CST root entity in `state.store`.
///
/// Returns: True on success, or false on allocation refusal.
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
/// auto parsed = creek.syntax.grammar.parseInto(grammar, store, "int shared_fn(void) { return 1; } static int priv(void) { return 2; }");
/// assert(collectUnitDefinedSymbols(state, parsed.root));
/// assert(creek.emit_state.isDefinedAcrossUnits(state, "shared_fn"));
/// assert(!creek.emit_state.isDefinedAcrossUnits(state, "priv"));
/// ---
bool collectUnitDefinedSymbols(ref creek.emit_state.EmitState state, ecrs.registry.EntityId tuRoot) @trusted {
	state.cstRoot = tuRoot;
	const rules = &state.grammar.rules;
	foreach (extNode; parse.cst.childrenOf(*state.store, tuRoot)) {
		if (parse.cst.syntaxNodeOf(*state.store, extNode).ruleId != rules.externalDeclaration) continue;
		foreach (child; parse.cst.childrenOf(*state.store, extNode)) {
			immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
			if (rule == rules.functionDefinition) {
				immutable specNode = creek.emit_types.findDirectChild(state, child, rules.declarationSpecifiers);
				immutable declNode = creek.emit_types.findDirectChild(state, child, rules.declarator);
				if (specNode != ecrs.registry.invalidEntity && declNode != ecrs.registry.invalidEntity && !specHasStorageWord(state, specNode, "static")) {
					const name = extractDeclaratorNameCst(state, declNode);
					if (name.length > 0 && !creek.emit_state.registerCrossUnitDef(state, name)) return false;
				}
			} else if (rule == rules.declaration) {
				immutable specNode = creek.emit_types.findDirectChild(state, child, rules.declarationSpecifiers);
				if (specNode == ecrs.registry.invalidEntity) continue;
				if (specHasStorageWord(state, specNode, "static") || specHasStorageWord(state, specNode, "extern") || specHasStorageWord(state, specNode, "typedef"))
					continue;
				fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initDecls;
				scope(exit) fp.dynarray.free(initDecls);
				collectInitDeclarators(state, child, initDecls);
				foreach (initDecl; fp.dynarray.slice(initDecls)) {
					immutable declNode = creek.emit_types.findDirectChild(state, initDecl, rules.declarator);
					if (declNode == ecrs.registry.invalidEntity || declaratorLooksLikeFunctionCst(state, declNode)) continue;
					const name = extractDeclaratorNameCst(state, declNode);
					if (name.length > 0 && !creek.emit_state.registerCrossUnitDef(state, name)) return false;
				}
			}
		}
	}
	return true;
}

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
		if (childRule == rules.staticAssertDeclaration)
			return creek.emit_types.evaluateStaticAssert(state, child);
		if (childRule == rules.functionDefinition)
			return emitFunctionDefinition(state, child);
		if (childRule == rules.declaration)
			return emitFileDeclaration(state, child);
	}
	return true;
}

private bool emitFileDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declNode) @trusted {
	const rules = &state.grammar.rules;
	immutable saNode = creek.emit_types.findDirectChild(state, declNode, rules.staticAssertDeclaration);
	if (saNode != ecrs.registry.invalidEntity)
		return creek.emit_types.evaluateStaticAssert(state, saNode);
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
	auto resolved = creek.emit_types.resolveDeclarator(state, declNode, spec.baseType, 0, creek.emit_types.specQualifiers(spec));
	scope(exit) creek.emit_types.freeDeclarator(resolved);
	if (!resolved.ok) {
		if (state.unresolvedType) return false;
		return creek.emit_state.failEmit(state, "invalid file-scope declarator");
	}
	const nameSlice = fp.string.slice(resolved.name);
	if (nameSlice.length == 0) return true;
	if (spec.isTypedef)
		return creek.emit_state.registerTypedef(state, nameSlice, resolved.fullType, resolved.topQuals);

	immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
	creek.types.TypeId fullType = resolved.fullType;
	if (spec.isAuto && !spec.hasTypeSpec) {
		if (initNode == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "`auto` declaration requires an initializer");
		fullType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode));
		if (fullType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "cannot deduce type for `auto` declaration");
	}
	immutable typeKind = creek.types.typeOf(*state.types, fullType).kind;
	if (typeKind == creek.types.TypeKind.function_)
		return registerFunctionPrototype(state, spec, nameSlice, fullType, initDecl);
	if (spec.isExtern && initNode == ecrs.registry.invalidEntity)
		return registerExternGlobal(state, spec, nameSlice, fullType, resolved.topQuals, initDecl);
	return emitGlobalVariable(state, spec, nameSlice, fullType, resolved.topQuals, initNode);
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
		auto mangled = makeUnitDoirName(state, nameSlice, spec.isStatic);
		if (fp.string.size(mangled) == 0) {
			creek.emit_state.freeSymbolEntry(entry);
			return creek.emit_state.failEmit(state, "out of memory cloning function DOIR name");
		}
		entry.doirName = mangled;
	}
	cast(void) creek.emit_types.extractAsmRename(state, initDecl, entry.linkName);
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private bool registerExternGlobal(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initDecl) {
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) return creek.emit_state.failEmit(state, "out of memory cloning extern global name");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.externGlobal;
	entry.isThreadLocal = spec.isThreadLocal;
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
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

private ecrs.registry.EntityId emitStaticAllocation(ref creek.emit_state.EmitState state, doir.core.strings.StringId symId, doir.core.strings.StringId valDoirType, doir.core.strings.StringId ptrDoirType, bool isThreadLocal, size_t alignBytes) {
	if (alignBytes > 0) {
		immutable alignConst = creek.emit_state.freshName(state, "_c_sal_");
		immutable ptrSizeId = doir.core.strings.intern(*state.strings, "std.pointer_sized");
		if (doir.core.builders.pushConstant(state.rootBlock, alignConst, ptrSizeId, doir.core.components.ast.integerConstant(cast(ulong) alignBytes)) == ecrs.registry.invalidEntity)
			return ecrs.registry.invalidEntity;
		const calleeName = isThreadLocal ? "std.static.allocate_thread_local_aligned" : "std.static.allocate_aligned";
		immutable callee = doir.core.strings.intern(*state.strings, calleeName);
		immutable doir.core.strings.StringId[2] allocArgs = [valDoirType, alignConst];
		return doir.core.builders.pushCall(state.rootBlock, symId, ptrDoirType, callee, allocArgs[]);
	}
	const calleeName = isThreadLocal ? "std.static.allocate_thread_local" : "std.static.allocate";
	immutable callee = doir.core.strings.intern(*state.strings, calleeName);
	immutable doir.core.strings.StringId[1] allocArgs = [valDoirType];
	return doir.core.builders.pushCall(state.rootBlock, symId, ptrDoirType, callee, allocArgs[]);
}

private bool emitGlobalVariable(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] nameSlice, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initNode) {
	if (state.mode == creek.emit_state.EmitMode.headerModule)
		return registerExternGlobal(state, spec, nameSlice, varType, topQuals, initNode);

	varType = creek.emit_init.inferArrayTypeFromInitializer(state, varType, initNode);
	immutable valDoirType = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoirType = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (valDoirType == doir.core.strings.refused || ptrDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting global variable type");

	auto mangledName = makeUnitDoirName(state, nameSlice, spec.isStatic);
	if (fp.string.size(mangledName) == 0)
		return creek.emit_state.failEmit(state, "out of memory building global DOIR name");
	immutable symId = doir.core.strings.intern(*state.strings, fp.string.slice(mangledName));
	immutable entity = emitStaticAllocation(state, symId, valDoirType, ptrDoirType, spec.isThreadLocal, spec.alignBytes);
	if (entity == ecrs.registry.invalidEntity) {
		fp.string.free(mangledName);
		return creek.emit_state.failEmit(state, "out of memory emitting static allocation");
	}
	if (!spec.isStatic && state.mode == creek.emit_state.EmitMode.objectFile) {
		if (!doir.core.builders.addFlags(*state.store, entity, doir.core.components.ast.Flags.Export)) {
			fp.string.free(mangledName);
			return creek.emit_state.failEmit(state, "out of memory exporting global symbol");
		}
	}
	// Register before initializing so self-referential static initializers (`&g`) resolve `g`.
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(nameSlice);
	if (nameCopy.isNull) {
		fp.string.free(mangledName);
		return creek.emit_state.failEmit(state, "out of memory registering global variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = mangledName;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.globalSlot;
	entry.isStatic = spec.isStatic;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	entry.isThreadLocal = spec.isThreadLocal;
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	attachConstexprValue(state, entry, spec.isConstexpr, initNode, varType, 0);
	if (creek.emit_state.registerSymbol(state, entry) is null) return false;

	immutable isReadOnly = spec.isConst && !spec.isVolatile && !spec.isThreadLocal;
	immutable freeze = isReadOnly
		? creek.emit_init.FreezeKind.readOnly
		: creek.emit_init.FreezeKind.mutable_;
	return creek.emit_init.emitGlobalInitializer(state, symId, varType, initNode, freeze);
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

	auto mangledFn = makeUnitDoirName(state, nameSlice, spec.isStatic);
	scope(exit) fp.string.free(mangledFn);
	immutable fnNameId = doir.core.strings.intern(*state.strings, fp.string.slice(mangledFn));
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
	auto doirOwned = makeUnitDoirName(state, nameSlice, spec.isStatic);
	if (nameCopy.isNull || fp.string.size(doirOwned) == 0) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		fp.string.free(doirOwned);
		return creek.emit_state.failEmit(state, "out of memory registering function symbol");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = doirOwned;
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
		creek.emit_state.clearGotoLabels(state);
		state.activeBlock.block = savedBlock;
		state.inFunction = savedInFn;
		state.currentReturnType = savedRet;
		state.blockTerminated = savedTerm;
	}

	creek.emit_state.clearGotoLabels(state);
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
		if (retKind == creek.types.TypeKind.void_) return emitVoidReturn(state);
		if (creek.types.isFloatKind(retKind)) {
			immutable zeroF = creek.emit_state.emitRuntimeFloat(state, state.currentReturnType, 0.0);
			return emitValueReturn(state, zeroF);
		}
		if (creek.types.isIntegerKind(retKind) || isMain) {
			immutable zero = creek.emit_state.emitRuntimeInteger(state, state.currentReturnType, 0UL, creek.emit_state.SignKind.positive);
			return emitValueReturn(state, zero);
		}
		immutable retDoir = creek.types.ensureDoirType(*state.types, state.currentReturnType, state.typesBlock, *state.strings);
		immutable ptrType = creek.types.makePointer(*state.types, state.currentReturnType);
		immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
		immutable tmpSlot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", retDoir);
		immutable zeroLoaded = creek.emit_state.emitUnaryCall(state, retDoir, "std.pointers.load", tmpSlot);
		return emitValueReturn(state, zeroLoaded);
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
		if (state.blockTerminated && !subtreeContainsLabel(state, child)) continue;
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.blockItem) {
			if (!emitBlockItem(state, child, depth + 1)) return false;
		} else if (rule == rules.tailExpression && isFunctionBody && !state.blockTerminated) {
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
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.labeledItem) return emitLabeledItem(state, node, depth + 1);
	if (state.blockTerminated && !subtreeContainsLabel(state, node)) return true;

	if (rule == rules.blockExpression) return emitBlockBody(state, node, false, depth + 1);
	if (rule == rules.expressionStatement) return emitExpressionStatement(state, node, depth + 1);
	if (rule == rules.selectionStatement) return emitSelectionStatement(state, node, depth + 1);
	if (rule == rules.iterationStatement) return emitIterationStatement(state, node, depth + 1);
	if (rule == rules.jumpStatement) return emitJumpStatement(state, node, depth + 1);

	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (state.blockTerminated && !subtreeContainsLabel(state, child)) continue;
		if (!emitStatement(state, child, depth + 1)) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a dead subtree contains a reachable `label`
private bool subtreeContainsLabel(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return false;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == state.grammar.rules.label || rule == state.grammar.rules.labeledItem) return true;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (subtreeContainsLabel(state, child, depth + 1)) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, `case`, `default`, and `goto` labeled statements
private bool emitLabeledItem(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.label) {
			if (!placeCstLabel(state, child)) return false;
		} else if (rule == rules.declaration) {
			if (!emitLocalDeclaration(state, child, depth + 1)) return false;
		} else {
			if (!emitStatement(state, child, depth + 1)) return false;
		}
	}
	return true;
}

private bool placeCstLabel(ref creek.emit_state.EmitState state, ecrs.registry.EntityId labelNode) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, labelNode);
	if (fp.string.startsWith(raw, "case") || fp.string.startsWith(raw, "default")) {
		immutable swLabel = creek.emit_state.lookupSwitchLabel(state, labelNode);
		if (swLabel == doir.core.strings.refused)
			return creek.emit_state.failEmit(state, "`case`/`default` label outside switch statement");
		emitPlaceLabel(state, swLabel);
		state.blockTerminated = false;
		return true;
	}
	immutable identNode = creek.emit_types.findDirectChild(state, labelNode, state.grammar.rules.identifier);
	const labelName = creek.emit_types.extractIdentifierText(state, identNode);
	if (labelName.length == 0) return creek.emit_state.failEmit(state, "malformed statement label");
	immutable doirLabel = creek.emit_state.getOrCreateGotoLabel(state, labelName);
	if (doirLabel == doir.core.strings.refused) return creek.emit_state.failEmit(state, "out of memory registering goto label");
	emitPlaceLabel(state, doirLabel);
	state.blockTerminated = false;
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
			cast(void) allocateLocalVariable(state, text[varStart .. cursor], ptrType, creek.types.PointerQualifiers.none, 0, false, ecrs.registry.invalidEntity, 0);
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
			cast(void) allocateLocalVariable(state, trimmed[varStart .. cursor], typedefId, creek.types.PointerQualifiers.none, 0, false, ecrs.registry.invalidEntity, 0);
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
	immutable saNode = creek.emit_types.findDirectChild(state, declNode, rules.staticAssertDeclaration);
	if (saNode != ecrs.registry.invalidEntity)
		return creek.emit_types.evaluateStaticAssert(state, saNode, depth);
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
		auto resolved = creek.emit_types.resolveDeclarator(state, declaratorNode, spec.baseType, depth, creek.emit_types.specQualifiers(spec));
		scope(exit) creek.emit_types.freeDeclarator(resolved);
		if (!resolved.ok) return creek.emit_state.failEmit(state, "invalid local declarator");
		const nameSlice = fp.string.slice(resolved.name);
		if (nameSlice.length == 0) continue;
		if (spec.isTypedef) {
			if (!creek.emit_state.registerTypedef(state, nameSlice, resolved.fullType, resolved.topQuals)) return false;
			continue;
		}
		immutable initNode = creek.emit_types.findDirectChild(state, initDecl, rules.initializer);
		creek.types.TypeId fullType = resolved.fullType;
		if (spec.isAuto && !spec.hasTypeSpec) {
			if (initNode == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "`auto` declaration requires an initializer");
			fullType = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, initNode, depth + 1));
			if (fullType == creek.types.invalidType)
				return creek.emit_state.failEmit(state, "cannot deduce type for `auto` declaration");
		}
		if (resolved.vlaLengthExpr != ecrs.registry.invalidEntity) {
			if (!allocateVlaVariable(state, spec, nameSlice, fullType, resolved.topQuals, resolved.vlaLengthExpr, depth)) return false;
		} else if (spec.isStatic || spec.isThreadLocal) {
			if (!allocateStaticLocalVariable(state, spec, nameSlice, fullType, resolved.topQuals, initNode, depth)) return false;
		} else {
			if (!allocateLocalVariable(state, nameSlice, fullType, resolved.topQuals, spec.alignBytes, spec.isConstexpr, initNode, depth)) return false;
		}
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, function-scoped static or thread_local variable allocation & comptime init
private bool allocateStaticLocalVariable(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] cName, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId initNode, size_t depth) {
	varType = creek.emit_init.inferArrayTypeFromInitializer(state, varType, initNode, depth + 1);
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable mangledId = creek.emit_state.freshName(state, "_c_sloc_");
	if (emitStaticAllocation(state, mangledId, valDoir, ptrDoir, spec.isThreadLocal, spec.alignBytes) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating static local variable");

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, mangledId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering static local variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = varType;
	entry.kind = creek.emit_state.SymbolKind.globalSlot;
	entry.isStatic = true;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	entry.isThreadLocal = spec.isThreadLocal;
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	attachConstexprValue(state, entry, spec.isConstexpr, initNode, varType, depth);
	if (creek.emit_state.registerSymbol(state, entry) is null) return false;

	immutable isReadOnly = spec.isConst && !spec.isVolatile && !spec.isThreadLocal;
	immutable freeze = isReadOnly
		? creek.emit_init.FreezeKind.readOnly
		: creek.emit_init.FreezeKind.mutable_;
	return creek.emit_init.emitGlobalInitializer(state, mangledId, varType, initNode, freeze, depth + 1);
}

// bounded: `creek.emit_state.maxEmitDepth`, local variable-length array (VLA) allocation with deferred cleanup
private bool allocateVlaVariable(ref creek.emit_state.EmitState state, ref const creek.emit_types.DeclSpecResult spec, const(char)[] cName, creek.types.TypeId arrayType, creek.types.PointerQualifiers topQuals, ecrs.registry.EntityId lengthExpr, size_t depth) {
	immutable elemType = creek.types.typeOf(*state.types, arrayType).inner;
	immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
	immutable lenVal = creek.emit_expr.emitRvalue(state, lengthExpr, depth + 1);
	if (!lenVal.valid) return false;
	immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable u64Doir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	immutable lenU64 = creek.emit_state.emitConvert(state, lenVal.doirName, lenVal.typeId, u64Id);
	immutable elemSizeComp = creek.emit_state.emitUnaryCall(state, u64Doir, "creek.ops.sizeof_bytes", elemDoir);
	immutable elemSizeRt = creek.emit_state.emitUnaryCall(state, u64Doir, "std.comptime_to_runtime", elemSizeComp);
	immutable byteCount = creek.emit_state.emitBinaryCall(state, u64Doir, "std.integer.multiply", lenU64, elemSizeRt);

	size_t vlaAlign = creek.types.typeAlignBytes(*state.types, elemType);
	if (spec.alignBytes > vlaAlign) vlaAlign = spec.alignBytes;
	if (vlaAlign < 8) vlaAlign = 8;
	immutable alignRt = creek.emit_state.emitRuntimeInteger(state, u64Id, cast(ulong) vlaAlign, creek.emit_state.SignKind.positive);
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable rawPtr = creek.emit_state.emitBinaryCall(state, bpDoir, "std.os.heap.allocate", byteCount, alignRt);
	if (rawPtr == doir.core.strings.refused) return creek.emit_state.failEmit(state, "out of memory emitting VLA allocation");

	immutable deferBlockName = creek.emit_state.freshName(state, "_vla_free_");
	immutable blockType = doir.core.strings.intern(*state.strings, "block");
	auto cleanupBlock = doir.core.builders.pushBlock(state.activeBlock, deferBlockName, blockType);
	if (cleanupBlock.block == ecrs.registry.invalidEntity) return creek.emit_state.failEmit(state, "out of memory emitting VLA cleanup block");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[1] freeArgs = [rawPtr];
	immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
	if (doir.core.builders.pushCall(cleanupBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.os.heap.free"), freeArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(cleanupBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.block_result"), nothingArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting VLA defer cleanup");
	immutable doir.core.strings.StringId[1] deferArgs = [deferBlockName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.defer"), deferArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory registering VLA defer");

	immutable ptrType = creek.types.makePointer(*state.types, elemType, topQuals);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable ptrPtrType = creek.types.makePointer(*state.types, ptrType);
	immutable ptrPtrDoir = creek.types.ensureDoirType(*state.types, ptrPtrType, state.typesBlock, *state.strings);
	immutable typedPtr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.reinterpret_bits", rawPtr);
	immutable slotId = creek.emit_state.emitUnaryCall(state, ptrPtrDoir, "std.stack.allocate", ptrDoir);
	if (creek.emit_state.emitBinaryCall(state, ptrDoir, "std.pointers.store", slotId, typedPtr) == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory storing VLA slot");

	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(cName);
	const slotCopy = fp.string.clone(doir.core.strings.text(*state.strings, slotId));
	if (nameCopy.isNull || slotCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!slotCopy.isNull) { auto owned = cast(fp.string.String) slotCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory registering VLA variable");
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = cast(fp.string.String) slotCopy.get;
	entry.typeId = ptrType;
	entry.kind = creek.emit_state.SymbolKind.localSlot;
	entry.vlaSizeName = byteCount;
	entry.isVla = true;
	entry.doirMaterialized = true;
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

// bounded: `creek.emit_state.maxEmitDepth`, local stack allocation and initializer
private bool allocateLocalVariable(ref creek.emit_state.EmitState state, const(char)[] cName, creek.types.TypeId varType, creek.types.PointerQualifiers topQuals, size_t alignBytes, bool isConstexpr, ecrs.registry.EntityId initNode, size_t depth) {
	varType = creek.emit_init.inferArrayTypeFromInitializer(state, varType, initNode, depth + 1);
	immutable valDoir = creek.types.ensureDoirType(*state.types, varType, state.typesBlock, *state.strings);
	immutable ptrType = creek.types.makePointer(*state.types, varType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	immutable slotId = creek.emit_state.freshName(state, "_loc_");
	if (alignBytes > 0) {
		immutable alignConst = creek.emit_state.freshName(state, "_c_lal_");
		immutable ptrSizeId = doir.core.strings.intern(*state.strings, "std.pointer_sized");
		if (doir.core.builders.pushConstant(state.activeBlock, alignConst, ptrSizeId, doir.core.components.ast.integerConstant(cast(ulong) alignBytes)) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting stack alignment constant");
		immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate_aligned");
		immutable doir.core.strings.StringId[2] allocArgs = [valDoir, alignConst];
		if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory allocating aligned local stack slot");
	} else {
		immutable allocCallee = doir.core.strings.intern(*state.strings, "std.stack.allocate");
		immutable doir.core.strings.StringId[1] allocArgs = [valDoir];
		if (doir.core.builders.pushCall(state.activeBlock, slotId, ptrDoir, allocCallee, allocArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory allocating local stack slot");
	}

	if (initNode != ecrs.registry.invalidEntity && !creek.emit_init.emitLocalInitializer(state, slotId, varType, initNode, depth + 1))
		return false;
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
	entry.isVolatile = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	entry.isAtomic = (cast(ubyte) topQuals & cast(ubyte) creek.types.PointerQualifiers.atomic_) != 0;
	attachConstexprValue(state, entry, isConstexpr, initNode, varType, depth);
	return creek.emit_state.registerSymbol(state, entry) !is null;
}

private void attachConstexprValue(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry entry, bool isConstexpr, ecrs.registry.EntityId initNode, creek.types.TypeId varType, size_t depth) {
	if (!isConstexpr || initNode == ecrs.registry.invalidEntity) return;
	auto folded = creek.emit_types.evaluateConstantExpr(state, initNode, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind == creek.emit_types.ConstantKind.integer) {
		entry.hasConstexprValue = true;
		entry.constantValue = folded.signedValue;
		entry.isUnsignedConstant = !creek.types.isSignedKind(creek.types.typeOf(*state.types, varType).kind);
	}
}

private fp.string.String makeUnitDoirName(ref const creek.emit_state.EmitState state, const(char)[] nameSlice, bool isStatic) {
	if (state.tuCount > 1 && isStatic) {
		fp.string.String mangled;
		if (!fp.string.concatenate(mangled, "_c_tu") || !fp.string.numbers.appendUnsigned(mangled, cast(ulong) state.tuIndex)
			|| !fp.string.concatenate(mangled, "_") || !fp.string.concatenate(mangled, nameSlice)) {
			fp.string.free(mangled);
			return fp.string.String.init;
		}
		return mangled;
	}
	const copy = fp.string.clone(nameSlice);
	return copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get;
}

// bounded: `creek.emit_state.maxEmitDepth`, scanning declaration_specifiers for one storage class keyword
private bool specHasStorageWord(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, const(char)[] targetWord, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return false;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.storageClassSpecifier)
		return creek.emit_types.extractIdentifierText(state, node) == targetWord;
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (specHasStorageWord(state, child, targetWord, depth + 1)) return true;
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, extracting the declared identifier name directly from a declarator CST
private const(char)[] extractDeclaratorNameCst(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return null;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.qualifiedIdentifier) return creek.emit_types.extractIdentifierText(state, node);
	if (rule == rules.declaratorSuffix || rule == rules.arrayDeclaratorSuffix || rule == rules.functionDeclaratorSuffix)
		return null;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		const found = extractDeclaratorNameCst(state, child, depth + 1);
		if (found.length > 0) return found;
	}
	return null;
}

// bounded: `creek.emit_state.maxEmitDepth`, checking whether a top-level declarator is a function prototype
private bool declaratorLooksLikeFunctionCst(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId declNode, size_t depth = 0) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || declNode == ecrs.registry.invalidEntity) return false;
	const rules = &state.grammar.rules;
	immutable direct = creek.emit_types.findDirectChild(state, declNode, rules.directDeclarator);
	if (direct == ecrs.registry.invalidEntity) return false;
	foreach (child; parse.cst.childrenOf(*state.store, direct)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.functionDeclaratorSuffix) return true;
		if (rule == rules.declaratorSuffix && creek.emit_types.findDirectChild(state, child, rules.functionDeclaratorSuffix) != ecrs.registry.invalidEntity)
			return true;
	}
	return false;
}

// bounded: `creek.emit_state.maxEmitDepth`, `if`/`else` and `switch` lowering
private bool emitSelectionStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	if (fp.string.startsWith(creek.emit_types.cstTrimmedText(state, node), "switch"))
		return emitSwitchStatement(state, node, depth);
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

private struct SwitchDispatchArm {
	long caseValue = 0;
	bool isUnsigned = false;
	doir.core.strings.StringId labelName = doir.core.strings.unnamed;
}

// bounded: `creek.emit_state.maxEmitDepth`, `switch` pre-scan, dispatch, and body lowering
private bool emitSwitchStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const rules = &state.grammar.rules;
	immutable exprNode = creek.emit_types.findDirectChild(state, node, rules.expression);
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, rules.statement);
	if (exprNode == ecrs.registry.invalidEntity || bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed switch statement");

	immutable rawVal = creek.emit_expr.emitRvalue(state, exprNode, depth + 1);
	if (!rawVal.valid) return false;
	immutable promotedType = creek.types.integerPromote(*state.types, rawVal.typeId);
	immutable switchVal = creek.emit_state.emitConvert(state, rawVal.doirName, rawVal.typeId, promotedType);

	creek.emit_state.SwitchFrame frame;
	fp.dynarray.DynamicArray!SwitchDispatchArm arms;
	scope(exit) fp.dynarray.free(arms);
	doir.core.strings.StringId defaultLabel = doir.core.strings.refused;
	if (!collectSwitchLabels(state, bodyNode, frame, arms, defaultLabel, depth + 1)) {
		fp.dynarray.free(frame.bindings);
		return false;
	}

	immutable endLabel = creek.emit_state.freshName(state, "_sw_end_");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.numbers.u1");
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	foreach (ref arm; fp.dynarray.slice(arms)) {
		immutable isNeg = !arm.isUnsigned && arm.caseValue < 0 && creek.types.isSignedKind(creek.types.typeOf(*state.types, promotedType).kind);
		immutable magnitude = isNeg ? (0UL - cast(ulong) arm.caseValue) : cast(ulong) arm.caseValue;
		immutable armConst = creek.emit_state.emitRuntimeInteger(state, promotedType, magnitude, isNeg ? creek.emit_state.SignKind.negative : creek.emit_state.SignKind.positive);
		immutable matched = creek.emit_state.emitBinaryCall(state, u1Doir, "std.integer.is_equal", switchVal, armConst);
		cast(void) creek.emit_state.emitBinaryCall(state, bpDoir, "std.jump_to_if", matched, arm.labelName);
	}
	emitJumpTo(state, defaultLabel != doir.core.strings.refused ? defaultLabel : endLabel);

	if (!fp.dynarray.pushBack(state.switchStack, frame)) {
		fp.dynarray.free(frame.bindings);
		return creek.emit_state.failEmit(state, "out of memory pushing switch frame");
	}
	scope(exit) {
		immutable lastIdx = fp.dynarray.size(state.switchStack) - 1;
		fp.dynarray.free(state.switchStack[lastIdx].bindings);
		fp.dynarray.removeAt(state.switchStack, lastIdx);
	}
	if (!fp.dynarray.pushBack(state.loopStack, creek.emit_state.LoopTargets(endLabel, doir.core.strings.refused, true)))
		return creek.emit_state.failEmit(state, "out of memory pushing switch break target");
	scope(exit) fp.dynarray.removeAt(state.loopStack, fp.dynarray.size(state.loopStack) - 1);

	if (!emitStatement(state, bodyNode, depth + 1)) return false;
	emitPlaceLabel(state, endLabel);
	state.blockTerminated = false;
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting direct `case`/`default` labels for one switch
private bool collectSwitchLabels(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref creek.emit_state.SwitchFrame frame, ref fp.dynarray.DynamicArray!SwitchDispatchArm arms, ref doir.core.strings.StringId defaultLabel, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth || node == ecrs.registry.invalidEntity) return true;
	const rules = &state.grammar.rules;
	immutable rule = parse.cst.syntaxNodeOf(*state.store, node).ruleId;
	if (rule == rules.selectionStatement && fp.string.startsWith(creek.emit_types.cstTrimmedText(state, node), "switch"))
		return true;
	if (rule == rules.label) {
		const raw = creek.emit_types.cstTrimmedText(state, node);
		if (fp.string.startsWith(raw, "case")) {
			immutable constExpr = creek.emit_types.findDirectChild(state, node, rules.constantExpression);
			auto folded = creek.emit_types.evaluateConstantExpr(state, constExpr, depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(folded);
			if (folded.kind != creek.emit_types.ConstantKind.integer)
				return creek.emit_state.failEmit(state, "`case` label requires an integer constant expression");
			immutable lbl = creek.emit_state.freshName(state, "_sw_case_");
			if (!fp.dynarray.pushBack(frame.bindings, creek.emit_state.SwitchCaseBinding(node, lbl))
				|| !fp.dynarray.pushBack(arms, SwitchDispatchArm(folded.signedValue, folded.isUnsigned, lbl)))
				return creek.emit_state.failEmit(state, "out of memory recording switch case");
		} else if (fp.string.startsWith(raw, "default")) {
			if (defaultLabel != doir.core.strings.refused)
				return creek.emit_state.failEmit(state, "duplicate `default:` label in switch statement");
			defaultLabel = creek.emit_state.freshName(state, "_sw_def_");
			if (!fp.dynarray.pushBack(frame.bindings, creek.emit_state.SwitchCaseBinding(node, defaultLabel)))
				return creek.emit_state.failEmit(state, "out of memory recording switch default");
		}
		return true;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		if (!collectSwitchLabels(state, child, frame, arms, defaultLabel, depth + 1)) return false;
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

// bounded: `creek.emit_state.maxEmitDepth`, `return`, `break`, `continue`, `goto`
private bool emitJumpStatement(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth) @trusted {
	const raw = creek.emit_types.cstTrimmedText(state, node);
	if (fp.string.startsWith(raw, "goto")) {
		immutable identNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.identifier);
		const targetName = creek.emit_types.extractIdentifierText(state, identNode);
		if (targetName.length == 0) return creek.emit_state.failEmit(state, "malformed `goto` target");
		immutable doirLabel = creek.emit_state.getOrCreateGotoLabel(state, targetName);
		if (doirLabel == doir.core.strings.refused) return creek.emit_state.failEmit(state, "out of memory registering goto target");
		emitJumpTo(state, doirLabel);
		return true;
	}
	if (fp.string.startsWith(raw, "break")) {
		immutable loopDepth = fp.dynarray.size(state.loopStack);
		if (loopDepth == 0) return creek.emit_state.failEmit(state, "`break` outside loop or switch");
		emitJumpTo(state, state.loopStack[loopDepth - 1].breakLabel);
		return true;
	}
	if (fp.string.startsWith(raw, "continue")) {
		for (size_t index = fp.dynarray.size(state.loopStack); index > 0; --index) {
			if (!state.loopStack[index - 1].isSwitch) {
				emitJumpTo(state, state.loopStack[index - 1].continueLabel);
				return true;
			}
		}
		return creek.emit_state.failEmit(state, "`continue` outside loop");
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
