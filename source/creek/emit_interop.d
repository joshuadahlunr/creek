/// Creek-to-DOIR interop: `doir::` meta/builder passthrough (`CK-DoirMeta`), `language "name" { ... }` (`CK-Language`), `import` (`CK-Import`), and `unittest` / `creek::expect` (`CK-Unittest`).
module creek.emit_interop;

static import creek.comptime_eval;
static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_expr;
static import creek.emit_ns;
static import creek.emit_slice;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.emit_types;
static import creek.headers;
static import creek.preprocess;
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.strings;
static import doir.printer;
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


// --- `language "name" { ... }` lowering (`CK-Language`) ----------------------

// bounded: `creek.emit_state.maxEmitDepth`, lowering embedded `language "doir" { ... }` / `language "doir" """..."""` or foreign `LanguageBlock`
/// Lowers a Creek `language "name" { ... }` or `language "name" """..."""` block into either spliced DOIR IR (`"doir"`) or a `LanguageBlock` ECRS entity (`I-Language`).
///
/// Params:
///   state = Emitter state.
///   node = `language_block` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on syntax or allocation error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitLanguageBlock(state, ecrs.registry.invalidEntity));
/// ---
bool emitLanguageBlock(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	if (state.inFunction) creek.emit_state.markAllTrackedParamsMutated(state);
	const rules = &state.grammar.rules;
	immutable nameNode = creek.emit_types.findDirectChild(state, node, rules.languageName);
	fp.string.String langName;
	scope(exit) fp.string.free(langName);
	if (nameNode == ecrs.registry.invalidEntity || !creek.emit_types.decodeAdjacentStrings(state, nameNode, langName) || fp.string.size(langName) == 0)
		return creek.emit_state.failEmit(state, "malformed `language` block: missing language name");

	immutable bracesNode = creek.emit_types.findDirectChild(state, node, rules.matchingBraces);
	immutable rawNode = creek.emit_types.findDirectChild(state, node, rules.rawStringBody);
	ecrs.registry.EntityId bodyNode = ecrs.registry.invalidEntity;
	const(char)[] bodyText;
	size_t delimWidth = 0;
	if (bracesNode != ecrs.registry.invalidEntity) {
		const rawBraces = parse.cst.textOf(*state.store, state.cstRoot, bracesNode);
		if (rawBraces.length < 2 || rawBraces[0] != '{' || rawBraces[$ - 1] != '}')
			return creek.emit_state.failEmit(state, "malformed `language` block braces");
		bodyNode = bracesNode;
		bodyText = rawBraces[1 .. $ - 1];
		delimWidth = 1;
	} else if (rawNode != ecrs.registry.invalidEntity) {
		const rawLit = creek.emit_types.cstTrimmedText(state, rawNode);
		size_t openQuotes = 0;
		while (openQuotes < rawLit.length && rawLit[openQuotes] == '"') ++openQuotes;
		if (openQuotes < 3 || rawLit.length < openQuotes * 2)
			return creek.emit_state.failEmit(state, "malformed raw-string `language` block body");
		bodyNode = rawNode;
		bodyText = rawLit[openQuotes .. $ - openQuotes];
		delimWidth = openQuotes;
	} else {
		return creek.emit_state.failEmit(state, "malformed `language` block: expected `{ ... }` or raw string `\"\"\"...\"\"\"` body");
	}

	auto targetBlock = state.inFunction ? state.activeBlock : creek.emit_state.targetDeclBlock(state);
	if (fp.string.slice(langName) == "doir")
		return spliceDoirLanguageBlock(state, targetBlock, bodyText);
	return attachForeignLanguageBlock(state, targetBlock, fp.string.slice(langName), bodyText, bodyNode, delimWidth);
}


// --- `import` lowering (`CK-Import`) -----------------------------------------

/// Lowers `import "mod.doir" [as ns];`, `import <hdr.h> [as ns];`, and `import "hdr.h" [as ns];` (`CK-Import`).
///
/// Params:
///   state = Emitter state.
///   node = `import_declaration` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitImportDeclaration(state, ecrs.registry.invalidEntity));
/// ---
bool emitImportDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity) return true;
	const rawImport = creek.emit_types.cstTrimmedText(state, node);
	immutable hasExportKw = fp.string.startsWith(rawImport, "export") || fp.string.startsWith(rawImport, "_Export");
	if (hasExportKw && state.inFunction)
		return creek.emit_state.failEmit(state, "`export import` is only permitted at file or namespace scope");
	immutable reexport = hasExportKw || state.inExportedScope;

	const rules = &state.grammar.rules;
	immutable angleNode = creek.emit_types.findDirectChild(state, node, rules.headerAngleLiteral);
	immutable aliasIdent = creek.emit_types.findDirectChild(state, node, rules.identifier);

	fp.string.String targetPath;
	scope(exit) fp.string.free(targetPath);
	bool isAngle = false;
	if (angleNode != ecrs.registry.invalidEntity) {
		isAngle = true;
		const angleRaw = creek.emit_types.cstTrimmedText(state, angleNode);
		if (angleRaw.length < 3 || angleRaw[0] != '<' || angleRaw[$ - 1] != '>')
			return creek.emit_state.failEmit(state, "malformed angle-bracket header in `import`");
		if (!fp.string.concatenate(targetPath, angleRaw[1 .. $ - 1]))
			return creek.emit_state.failEmit(state, "out of memory copying import header path");
	} else {
		if (!creek.emit_types.decodeAdjacentStrings(state, node, targetPath) || fp.string.size(targetPath) == 0)
			return creek.emit_state.failEmit(state, "malformed string path in `import`");
	}

	fp.string.String derivedStem;
	scope(exit) fp.string.free(derivedStem);
	const(char)[] aliasName = aliasIdent != ecrs.registry.invalidEntity
		? creek.emit_types.extractIdentifierText(state, aliasIdent)
		: deriveImportStem(fp.string.slice(targetPath), derivedStem);
	if (aliasName.length == 0)
		return creek.emit_state.failEmit(state, "cannot derive namespace identifier for `import`");

	const pathSlice = fp.string.slice(targetPath);
	if (!isAngle && fp.string.endsWith(pathSlice, ".doir"))
		return emitDoirModuleImport(state, pathSlice, aliasName, reexport);
	if (!isAngle) {
		fp.string.String resolvedCkPath;
		scope(exit) fp.string.free(resolvedCkPath);
		fp.string.String ckText;
		scope(exit) fp.string.free(ckText);
		if (tryResolveCreekModuleFile(state, pathSlice, resolvedCkPath, ckText))
			return emitCreekModuleImport(state, fp.string.slice(resolvedCkPath), fp.string.slice(ckText), aliasName, reexport);
		if (fp.string.endsWith(pathSlice, ".ck"))
			return creek.emit_state.failEmit(state, "cannot locate imported `.ck` module file");
	}
	return emitHeaderModuleImport(state, pathSlice, isAngle, aliasName, reexport);
}


// --- `unittest` / `comptime unittest` & `creek::expect*` (`CK-Unittest`) -----

/// Lowers a `unittest [name] { ... }` or `comptime unittest [name] { ... }` declaration (`CK-Unittest`).
/// Emits nothing when `state.includeUnittests` is false (zero overhead in production builds).
///
/// Params:
///   state = Emitter state.
///   node = `unittest_declaration` CST entity.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitUnittestDeclaration(state, ecrs.registry.invalidEntity));
/// ---
bool emitUnittestDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity || !state.includeUnittests) return true;
	const raw = creek.emit_types.cstTrimmedText(state, node);
	immutable isComptime = fp.string.startsWith(raw, "constexpr");
	immutable bodyNode = creek.emit_types.findDirectChild(state, node, state.grammar.rules.blockExpression);
	if (bodyNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed `unittest` declaration");

	fp.string.String displayName;
	scope(exit) fp.string.free(displayName);
	cast(void) creek.emit_types.decodeAdjacentStrings(state, node, displayName);
	if (fp.string.size(displayName) == 0) {
		cast(void) fp.string.concatenate(displayName, "unittest#");
		cast(void) fp.string.numbers.appendUnsigned(displayName, fp.dynarray.size(state.unittests) + 1);
	}

	immutable voidId = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable creek.types.TypeId[0] noParams;
	immutable baseFnType = creek.types.makeFunction(*state.types, voidId, noParams[], creek.types.VariadicKind.fixed);
	immutable fnType = isComptime
		? creek.types.withFunctionStage(*state.types, baseFnType, creek.types.FunctionStage.alwaysComptime)
		: baseFnType;
	immutable fnDoirType = creek.types.ensureDoirType(*state.types, fnType, state.typesBlock, *state.strings);
	if (fnDoirType == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory emitting unittest function type");

	immutable testFnId = creek.emit_state.freshName(state, "_c_ut_");
	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, testFnId, fnDoirType);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unittest body block");

	if (!emitUnittestBody(state, fnBlock, fnType, bodyNode)) return false;
	if (!attachUnitTestAttribute(state, testFnId, fp.string.slice(displayName), isComptime)) return false;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) utAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(utAttrs);
	creek.emit_attr.collectAttributes(state, node, utAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	if (fp.dynarray.size(utAttrs) > 0 && !creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(utAttrs), creek.types.AttrTarget.test, testFnId))
		return false;

	if (isComptime) {
		immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, voidDoir, testFnId, emptyArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory invoking `constexpr unittest`");
		return recordUnittestEntry(state, fp.string.slice(displayName), "", true);
	}
	return emitRuntimeUnittestRunner(state, testFnId, fp.string.slice(displayName));
}

// bounded: `creek.emit_state.maxEmitDepth`, dual-stage `creek::expect` lowering
/// Lowers built-in `creek::expect(cond)` in either runtime or comptime contexts (`CK-Unittest`).
///
/// Params:
///   state = Emitter state.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Void `EmittedValue` on success, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitCreekExpectCall(state, ecrs.registry.invalidEntity).valid);
/// ---
creek.emit_state.EmittedValue emitCreekExpectCall(ref creek.emit_state.EmitState state, ecrs.registry.EntityId suffixNode, size_t depth = 0) @trusted {
	if (suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, suffixNode, argNodes, 0);

	if (fp.dynarray.size(argNodes) != 1) {
		cast(void) creek.emit_state.failEmit(state, "`creek::expect` requires one argument");
		return creek.emit_state.EmittedValue.init;
	}

	immutable savedPure = state.emitPureComptime;
	if (state.inComptimeExpr) state.emitPureComptime = true;
	scope(exit) state.emitPureComptime = savedPure;

	immutable condValue = creek.emit_expr.emitRvalue(state, argNodes[0], depth + 1);
	if (!condValue.valid) return creek.emit_state.EmittedValue.init;
	immutable condFlag = creek.emit_state.emitToU1(state, condValue.doirName, condValue.typeId);
	if (condFlag == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;

	const helperName = state.inComptimeExpr ? "creek.testing.expect_comptime" : "creek.testing.expect_runtime";
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[1] callArgs = [condFlag];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, helperName), callArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
}

/// Lowers `creek::has_attribute(Target, Attr)` into a compile-time `std.meta.attributes.has` check returning `bool`.
package creek.emit_state.EmittedValue emitCreekHasAttributeCall(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (argNodes.length != 2) {
		cast(void) creek.emit_state.failEmit(state, "`creek::has_attribute` requires two arguments `(target, Attribute)`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable savedPure = state.emitPureComptime;
	state.emitPureComptime = true;
	scope(exit) state.emitPureComptime = savedPure;
	immutable tgtEnt = emitAttributeTargetEntity(state, argNodes[0], depth + 1);
	immutable attrKey = emitAttributeKeyEntity(state, argNodes[1], depth + 1);
	if (tgtEnt == doir.core.strings.refused || attrKey.entity == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	immutable resName = creek.emit_state.freshName(state, "_hattr_");
	immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
	immutable doir.core.strings.StringId[2] callArgs = [tgtEnt, attrKey.entity];
	if (doir.core.builders.pushCall(state.activeBlock, resName, u1Doir, doir.core.strings.intern(*state.strings, "std.meta.attributes.has"), callArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	immutable boolType = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	return finalizeDoirCallResult(state, resName, boolType, true, savedPure);
}

/// Lowers `creek::get_attribute(Target, Attr)` into a compile-time `std.meta.attributes.get` query returning `Attr`.
package creek.emit_state.EmittedValue emitCreekGetAttributeCall(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (argNodes.length != 2) {
		cast(void) creek.emit_state.failEmit(state, "`creek::get_attribute` requires two arguments `(target, Attribute)`");
		return creek.emit_state.EmittedValue.init;
	}
	immutable savedPure = state.emitPureComptime;
	state.emitPureComptime = true;
	scope(exit) state.emitPureComptime = savedPure;
	immutable tgtEnt = emitAttributeTargetEntity(state, argNodes[0], depth + 1);
	immutable attrKey = emitAttributeKeyEntity(state, argNodes[1], depth + 1);
	if (tgtEnt == doir.core.strings.refused || attrKey.entity == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	if (attrKey.attrType == creek.types.invalidType) {
		cast(void) creek.emit_state.failEmit(state, "`creek::get_attribute` second argument must name a Creek attribute type");
		return creek.emit_state.EmittedValue.init;
	}
	immutable resName = creek.emit_state.freshName(state, "_gattr_");
	immutable retDoir = creek.emit_state.emitTypeName(state, attrKey.attrType);
	immutable doir.core.strings.StringId[2] callArgs = [tgtEnt, attrKey.entity];
	if (retDoir == doir.core.strings.refused
		|| doir.core.builders.pushCall(state.activeBlock, resName, retDoir, doir.core.strings.intern(*state.strings, "std.meta.attributes.get"), callArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return finalizeDoirCallResult(state, resName, attrKey.attrType, true, savedPure);
}

/// Infers the concrete return `TypeId` (`Attr`) of `creek::get_attribute(Target, Attr)`.
package creek.types.TypeId inferCreekGetAttributeType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId attrNode, size_t depth = 0) @trusted {
	if (attrNode == ecrs.registry.invalidEntity) return creek.types.invalidType;
	return tryResolveTypeArg(state, creek.emit_types.cstTrimmedText(state, attrNode), attrNode, depth);
}

/// Lowers `creek::panic([message])` into compile-time `std.diagnostics.assert` or runtime stderr write + `std.halt`.
package creek.emit_state.EmittedValue emitCreekPanicCall(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth = 0) @trusted {
	if (argNodes.length > 1) {
		cast(void) creek.emit_state.failEmit(state, "`creek::panic` accepts at most one message argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable msgNode = argNodes.length == 1 ? argNodes[0] : ecrs.registry.invalidEntity;
	if (state.inComptimeExpr) {
		if (!emitComptimeDiagAssert(state, false, doir.core.strings.unnamed, msgNode, "panic", depth))
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	}
	if (!emitRuntimePanicDispatch(state, msgNode, "panic", depth))
		return creek.emit_state.EmittedValue.init;
	if (!creek.emit_state.emitHaltTerminator(state))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
}

/// Assertion compilation policy for `emitCreekAssertCall`.
package enum AssertMode : ubyte {
	always_, /// Always-active `creek::assert`.
	debugOnly, /// Stripped at runtime under `NDEBUG` (`creek::debug_assert`).
}

/// Lowers `creek::assert(cond[, message])` and `creek::debug_assert(cond[, message])`.
package creek.emit_state.EmittedValue emitCreekAssertCall(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, AssertMode mode, size_t depth = 0) @trusted {
	immutable isDebug = mode == AssertMode.debugOnly;
	const fnName = isDebug ? "`creek::debug_assert`" : "`creek::assert`";
	if (argNodes.length < 1 || argNodes.length > 2) {
		fp.string.String errorMsg;
		scope(exit) fp.string.free(errorMsg);
		cast(void) fp.string.append(errorMsg, fnName, " requires one or two arguments `(condition[, message])`");
		cast(void) creek.emit_state.failEmit(state, fp.string.slice(errorMsg));
		return creek.emit_state.EmittedValue.init;
	}
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	if (isDebug && state.ndebugDefined && !state.inComptimeExpr)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);

	immutable msgNode = argNodes.length == 2 ? argNodes[1] : ecrs.registry.invalidEntity;
	if (state.inComptimeExpr) {
		if (state.emitPureComptime) {
			immutable savedFailed = state.failed;
			auto foldedCond = creek.emit_types.evaluateConstantExpr(state, argNodes[0], depth + 1);
			scope(exit) creek.emit_types.freeConstantValue(foldedCond);
			if (!savedFailed && state.failed) {
				fp.string.free(state.errorMessage);
				state.failed = false;
			}
			if (foldedCond.kind == creek.emit_types.ConstantKind.integer) {
				if (foldedCond.signedValue != 0)
					return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
				if (!failComptimeAssertMessage(state, msgNode, "assertion failed", depth))
					return creek.emit_state.EmittedValue.init;
			}
		}
		immutable savedPure = state.emitPureComptime;
		state.emitPureComptime = true;
		scope(exit) state.emitPureComptime = savedPure;
		immutable condVal = creek.emit_expr.emitRvalue(state, argNodes[0], depth + 1);
		if (!condVal.valid) return creek.emit_state.EmittedValue.init;
		immutable condFlag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
		if (condFlag == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
		if (!emitComptimeDiagAssert(state, true, condFlag, msgNode, "assertion failed", depth))
			return creek.emit_state.EmittedValue.init;
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
	}

	immutable condVal = creek.emit_expr.emitRvalue(state, argNodes[0], depth + 1);
	if (!condVal.valid) return creek.emit_state.EmittedValue.init;
	immutable condFlag = creek.emit_state.emitToU1(state, condVal.doirName, condVal.typeId);
	if (condFlag == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable okLabel = creek.emit_state.freshName(state, "_assert_ok_");
	if (creek.emit_state.emitBinaryCall(state, doir.core.strings.intern(*state.strings, "void"), "std.jump_to_if", condFlag, okLabel) == doir.core.strings.refused)
		return creek.emit_state.EmittedValue.init;
	if (!emitRuntimePanicDispatch(state, msgNode, "assertion failed", depth))
		return creek.emit_state.EmittedValue.init;
	if (!creek.emit_state.emitHaltTerminator(state))
		return creek.emit_state.EmittedValue.init;
	creek.emit_slice.emitPlaceLabelLocal(state, okLabel);
	state.blockTerminated = false;
	return creek.emit_state.EmittedValue(doir.core.strings.unnamed, voidType, false, true, true);
}

private bool failComptimeAssertMessage(ref creek.emit_state.EmitState state, ecrs.registry.EntityId msgNode, const(char)[] defaultMsg, size_t depth) @trusted {
	const(char)[] msgSlice = defaultMsg;
	creek.emit_types.ConstantValue foldedMsg;
	scope(exit) creek.emit_types.freeConstantValue(foldedMsg);
	if (msgNode != ecrs.registry.invalidEntity) {
		immutable savedFailed = state.failed;
		foldedMsg = creek.emit_types.evaluateConstantExpr(state, msgNode, depth + 1);
		if (!savedFailed && state.failed) {
			fp.string.free(state.errorMessage);
			state.failed = false;
		}
		if (foldedMsg.kind == creek.emit_types.ConstantKind.stringBytes && fp.string.size(foldedMsg.textValue) > 0)
			msgSlice = fp.string.slice(foldedMsg.textValue);
	}
	return creek.emit_state.failEmit(state, msgSlice);
}

private bool emitComptimeDiagAssert(ref creek.emit_state.EmitState state, bool hasCondFlag, doir.core.strings.StringId condFlag, ecrs.registry.EntityId msgNode, const(char)[] defaultMsg, size_t depth) @trusted {
	doir.core.strings.StringId flagId = condFlag;
	if (!hasCondFlag) {
		flagId = creek.emit_state.freshName(state, "_panic_f_");
		immutable u1Doir = doir.core.strings.intern(*state.strings, "std.u1");
		if (doir.core.builders.pushConstant(state.activeBlock, flagId, u1Doir, doir.core.components.ast.integerConstant(0UL)) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting comptime panic flag");
	}
	const(char)[] msgSlice = defaultMsg;
	creek.emit_types.ConstantValue foldedMsg;
	scope(exit) creek.emit_types.freeConstantValue(foldedMsg);
	if (msgNode != ecrs.registry.invalidEntity) {
		immutable savedFailed = state.failed;
		foldedMsg = creek.emit_types.evaluateConstantExpr(state, msgNode, depth + 1);
		if (!savedFailed && state.failed) {
			fp.string.free(state.errorMessage);
			state.failed = false;
		}
		if (foldedMsg.kind == creek.emit_types.ConstantKind.stringBytes && fp.string.size(foldedMsg.textValue) > 0)
			msgSlice = fp.string.slice(foldedMsg.textValue);
	}
	immutable msgLit = creek.emit_state.freshName(state, "_diag_msg_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable textId = doir.core.strings.intern(*state.strings, msgSlice);
	if (doir.core.builders.pushConstant(state.activeBlock, msgLit, cstrType, doir.core.components.ast.bytesConstant(textId)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting diagnostic message constant");
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[2] assertArgs = [flagId, msgLit];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "std.diagnostics.assert"), assertArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `std.diagnostics.assert`");
	return true;
}

private bool emitRuntimePanicDispatch(ref creek.emit_state.EmitState state, ecrs.registry.EntityId msgNode, const(char)[] defaultMsg, size_t depth) @trusted {
	immutable charType = creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
	immutable sliceType = creek.types.makeSlice(*state.types, charType, creek.types.ArrayElementMutability.constant_);
	immutable sliceDoir = creek.types.ensureDoirType(*state.types, sliceType, state.typesBlock, *state.strings);
	immutable constCharPtr = creek.types.makePointer(*state.types, charType, creek.types.PointerQualifiers.const_);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, constCharPtr, state.typesBlock, *state.strings);
	immutable ulongType = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	immutable sizeDoir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	doir.core.strings.StringId msgSliceVal = doir.core.strings.refused;

	if (msgNode == ecrs.registry.invalidEntity) {
		immutable strName = creek.emit_state.emitRuntimeString(state, defaultMsg);
		immutable lenRt = creek.emit_state.emitRuntimeInteger(state, ulongType, cast(ulong) defaultMsg.length, creek.emit_state.SignKind.positive);
		msgSliceVal = buildPanicMsgSlice(state, sliceType, sliceDoir, ptrDoir, strName, lenRt);
	} else {
		immutable rawMsg = creek.emit_expr.emitExpression(state, msgNode, depth + 1);
		if (!rawMsg.valid) return false;
		const rawInfo = &creek.types.typeOf(*state.types, rawMsg.typeId);
		if (rawInfo.kind == creek.types.TypeKind.slice) {
			if (creek.types.typeOf(*state.types, rawInfo.inner).kind != creek.types.TypeKind.char_)
				return creek.emit_state.failEmit(state, "diagnostic message slice must be `const char[]`");
			immutable rval = creek.emit_expr.toRvalue(state, rawMsg);
			msgSliceVal = rval.valid ? creek.emit_state.emitConvertValue(state, rval, sliceType) : doir.core.strings.refused;
		} else if (rawInfo.kind == creek.types.TypeKind.comptimeString || rawMsg.isStringLiteral) {
			immutable lenRt = creek.emit_state.emitRuntimeInteger(state, ulongType, cast(ulong) rawMsg.comptimeStringLen, creek.emit_state.SignKind.positive);
			msgSliceVal = buildPanicMsgSlice(state, sliceType, sliceDoir, ptrDoir, rawMsg.doirName, lenRt);
		} else {
			immutable rval = creek.emit_expr.toRvalue(state, rawMsg);
			if (!rval.valid) return false;
			const rvInfo = &creek.types.typeOf(*state.types, rval.typeId);
			if (rvInfo.kind != creek.types.TypeKind.pointer || creek.types.typeOf(*state.types, rvInfo.inner).kind != creek.types.TypeKind.char_)
				return creek.emit_state.failEmit(state, "diagnostic message must be `const char *` or `const char[]`");
			immutable bp = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.reinterpret_bits", rval.doirName);
			immutable lenPs = creek.emit_state.emitUnaryCall(state, sizeDoir, "creek.diagnostics.cstr_len", bp);
			msgSliceVal = buildPanicMsgSlice(state, sliceType, sliceDoir, ptrDoir, rval.doirName, lenPs);
		}
	}
	if (msgSliceVal == doir.core.strings.refused) return false;
	state.usedRuntimePanic = true;
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[1] callArgs = [msgSliceVal];
	return doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "_creek_panic_dispatch"), callArgs[]) != ecrs.registry.invalidEntity;
}

private doir.core.strings.StringId buildPanicMsgSlice(ref creek.emit_state.EmitState state, creek.types.TypeId sliceType, doir.core.strings.StringId sliceDoir, doir.core.strings.StringId ptrDoir, doir.core.strings.StringId rawPtr, doir.core.strings.StringId lenVal) {
	if (rawPtr == doir.core.strings.refused || lenVal == doir.core.strings.refused) return doir.core.strings.refused;
	immutable typedPtr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.reinterpret_bits", rawPtr);
	immutable slicePtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, sliceType), state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, slicePtrDoir, "std.stack.allocate", sliceDoir);
	immutable ptrPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, creek.types.typeOf(*state.types, sliceType).fields[0].fieldType), state.typesBlock, *state.strings);
	immutable lenPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, creek.types.typeOf(*state.types, sliceType).fields[1].fieldType), state.typesBlock, *state.strings);
	immutable f0 = creek.emit_state.emitBinaryCall(state, ptrPtrDoir, "std.types.field_pointer", slot, creek.emit_state.ensureFieldEntity(state, sliceType, 0));
	immutable f1 = creek.emit_state.emitBinaryCall(state, lenPtrDoir, "std.types.field_pointer", slot, creek.emit_state.ensureFieldEntity(state, sliceType, 1));
	immutable sizeDoir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	if (creek.emit_state.emitBinaryCall(state, ptrDoir, "std.pointers.store", f0, typedPtr) == doir.core.strings.refused
		|| creek.emit_state.emitBinaryCall(state, sizeDoir, "std.pointers.store", f1, lenVal) == doir.core.strings.refused)
		return doir.core.strings.refused;
	return creek.emit_state.emitUnaryCall(state, sliceDoir, "std.pointers.load", slot);
}

/// Emits either an internal dispatch trampoline to the TU's `[[creek::panic_handler]]` or the default weak `_creek_panic_handler` when runtime panic/assert was used (`CK-Law7`).
package bool materializeDefaultPanicHandlerIfNeeded(ref creek.emit_state.EmitState state) @trusted {
	if (!state.usedRuntimePanic) return true;
	immutable dispatchSym = doir.core.strings.intern(*state.strings, "_creek_panic_dispatch");
	immutable handlerSym = doir.core.strings.intern(*state.strings, "_creek_panic_handler");
	immutable charType = creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
	immutable sliceType = creek.types.makeSlice(*state.types, charType, creek.types.ArrayElementMutability.constant_);
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable creek.types.TypeId[1] paramTypes = [sliceType];
	immutable fnType = creek.types.makeFunction(*state.types, voidType, paramTypes[], creek.types.VariadicKind.fixed, creek.types.FunctionStage.neverComptime);
	immutable fnDoir = creek.types.ensureDoirType(*state.types, fnType, state.typesBlock, *state.strings);
	immutable sliceDoir = creek.types.ensureDoirType(*state.types, sliceType, state.typesBlock, *state.strings);
	if (fnDoir == doir.core.strings.refused || sliceDoir == doir.core.strings.refused)
		return creek.emit_state.failEmit(state, "out of memory building panic handler type");
	if (state.hasCustomPanicHandler)
		return emitCustomPanicTrampoline(state, dispatchSym, fnDoir);

	auto fnBlock = doir.core.builders.pushBlock(state.rootBlock, handlerSym, fnDoir);
	if (fnBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting default `_creek_panic_handler`");
	if (!doir.core.builders.addFlags(*state.store, fnBlock.block, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory exporting default `_creek_panic_handler`");
	if (doir.core.builders.pushAlias(state.rootBlock, dispatchSym, handlerSym) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory aliasing `_creek_panic_dispatch`");

	immutable savedBlock = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock = fnBlock;
	state.inFunction = true;
	state.blockTerminated = false;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.inFunction = savedInFn;
		state.blockTerminated = savedTerm;
	}
	immutable msgParam = doir.core.strings.intern(*state.strings, "_p0");
	immutable slicePtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, sliceType), state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, slicePtrDoir, "std.stack.allocate", sliceDoir);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, creek.types.typeOf(*state.types, sliceType).fields[0].fieldType, state.typesBlock, *state.strings);
	immutable ptrPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, creek.types.typeOf(*state.types, sliceType).fields[0].fieldType), state.typesBlock, *state.strings);
	immutable lenPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, creek.types.typeOf(*state.types, sliceType).fields[1].fieldType), state.typesBlock, *state.strings);
	immutable sizeDoir = doir.core.strings.intern(*state.strings, "creek.types.c_size");
	if (creek.emit_state.emitBinaryCall(state, sliceDoir, "std.pointers.store", slot, msgParam) == doir.core.strings.refused)
		return false;
	immutable f0 = creek.emit_state.emitBinaryCall(state, ptrPtrDoir, "std.types.field_pointer", slot, creek.emit_state.ensureFieldEntity(state, sliceType, 0));
	immutable f1 = creek.emit_state.emitBinaryCall(state, lenPtrDoir, "std.types.field_pointer", slot, creek.emit_state.ensureFieldEntity(state, sliceType, 1));
	immutable loadedPtr = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.pointers.load", f0);
	immutable loadedLen = creek.emit_state.emitUnaryCall(state, sizeDoir, "std.pointers.load", f1);
	immutable bp = creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.byte_pointer"), "std.reinterpret_bits", loadedPtr);
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[2] wArgs = [bp, loadedLen];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "creek.diagnostics.write_stderr_bytes"), wArgs[]) == ecrs.registry.invalidEntity
		|| !creek.emit_state.emitHaltTerminator(state))
		return false;

	immutable infer = doir.core.strings.intern(*state.strings, "_");
	immutable litName = creek.emit_state.freshName(state, "_c_psym_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable doir.core.strings.StringId[1] weakArgs = [handlerSym];
	immutable doir.core.strings.StringId[2] symArgs = [handlerSym, litName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_weak"), weakArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(handlerSym)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name"), symArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory marking default `_creek_panic_handler` weak");
	return true;
}

private bool emitCustomPanicTrampoline(ref creek.emit_state.EmitState state, doir.core.strings.StringId dispatchSym, doir.core.strings.StringId fnDoir) @trusted {
	const trampBlock = doir.core.builders.pushBlock(state.rootBlock, dispatchSym, fnDoir);
	if (trampBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `_creek_panic_dispatch`");
	immutable savedBlock = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedTerm = state.blockTerminated;
	state.activeBlock.block = trampBlock.block;
	state.inFunction = true;
	state.blockTerminated = false;
	scope(exit) {
		state.activeBlock.block = savedBlock;
		state.inFunction = savedInFn;
		state.blockTerminated = savedTerm;
	}
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable doir.core.strings.StringId[1] callArgs = [doir.core.strings.intern(*state.strings, "_p0")];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, state.customPanicHandlerDoirName, callArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory forwarding to `[[creek::panic_handler]]`");
	if (!state.customPanicHandlerIsNoreturn && !creek.emit_state.emitHaltTerminator(state))
		return false;
	return true;
}


// --- `doir::` passthrough & raw DOIR symbol calls (`CK-DoirMeta`, `CK-Import`)

/// Outcome status of `tryEmitDoirPassthroughCall` / `tryEmitDoirPassthroughValue`.
enum DoirInteropOutcome : ubyte {
	notApplicable, /// Target is not a `doir::` or imported `.doir` passthrough reference.
	matched, /// Reference or call was lowered into `resultOut`.
	failed, /// Target matched a DOIR passthrough path but lowering failed.
}

// bounded: `creek.emit_state.maxEmitDepth`, lowering a call into `doir::*` or an imported `.doir` module
/// Lowers a call whose callee resolves through `doir::` or `import "mod.doir"` directly into a DOIR call expression (`CK-DoirMeta`, `CK-Import`).
///
/// Params:
///   state = Emitter state.
///   calleeNode = Callee expression CST entity.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///   resultOut = Receives the lowered `EmittedValue` when matched.
///
/// Returns: `DoirInteropOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitDoirPassthroughCall(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, 0, result) == DoirInteropOutcome.notApplicable);
/// ---
DoirInteropOutcome tryEmitDoirPassthroughCall(ref creek.emit_state.EmitState state, ecrs.registry.EntityId calleeNode, ecrs.registry.EntityId suffixNode, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	resultOut = creek.emit_state.EmittedValue.init;
	if (calleeNode == ecrs.registry.invalidEntity || suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return DoirInteropOutcome.notApplicable;
	const identText = creek.emit_types.extractIdentifierText(state, calleeNode);
	if (identText.length == 0) return DoirInteropOutcome.notApplicable;
	const directSym = creek.emit_state.lookupSymbol(state, identText);
	if (state.failed) return DoirInteropOutcome.failed;
	if (directSym !is null) {
		if (directSym.kind == creek.emit_state.SymbolKind.doirSymbol) {
			resultOut = emitDirectDoirCall(state, fp.string.slice(directSym.doirName), suffixNode, depth + 1);
			return resultOut.valid ? DoirInteropOutcome.matched : DoirInteropOutcome.failed;
		}
		// Let normal Creek symbols take precedence over `using namespace doir::...`.
		if (!fp.string.contains(identText, "::"))
			return DoirInteropOutcome.notApplicable;
	}

	fp.string.String doirDotPath;
	scope(exit) fp.string.free(doirDotPath);
	if (!creek.emit_ns.resolveDoirPassthroughPath(state, identText, doirDotPath))
		return DoirInteropOutcome.notApplicable;
	resultOut = emitDirectDoirCall(state, fp.string.slice(doirDotPath), suffixNode, depth + 1);
	return resultOut.valid ? DoirInteropOutcome.matched : DoirInteropOutcome.failed;
}

/// Lowers a bare value reference resolved through `doir::` or `import "mod.doir"` (e.g. `mod::factor` or `doir::std::functions::visibility_hidden`).
///
/// Params:
///   state = Emitter state.
///   identText = Identifier text from CST.
///   resultOut = Receives the lowered `EmittedValue` when matched.
///
/// Returns: `DoirInteropOutcome.matched`, `notApplicable`, or `failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitDoirPassthroughValue(state, "", result) == DoirInteropOutcome.notApplicable);
/// ---
DoirInteropOutcome tryEmitDoirPassthroughValue(ref creek.emit_state.EmitState state, const(char)[] identText, ref creek.emit_state.EmittedValue resultOut) @trusted {
	resultOut = creek.emit_state.EmittedValue.init;
	if (identText.length == 0) return DoirInteropOutcome.notApplicable;
	fp.string.String doirDotPath;
	scope(exit) fp.string.free(doirDotPath);
	if (!creek.emit_ns.resolveDoirPassthroughPath(state, identText, doirDotPath))
		return DoirInteropOutcome.notApplicable;

	immutable refId = doir.core.strings.intern(*state.strings, fp.string.slice(doirDotPath));
	immutable inferType = inferDoirValueType(state, fp.string.slice(doirDotPath));
	if (state.emitPureComptime || state.inComptimeExpr || !state.inFunction) {
		resultOut = creek.emit_state.EmittedValue(refId, inferType, false, false, true);
		return DoirInteropOutcome.matched;
	}
	immutable crossedName = creek.emit_state.freshName(state, "_dv_");
	immutable inferDoir = doir.core.strings.intern(*state.strings, "_");
	immutable doir.core.strings.StringId[1] crossArgs = [refId];
	if (doir.core.builders.pushCall(state.activeBlock, crossedName, inferDoir, doir.core.strings.intern(*state.strings, "std.comptime_to_runtime"), crossArgs[]) == ecrs.registry.invalidEntity)
		return DoirInteropOutcome.failed;
	resultOut = creek.emit_state.EmittedValue(crossedName, inferType, false, false, true);
	return DoirInteropOutcome.matched;
}

/// Lowers a call to a `SymbolKind.doirSymbol` declared inside `language "doir" { ... }`.
///
/// Params:
///   state = Emitter state.
///   calleeId = Interned DOIR function identifier.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Lowered `EmittedValue`, or invalid on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import doir.core.strings;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!emitDoirSymbolCall(state, doir.core.strings.unnamed, ecrs.registry.invalidEntity, 0).valid);
/// ---
creek.emit_state.EmittedValue emitDoirSymbolCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeId, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	if (calleeId == doir.core.strings.unnamed || suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.emit_state.EmittedValue.init;
	return emitDirectDoirCall(state, doir.core.strings.text(*state.strings, calleeId), suffixNode, depth + 1);
}

/// Infers the Creek `TypeId` of a `doir::` or imported `.doir` call expression for `auto` and `typeof` inference.
///
/// Params:
///   state = Emitter state.
///   calleeNode = Callee expression CST entity.
///   suffixNode = `(...)` `postfix_suffix` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: Inferred `TypeId`, or `creek.types.invalidType` when not a DOIR passthrough call.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(tryInferDoirPassthroughCallType(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity) == creek.types.invalidType);
/// ---
creek.types.TypeId tryInferDoirPassthroughCallType(ref creek.emit_state.EmitState state, ecrs.registry.EntityId calleeNode, ecrs.registry.EntityId suffixNode, size_t depth = 0) @trusted {
	if (calleeNode == ecrs.registry.invalidEntity || suffixNode == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth)
		return creek.types.invalidType;
	const identText = creek.emit_types.extractIdentifierText(state, calleeNode);
	if (identText.length == 0) return creek.types.invalidType;
	const directSym = creek.emit_state.lookupSymbol(state, identText);
	if (directSym !is null) {
		if (directSym.kind == creek.emit_state.SymbolKind.doirSymbol)
			return directSym.typeId;
		if (!fp.string.contains(identText, "::"))
			return creek.types.invalidType;
	}
	fp.string.String doirDotPath;
	scope(exit) fp.string.free(doirDotPath);
	if (!creek.emit_ns.resolveDoirPassthroughPath(state, identText, doirDotPath))
		return creek.types.invalidType;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, suffixNode, argNodes, 0);
	return inferDoirCallReturnType(state, fp.string.slice(doirDotPath), fp.dynarray.slice(argNodes), depth + 1);
}

/// Infers the Creek `TypeId` of a bare `doir::` or imported `.doir` value reference.
///
/// Params:
///   state = Emitter state.
///   identText = Qualified or unqualified identifier text.
///
/// Returns: Inferred `TypeId`, or `creek.types.invalidType` when not a DOIR passthrough reference.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(tryInferDoirPassthroughValueType(state, "") == creek.types.invalidType);
/// ---
creek.types.TypeId tryInferDoirPassthroughValueType(ref creek.emit_state.EmitState state, const(char)[] identText) {
	if (identText.length == 0) return creek.types.invalidType;
	fp.string.String doirDotPath;
	scope(exit) fp.string.free(doirDotPath);
	if (!creek.emit_ns.resolveDoirPassthroughPath(state, identText, doirDotPath))
		return creek.types.invalidType;
	return inferDoirValueType(state, fp.string.slice(doirDotPath));
}

/// Materializes and exports top-level typedefs, enum constants, and external prototypes for `--emit-doir-module` (`CK-Import`).
///
/// Params:
///   state = Emitter state initialized in `EmitMode.headerModule` with empty `modulePrefix`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(exportStandaloneModuleDecls(state));
/// ---
bool exportStandaloneModuleDecls(ref creek.emit_state.EmitState state) @trusted {
	if (state.store is null || fp.dynarray.size(state.scopes) == 0) return true;
	auto fileScope = &state.scopes[0];
	foreach (ref item; fp.dynarray.slice(fileScope.typedefs)) {
		const name = fp.string.slice(item.name);
		if (name.length == 0 || name[0] == '_') continue;
		immutable id = doir.core.strings.intern(*state.strings, name);
		if (blockAlreadyDeclaresName(*state.store, state.rootBlock.block, id)) continue;
		immutable targetDoir = creek.types.ensureDoirType(*state.types, item.typeId, state.typesBlock, *state.strings);
		if (targetDoir == doir.core.strings.refused) continue;
		immutable entity = doir.core.builders.pushAlias(state.rootBlock, id, targetDoir);
		if (entity == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, entity, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory exporting standalone module typedef");
	}
	foreach (ref sym; fp.dynarray.slice(fileScope.symbols)) {
		if (sym.isStatic) continue;
		const name = fp.string.slice(sym.name);
		if (name.length == 0) continue;
		if (sym.kind == creek.emit_state.SymbolKind.enumConstant) {
			immutable id = doir.core.strings.intern(*state.strings, name);
			if (blockAlreadyDeclaresName(*state.store, state.rootBlock.block, id)) continue;
			if (!exportEnumConstant(state, id, sym.constantValue, sym.isUnsignedConstant)) return false;
		} else if ((sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.externGlobal) && !sym.doirMaterialized) {
			if (!creek.emit_state.materializeExternSymbol(state, sym)) return false;
		}
	}
	return true;
}

/// Prints a DOIR ECRS `rootBlock` into `output`, formatting any embedded foreign `LanguageBlock` entities as `language "name" { ... }` (`CK-Language`).
///
/// Params:
///   store = Shared ECRS context.
///   strings = Shared DOIR string table.
///   rootBlock = Root DOIR block entity to print.
///   output = Receives the owned formatted DOIR string on success.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// fp.string.String printed;
/// scope(exit) fp.string.free(printed);
/// assert(printDoirTree(store, strings, root.block, printed));
/// ---
bool printDoirTree(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId rootBlock, ref fp.string.String output) @trusted {
	fp.dynarray.DynamicArray!LangBlockPatch patches;
	scope(exit) fp.dynarray.free(patches);
	if (!collectAndSwapLanguageBlocks(store, strings, rootBlock, patches, 0)) {
		restoreLanguageBlocks(store, patches);
		return false;
	}
	const printed = doir.printer.print(store, strings, rootBlock);
	restoreLanguageBlocks(store, patches);
	if (printed.isNull) return false;
	auto rawText = cast(fp.string.String) printed.get;
	if (fp.dynarray.size(patches) == 0) {
		output = rawText;
		return true;
	}
	scope(exit) fp.string.free(rawText);
	return expandLanguageBlockMarkers(strings, fp.string.slice(rawText), fp.dynarray.slice(patches), output);
}

private struct LangBlockPatch {
	ecrs.registry.EntityId parentBlock = ecrs.registry.invalidEntity;
	size_t childIndex = 0;
	ecrs.registry.EntityId originalEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId markerEntity = ecrs.registry.invalidEntity;
	doir.core.strings.StringId markerName = doir.core.strings.unnamed;
	doir.core.strings.StringId langName = doir.core.strings.unnamed;
	doir.core.strings.StringId bodyText = doir.core.strings.unnamed;
}

// bounded: `creek.emit_state.maxEmitDepth`, temporarily swapping `LanguageBlock` entities for marker declarations during `doir.printer.print`
private bool collectAndSwapLanguageBlocks(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId blockEntity, ref fp.dynarray.DynamicArray!LangBlockPatch patches, size_t depth) @trusted {
	if (depth >= creek.emit_state.maxEmitDepth) return true;
	auto block = ecrs.context.findForWriting!(doir.core.components.ast.Block)(store, blockEntity);
	if (block is null) return true;
	immutable count = fp.dynarray.size(block.related);
	for (size_t index = 0; index < count; ++index) {
		immutable child = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, blockEntity).related[index];
		const lang = ecrs.context.findComponent!(doir.core.components.ast.LanguageBlock)(store, child);
		if (lang !is null) {
			fp.string.String markerBuf;
			scope(exit) fp.string.free(markerBuf);
			if (!fp.string.concatenate(markerBuf, "_creek_lang_block_")
				|| !fp.string.numbers.appendUnsigned(markerBuf, fp.dynarray.size(patches)))
				return false;
			immutable markerName = doir.core.strings.intern(strings, fp.string.slice(markerBuf));
			immutable markerEntity = ecrs.context.addEntity(store);
			immutable u8Type = doir.core.strings.intern(strings, "std.u8");
			if (markerEntity == ecrs.registry.invalidEntity || markerName == doir.core.strings.refused || u8Type == doir.core.strings.refused
				|| !ecrs.context.setComponent!(doir.core.components.ast.Name)(store, markerEntity, doir.core.components.ast.Name(markerName))
				|| !ecrs.context.setComponent!(doir.core.components.ast.LookupTypeOf)(store, markerEntity, doir.core.components.ast.LookupTypeOf(u8Type))
				|| !ecrs.context.setComponent!(doir.core.components.ast.ConstantVal)(store, markerEntity, doir.core.components.ast.integerConstant(0))
				|| !ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, markerEntity, doir.core.components.ast.Parent([blockEntity])))
				return false;
			ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, blockEntity).related[index] = markerEntity;
			if (!fp.dynarray.pushBack(patches, LangBlockPatch(blockEntity, index, child, markerEntity, markerName, lang.languageName, lang.bodyText)))
				return false;
		} else if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, child)) {
			if (!collectAndSwapLanguageBlocks(store, strings, child, patches, depth + 1)) return false;
		}
	}
	return true;
}

private void restoreLanguageBlocks(ref ecrs.context.Context store, ref fp.dynarray.DynamicArray!LangBlockPatch patches) @trusted {
	foreach (ref patch; fp.dynarray.slice(patches)) {
		if (auto blk = ecrs.context.findForWriting!(doir.core.components.ast.Block)(store, patch.parentBlock)) {
			if (patch.childIndex < fp.dynarray.size(blk.related))
				blk.related[patch.childIndex] = patch.originalEntity;
		}
		cast(void) ecrs.context.removeEntity(store, patch.markerEntity);
	}
}

private bool hasBalancedBraces(const(char)[] bodyText) @safe {
	long depth = 0;
	foreach (byteChar; bodyText) {
		if (byteChar == '{') ++depth;
		else if (byteChar == '}') {
			if (depth == 0) return false;
			--depth;
		}
	}
	return depth == 0;
}

private bool appendLanguageBlockBody(ref fp.string.String output, const(char)[] bodyText) {
	if (hasBalancedBraces(bodyText))
		return fp.string.append(output, "{", bodyText, "}");
	size_t maxRun = 0;
	size_t run = 0;
	foreach (byteChar; bodyText) {
		if (byteChar == '"') {
			++run;
			if (run > maxRun) maxRun = run;
		} else {
			run = 0;
		}
	}
	immutable quoteCount = maxRun + 1 < 3 ? 3 : maxRun + 1;
	foreach (_; 0 .. quoteCount)
		if (!fp.string.concatenate(output, "\"")) return false;
	if (!fp.string.concatenate(output, bodyText)) return false;
	foreach (_; 0 .. quoteCount)
		if (!fp.string.concatenate(output, "\"")) return false;
	return true;
}

private bool expandLanguageBlockMarkers(ref const doir.core.strings.Strings strings, const(char)[] text, const(LangBlockPatch)[] patches, ref fp.string.String output) {
	size_t cursor = 0;
	while (cursor < text.length) {
		size_t lineEnd = cursor;
		while (lineEnd < text.length && text[lineEnd] != '\n') ++lineEnd;
		immutable hasNewline = lineEnd < text.length && text[lineEnd] == '\n';
		const line = text[cursor .. lineEnd];
		bool replaced = false;
		foreach (ref patch; patches) {
			const markerText = doir.core.strings.text(strings, patch.markerName);
			if (!fp.string.contains(line, markerText)) continue;
			size_t indent = 0;
			while (indent < line.length && (line[indent] == '\t' || line[indent] == ' ')) ++indent;
			if (!fp.string.append(output, line[0 .. indent], "language \"", doir.core.strings.text(strings, patch.langName), "\" ")
				|| !appendLanguageBlockBody(output, doir.core.strings.text(strings, patch.bodyText)))
				return false;
			if (hasNewline && !fp.string.concatenate(output, "\n")) return false;
			replaced = true;
			break;
		}
		if (!replaced) {
			if (!fp.string.concatenate(output, line)) return false;
			if (hasNewline && !fp.string.concatenate(output, "\n")) return false;
		}
		cursor = hasNewline ? lineEnd + 1 : text.length;
	}
	return true;
}

private bool exportEnumConstant(ref creek.emit_state.EmitState state, doir.core.strings.StringId nameId, long constantValue, bool isUnsigned) {
	immutable intDoir = doir.core.strings.intern(*state.strings, isUnsigned ? "creek.types.c_uint" : "creek.types.c_int");
	ecrs.registry.EntityId declEnt = ecrs.registry.invalidEntity;
	if (!isUnsigned && constantValue < 0) {
		immutable magName = creek.emit_state.freshName(state, "_c_eneg_");
		immutable ulong mag = 0UL - cast(ulong) constantValue;
		if (doir.core.builders.pushConstant(state.rootBlock, magName, intDoir, doir.core.components.ast.integerConstant(mag)) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting negative enum magnitude");
		immutable doir.core.strings.StringId[1] negArgs = [magName];
		declEnt = doir.core.builders.pushCall(state.rootBlock, nameId, intDoir, doir.core.strings.intern(*state.strings, "std.integer.negate"), negArgs[]);
	} else {
		declEnt = doir.core.builders.pushConstant(state.rootBlock, nameId, intDoir, doir.core.components.ast.integerConstant(cast(ulong) constantValue));
	}
	if (declEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, declEnt, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory exporting enum constant");
	return true;
}


// --- internal helpers: `language` blocks -------------------------------------

private bool spliceDoirLanguageBlock(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, const(char)[] bodyText) @trusted {
	doir.core.positions.Positions localPositions;
	scope(exit) doir.core.positions.free(localPositions);
	auto posPtr = state.positions !is null ? state.positions : &localPositions;

	if (state.inFunction && !bridgeFunctionLocalsIntoDoir(state, targetBlock, bodyText))
		return false;

	const parsed = doir.core.parse.parse(*state.store, *state.strings, *posPtr, bodyText);
	if (parsed.isNull || parsed.get.errors != 0)
		return creek.emit_state.failEmit(state, "syntax error inside `language \"doir\"` block");

	immutable parsedRoot = parsed.get.root;
	auto parsedBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, parsedRoot);
	if (parsedBlock is null) {
		cast(void) ecrs.context.removeEntity(*state.store, parsedRoot);
		return true;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) children;
	scope(exit) fp.dynarray.free(children);
	foreach (child; fp.dynarray.slice(parsedBlock.related))
		if (!fp.dynarray.pushBack(children, child)) return creek.emit_state.failEmit(state, "out of memory splicing `language \"doir\"`");

	foreach (child; fp.dynarray.slice(children)) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*state.store, child, doir.core.components.ast.Parent([targetBlock.block])))
			return creek.emit_state.failEmit(state, "out of memory reparenting `language \"doir\"` declaration");
		if (!fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, targetBlock.block).related, child))
			return creek.emit_state.failEmit(state, "out of memory appending `language \"doir\"` declaration");
		if (!state.inFunction)
			registerSplicedDoirDeclaration(state, child);
	}
	cast(void) ecrs.context.removeEntity(*state.store, parsedRoot);
	return true;
}

private bool bridgeFunctionLocalsIntoDoir(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, const(char)[] bodyText) @trusted {
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t frameIdx = 1; frameIdx < depth; ++frameIdx) {
		const frame = &fp.dynarray.slice(state.scopes)[frameIdx];
		foreach (ref sym; fp.dynarray.slice(frame.symbols)) {
			if (sym.kind != creek.emit_state.SymbolKind.localSlot) continue;
			const cName = fp.string.slice(sym.name);
			const slotName = fp.string.slice(sym.doirName);
			if (cName.length == 0 || cName == slotName) continue;
			if (!containsWholeWord(bodyText, cName) || declaresIdentifierInDoir(bodyText, cName)) continue;
			immutable aliasId = doir.core.strings.intern(*state.strings, cName);
			if (blockAlreadyDeclaresName(*state.store, targetBlock.block, aliasId)) continue;
			immutable slotId = doir.core.strings.intern(*state.strings, slotName);
			if (doir.core.builders.pushAlias(targetBlock, aliasId, slotId) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory bridging local variable into `language \"doir\"`");
		}
	}
	return true;
}

private bool blockAlreadyDeclaresName(ref const ecrs.context.Context store, ecrs.registry.EntityId blockEntity, doir.core.strings.StringId targetName) @trusted {
	const blk = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	if (blk is null) return false;
	foreach (child; fp.dynarray.slice(blk.related)) {
		const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, child);
		if (nameComp !is null && nameComp.value == targetName) return true;
	}
	return false;
}

private void registerSplicedDoirDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId declEntity) @trusted {
	const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(*state.store, declEntity);
	if (nameComp is null || nameComp.value == doir.core.strings.unnamed) return;
	const declName = doir.core.strings.text(*state.strings, nameComp.value);
	if (declName.length == 0 || declName == "_") return;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Flags)(*state.store, declEntity)) {
		immutable flags = ecrs.context.getComponent!(doir.core.components.ast.Flags)(*state.store, declEntity).flags;
		if ((flags & doir.core.components.ast.Flags.Namespace) != 0) {
			auto qualPath = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, declName);
			scope(exit) fp.string.free(qualPath);
			cast(void) creek.emit_ns.registerDoirPassthroughNamespace(state, declName, fp.string.slice(qualPath));
			return;
		}
	}
	creek.emit_state.SymbolEntry entry;
	const nameCopy = fp.string.clone(declName);
	auto qualName = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, declName);
	if (nameCopy.isNull || fp.string.size(qualName) == 0) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		fp.string.free(qualName);
		return;
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.doirName = qualName;
	entry.typeId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	entry.kind = creek.emit_state.SymbolKind.doirSymbol;
	entry.ownerNamespace = state.currentNamespace;
	entry.isDefined = true;
	entry.doirMaterialized = true;
	cast(void) creek.emit_state.registerSymbol(state, entry);
}

private bool attachForeignLanguageBlock(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder targetBlock, const(char)[] langName, const(char)[] bodyText, ecrs.registry.EntityId bodyNode, size_t delimWidth) @trusted {
	immutable entity = ecrs.context.addEntity(*state.store);
	if (entity == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory allocating `LanguageBlock` entity");
	immutable span = parse.cst.syntaxNodeOf(*state.store, bodyNode);
	const fullText = parse.cst.textOf(*state.store, state.cstRoot, bodyNode);
	size_t trimEnd = fullText.length;
	while (trimEnd > 0 && (fullText[trimEnd - 1] == ' ' || fullText[trimEnd - 1] == '\t' || fullText[trimEnd - 1] == '\n' || fullText[trimEnd - 1] == '\r'))
		--trimEnd;
	immutable startByte = cast(uint) (span.startByte + delimWidth);
	immutable endByte = cast(uint) (trimEnd >= delimWidth ? span.startByte + trimEnd - delimWidth : span.startByte);
	immutable langId = doir.core.strings.intern(*state.strings, langName);
	immutable bodyId = doir.core.strings.intern(*state.strings, bodyText);
	if (langId == doir.core.strings.refused || bodyId == doir.core.strings.refused
		|| !ecrs.context.setComponent!(doir.core.components.ast.LanguageBlock)(*state.store, entity, doir.core.components.ast.LanguageBlock(langId, bodyId, startByte, endByte))
		|| !ecrs.context.setComponent!(doir.core.components.ast.Parent)(*state.store, entity, doir.core.components.ast.Parent([targetBlock.block]))
		|| !fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, targetBlock.block).related, entity))
		return creek.emit_state.failEmit(state, "out of memory attaching `LanguageBlock` component");
	return true;
}

private bool containsWholeWord(const(char)[] text, const(char)[] word) @safe {
	if (word.length == 0 || word.length > text.length) return false;
	for (size_t pos = 0; pos + word.length <= text.length; ++pos) {
		if (text[pos .. pos + word.length] != word) continue;
		immutable leftOk = pos == 0 || !isIdentChar(text[pos - 1]);
		immutable rightOk = pos + word.length == text.length || !isIdentChar(text[pos + word.length]);
		if (leftOk && rightOk) return true;
	}
	return false;
}

private bool declaresIdentifierInDoir(const(char)[] text, const(char)[] word) @safe {
	if (word.length == 0 || word.length > text.length) return false;
	for (size_t pos = 0; pos + word.length <= text.length; ++pos) {
		if (text[pos .. pos + word.length] != word) continue;
		immutable leftOk = pos == 0 || !isIdentChar(text[pos - 1]);
		immutable rightOk = pos + word.length == text.length || !isIdentChar(text[pos + word.length]);
		if (!leftOk || !rightOk) continue;
		size_t after = pos + word.length;
		while (after < text.length && (text[after] == ' ' || text[after] == '\t')) ++after;
		if (after < text.length && text[after] == ':') return true;
	}
	return false;
}

private bool isIdentChar(char byteChar) @safe {
	return (byteChar >= 'a' && byteChar <= 'z') || (byteChar >= 'A' && byteChar <= 'Z')
		|| (byteChar >= '0' && byteChar <= '9') || byteChar == '_';
}


// --- internal helpers: `import` lowering -------------------------------------

private const(char)[] deriveImportStem(const(char)[] path, ref fp.string.String storage) {
	size_t slash = path.length;
	while (slash > 0 && path[slash - 1] != '/' && path[slash - 1] != '\\') --slash;
	const leaf = path[slash .. $];
	size_t dot = leaf.length;
	foreach (index, byteChar; leaf) {
		if (byteChar == '.') { dot = index; break; }
	}
	const stem = leaf[0 .. dot];
	foreach (byteChar; stem) {
		immutable char normalized = isIdentChar(byteChar) ? byteChar : '_';
		immutable char[1] one = [normalized];
		cast(void) fp.string.concatenate(storage, one[]);
	}
	return fp.string.slice(storage);
}

private bool emitDoirModuleImport(ref creek.emit_state.EmitState state, const(char)[] modPath, const(char)[] aliasName, bool reexport) @trusted {
	auto targetBlock = creek.emit_state.targetDeclBlock(state);
	immutable nsDoirId = creek.emit_state.freshName(state, "_c_imp_");
	auto nsBlock = doir.core.builders.pushNamespace(targetBlock, nsDoirId);
	if (nsBlock.block == ecrs.registry.invalidEntity
		|| !doir.core.builders.addFlags(*state.store, nsBlock.block, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory emitting `import` namespace block");

	fp.string.String resolvedPath;
	scope(exit) fp.string.free(resolvedPath);
	const effectivePath = resolveRelativeDoirPath(state, modPath, resolvedPath);

	immutable pathConst = creek.emit_state.freshName(state, "_c_impp_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable pathLit = doir.core.strings.intern(*state.strings, effectivePath);
	if (doir.core.builders.pushConstant(nsBlock, pathConst, cstrType, doir.core.components.ast.bytesConstant(pathLit)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `std.import` path constant");
	immutable inferType = doir.core.strings.intern(*state.strings, "_");
	immutable impCallee = doir.core.strings.intern(*state.strings, "std.import");
	immutable doir.core.strings.StringId[1] impArgs = [pathConst];
	if (doir.core.builders.pushCall(nsBlock, doir.core.strings.unnamed, inferType, impCallee, impArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting `std.import` call");

	auto fullDoirPath = creek.emit_ns.buildQualifiedDoirName(state, state.currentNamespace, doir.core.strings.text(*state.strings, nsDoirId));
	scope(exit) fp.string.free(fullDoirPath);
	immutable nsIdx = creek.emit_ns.registerDoirPassthroughNamespace(state, aliasName, fp.string.slice(fullDoirPath));
	if (nsIdx == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "out of memory registering imported DOIR module namespace");
	if (reexport) state.namespaces[nsIdx].isExported = true;
	return true;
}

private const(char)[] resolveRelativeDoirPath(ref const creek.emit_state.EmitState state, const(char)[] modPath, ref fp.string.String storage) {
	if (modPath.length == 0 || modPath[0] == '/') return modPath;
	if (state.currentSourcePath.length > 0) {
		const dir = fp.io.directoryOf(state.currentSourcePath);
		if (dir.length > 0) {
			auto candidate = fp.io.joinPath(dir, modPath);
			if (!candidate.isNull) {
				auto probe = fp.io.readFile(fp.string.slice(candidate.get));
				if (!probe.isNull) {
					fp.string.free(probe.get);
					storage = cast(fp.string.String) candidate.get;
					return fp.string.slice(storage);
				}
				fp.string.free(candidate.get);
			}
		}
	}
	foreach (incDir; state.includeDirs) {
		auto candidate = fp.io.joinPath(incDir, modPath);
		if (candidate.isNull) continue;
		auto probe = fp.io.readFile(fp.string.slice(candidate.get));
		if (!probe.isNull) {
			fp.string.free(probe.get);
			storage = cast(fp.string.String) candidate.get;
			return fp.string.slice(storage);
		}
		fp.string.free(candidate.get);
	}
	return modPath;
}

private bool emitHeaderModuleImport(ref creek.emit_state.EmitState state, const(char)[] headerPath, bool isAngle, const(char)[] aliasName, bool reexport) @trusted {
	auto cache = cast(creek.headers.HeaderModuleCache*) state.headerCachePtr;
	if (cache is null)
		return creek.emit_state.failEmit(state, "header `import` requires header module promotion to be enabled");

	fp.string.String spec;
	scope(exit) fp.string.free(spec);
	if (!fp.string.append(spec, isAngle ? "<" : "\"", headerPath, isAngle ? ">" : "\""))
		return creek.emit_state.failEmit(state, "out of memory building header import specifier");

	immutable headerDialect = fp.string.endsWith(headerPath, ".hk")
		? creek.driver.Dialect.creek
		: creek.driver.Dialect.strictC23;
	immutable headerEntity = creek.headers.promoteHeaderForImport(*cache, fp.string.slice(spec), state.currentSourcePath, state.includeDirs, headerDialect);
	if (headerEntity == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "failed promoting imported header into DOIR module");

	const exports = ecrs.context.findComponent!(creek.emit_state.HeaderExports)(*state.store, headerEntity);
	if (exports is null)
		return creek.emit_state.failEmit(state, "imported header module produced no exports");

	immutable targetNs = creek.emit_ns.openCreekNamespaceAtCurrent(state, aliasName);
	if (targetNs == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "out of memory creating namespace for imported header");
	immutable exportMode = reexport ? creek.emit_state.ImportExportMode.reexport : creek.emit_state.ImportExportMode.localOnly;
	if (!creek.emit_state.importHeaderExportsIntoNamespace(state, *exports, targetNs, exportMode))
		return false;
	return creek.headers.attachHiddenReferencedTypeNamespaces(*cache, state, *exports);
}

private bool tryResolveCreekModuleFile(ref const creek.emit_state.EmitState state, const(char)[] modPath, ref fp.string.String pathOut, ref fp.string.String textOut) {
	if (tryReadCreekModuleCandidate(state, modPath, pathOut, textOut)) {
		if (fp.string.endsWith(fp.string.slice(pathOut), ".ck")) return true;
		fp.string.free(pathOut);
		fp.string.free(textOut);
	}
	if (!fp.string.endsWith(modPath, ".ck") && !fp.string.endsWith(modPath, ".h") && !fp.string.endsWith(modPath, ".hk")) {
		const withExt = fp.string.joined(modPath, ".ck");
		if (!withExt.isNull) {
			auto owned = cast(fp.string.String) withExt.get;
			scope(exit) fp.string.free(owned);
			if (tryReadCreekModuleCandidate(state, fp.string.slice(owned), pathOut, textOut))
				return true;
		}
	}
	return false;
}

private bool tryReadCreekModuleCandidate(ref const creek.emit_state.EmitState state, const(char)[] candidateRel, ref fp.string.String pathOut, ref fp.string.String textOut) {
	if (candidateRel.length == 0) return false;
	if (candidateRel[0] == '/') {
		auto contents = fp.io.readFile(candidateRel);
		if (contents.isNull) return false;
		auto norm = creek.preprocess.normalizeFilePath(candidateRel);
		if (fp.string.size(norm) == 0) { fp.string.free(contents.get); return false; }
		pathOut = norm;
		textOut = cast(fp.string.String) contents.get;
		return true;
	}
	if (state.currentSourcePath.length > 0) {
		const dir = fp.io.directoryOf(state.currentSourcePath);
		if (dir.length > 0) {
			auto full = fp.io.joinPath(dir, candidateRel);
			if (!full.isNull) {
				const contents = fp.io.readFile(fp.string.slice(full.get));
				if (!contents.isNull) {
					auto norm = creek.preprocess.normalizeFilePath(fp.string.slice(full.get));
					fp.string.free(full.get);
					if (fp.string.size(norm) == 0) { auto ownedText = cast(fp.string.String) contents.get; fp.string.free(ownedText); return false; }
					pathOut = norm;
					textOut = cast(fp.string.String) contents.get;
					return true;
				}
				fp.string.free(full.get);
			}
		}
	}
	foreach (incDir; state.includeDirs) {
		auto full = fp.io.joinPath(incDir, candidateRel);
		if (full.isNull) continue;
		const contents = fp.io.readFile(fp.string.slice(full.get));
		if (!contents.isNull) {
			auto norm = creek.preprocess.normalizeFilePath(fp.string.slice(full.get));
			fp.string.free(full.get);
			if (fp.string.size(norm) == 0) { auto ownedText = cast(fp.string.String) contents.get; fp.string.free(ownedText); return false; }
			pathOut = norm;
			textOut = cast(fp.string.String) contents.get;
			return true;
		}
		fp.string.free(full.get);
	}
	return false;
}

private bool emitCreekModuleImport(ref creek.emit_state.EmitState state, const(char)[] canonicalPath, const(char)[] rawText, const(char)[] aliasName, bool reexport) @trusted {
	auto cache = cast(creek.headers.HeaderModuleCache*) state.headerCachePtr;
	if (cache is null)
		return creek.emit_state.failEmit(state, "`.ck` module `import` requires module cache to be enabled");

	fp.string.String modErr;
	scope(exit) fp.string.free(modErr);
	immutable modEntity = creek.headers.promoteCreekModuleForImport(*cache, canonicalPath, rawText, state.includeDirs, modErr);
	if (modEntity == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, fp.string.size(modErr) > 0 ? fp.string.slice(modErr) : "failed compiling imported `.ck` module");

	if (!state.hasLibcHandle && blockHasLibcHandle(*state.store, *state.strings, state.rootBlock.block))
		state.hasLibcHandle = true;

	const exports = ecrs.context.findComponent!(creek.emit_state.HeaderExports)(*state.store, modEntity);
	if (exports is null)
		return creek.emit_state.failEmit(state, "imported `.ck` module produced no export summary");

	immutable targetNs = creek.emit_ns.openCreekNamespaceAtCurrent(state, aliasName);
	if (targetNs == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "out of memory creating namespace for imported `.ck` module");
	immutable exportMode = reexport ? creek.emit_state.ImportExportMode.reexport : creek.emit_state.ImportExportMode.localOnly;
	if (!creek.emit_state.importHeaderExportsIntoNamespace(state, *exports, targetNs, exportMode))
		return false;
	return creek.headers.attachHiddenReferencedTypeNamespaces(*cache, state, *exports);
}

private bool blockHasLibcHandle(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId rootEnt) @trusted {
	const blk = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, rootEnt);
	if (blk is null) return false;
	foreach (child; fp.dynarray.slice(blk.related)) {
		const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, child);
		if (nameComp !is null && doir.core.strings.text(strings, nameComp.value) == "_creek_libc")
			return true;
	}
	return false;
}


// --- internal helpers: `unittest` & `creek::expect*` -------------------------

private bool emitUnittestBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder fnBlock, creek.types.TypeId fnType, ecrs.registry.EntityId bodyNode) @trusted {
	immutable savedBlock = state.activeBlock.block;
	immutable savedInFn = state.inFunction;
	immutable savedInCt = state.inComptimeExpr;
	immutable savedCtFloor = state.comptimeScopeFloor;
	immutable savedRet = state.currentReturnType;
	immutable savedTerm = state.blockTerminated;
	immutable savedFnEnt = state.activeFunctionEntity;
	scope(exit) {
		creek.emit_state.clearGotoLabels(state);
		state.activeBlock.block = savedBlock;
		state.inFunction = savedInFn;
		state.inComptimeExpr = savedInCt;
		state.comptimeScopeFloor = savedCtFloor;
		state.currentReturnType = savedRet;
		state.blockTerminated = savedTerm;
		state.activeFunctionEntity = savedFnEnt;
	}

	creek.emit_state.clearGotoLabels(state);
	state.activeBlock = fnBlock;
	state.activeFunctionEntity = fnBlock.block;
	state.inFunction = true;
	if (creek.types.typeOf(*state.types, fnType).fnStage == creek.types.FunctionStage.alwaysComptime) {
		state.inComptimeExpr = true;
		state.comptimeScopeFloor = fp.dynarray.size(state.scopes);
	}
	state.currentReturnType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	state.blockTerminated = false;

	if (!creek.emit_stmt.emitStatementNode(state, bodyNode, 0)) return false;
	if (!creek.emit_state.validateFunctionGotos(state)) return false;
	if (!state.blockTerminated) {
		immutable inferType = doir.core.strings.intern(*state.strings, "_");
		immutable retCallee = doir.core.strings.intern(*state.strings, "std.return");
		immutable nothingId = doir.core.strings.intern(*state.strings, "std.nothing");
		immutable doir.core.strings.StringId[1] retArgs = [nothingId];
		if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, inferType, retCallee, retArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory terminating unittest body");
	}
	return true;
}

private bool attachUnitTestAttribute(ref creek.emit_state.EmitState state, doir.core.strings.StringId testFnId, const(char)[] displayName, bool isComptime) @trusted {
	immutable nameConst = creek.emit_state.freshName(state, "_c_utn_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable nameLit = doir.core.strings.intern(*state.strings, displayName);
	if (doir.core.builders.pushConstant(state.rootBlock, nameConst, cstrType, doir.core.components.ast.bytesConstant(nameLit)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unit_test name");

	immutable flagConst = creek.emit_state.freshName(state, "_c_utc_");
	immutable u8Type = doir.core.strings.intern(*state.strings, "std.u8");
	if (doir.core.builders.pushConstant(state.rootBlock, flagConst, u8Type, doir.core.components.ast.integerConstant(isComptime ? 1UL : 0UL)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unit_test flag");

	immutable attrType = doir.core.strings.intern(*state.strings, "creek.testing.unit_test");
	immutable valName = creek.emit_state.freshName(state, "_c_utv_");
	immutable doir.core.strings.StringId[2] ctorArgs = [nameConst, flagConst];
	if (doir.core.builders.pushCall(state.rootBlock, valName, attrType, attrType, ctorArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory constructing unit_test attribute");

	immutable setCallee = doir.core.strings.intern(*state.strings, "std.attributes.set");
	immutable doir.core.strings.StringId[3] setArgs = [testFnId, attrType, valName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, attrType, setCallee, setArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory attaching unit_test attribute");
	return true;
}

private bool emitRuntimeUnittestRunner(ref creek.emit_state.EmitState state, doir.core.strings.StringId testFnId, const(char)[] displayName) @trusted {
	immutable intId = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable creek.types.TypeId[0] noParams;
	immutable runnerFnType = creek.types.makeFunction(*state.types, intId, noParams[], creek.types.VariadicKind.fixed);
	immutable runnerDoirType = creek.types.ensureDoirType(*state.types, runnerFnType, state.typesBlock, *state.strings);
	immutable runnerId = creek.emit_state.freshName(state, "_c_ut_run_");
	auto runnerBlock = doir.core.builders.pushBlock(state.rootBlock, runnerId, runnerDoirType);
	if (runnerBlock.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting unittest runner");

	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable intDoir = doir.core.strings.intern(*state.strings, "creek.types.c_int");
	immutable inferDoir = doir.core.strings.intern(*state.strings, "_");
	immutable doir.core.strings.StringId[0] emptyArgs;
	immutable failVar = creek.emit_state.freshName(state, "_ut_fails_");
	immutable doir.core.strings.StringId[1] retArgs = [failVar];
	if (doir.core.builders.pushCall(runnerBlock, doir.core.strings.unnamed, voidDoir, doir.core.strings.intern(*state.strings, "creek.testing.reset_failures"), emptyArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(runnerBlock, doir.core.strings.unnamed, voidDoir, testFnId, emptyArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(runnerBlock, failVar, intDoir, doir.core.strings.intern(*state.strings, "creek.testing.get_failures"), emptyArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(runnerBlock, doir.core.strings.unnamed, inferDoir, doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory populating unittest runner");

	return recordUnittestEntry(state, displayName, doir.core.strings.text(*state.strings, runnerId), false);
}

private bool recordUnittestEntry(ref creek.emit_state.EmitState state, const(char)[] displayName, const(char)[] runnerName, bool isComptime) {
	const nameCopy = fp.string.clone(displayName);
	const runnerCopy = fp.string.clone(runnerName);
	if (nameCopy.isNull || (runnerName.length > 0 && runnerCopy.isNull)) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!runnerCopy.isNull) { auto owned = cast(fp.string.String) runnerCopy.get; fp.string.free(owned); }
		return creek.emit_state.failEmit(state, "out of memory recording unittest entry");
	}
	auto record = creek.emit_state.UnittestRecord(
		cast(fp.string.String) nameCopy.get,
		runnerCopy.isNull ? fp.string.String.init : cast(fp.string.String) runnerCopy.get,
		isComptime,
	);
	if (!fp.dynarray.pushBack(state.unittests, record)) {
		fp.string.free(record.displayName);
		fp.string.free(record.runnerDoirName);
		return creek.emit_state.failEmit(state, "out of memory storing unittest record");
	}
	return true;
}


// --- internal helpers: `doir::` passthrough calls & inference ----------------

private creek.emit_state.EmittedValue emitDirectDoirCall(ref creek.emit_state.EmitState state, const(char)[] doirCallee, ecrs.registry.EntityId suffixNode, size_t depth) @trusted {
	immutable isDiscarded = state.discardingExprValue;
	state.discardingExprValue = false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argNodes;
	scope(exit) fp.dynarray.free(argNodes);
	collectArgNodes(state, suffixNode, argNodes, 0);

	immutable symInfo = creek.comptime_eval.inspectDoirSymbol(state, doirCallee);
	immutable isComptimeApi = isDoirComptimeApiPath(doirCallee, symInfo);
	immutable savedPure = state.emitPureComptime;
	if (isComptimeApi) state.emitPureComptime = true;
	scope(exit) state.emitPureComptime = savedPure;

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) argIds;
	scope(exit) fp.dynarray.free(argIds);
	foreach (argIndex, argNode; fp.dynarray.slice(argNodes)) {
		immutable lowered = emitDoirCallArg(state, doirCallee, symInfo, argIndex, argNode, depth + 1);
		if (lowered == doir.core.strings.refused || !fp.dynarray.pushBack(argIds, lowered))
			return creek.emit_state.EmittedValue.init;
	}

	const(char)[] effectiveCallee = doirCallee;
	if (doirCallee == "std.attributes.mark" || doirCallee == "std.attributes.has"
		|| doirCallee == "std.attributes.get" || doirCallee == "std.attributes.set") {
		if (fp.dynarray.size(argIds) < 2) return creek.emit_state.EmittedValue.init;
		immutable entType = doir.core.strings.intern(*state.strings, "std.meta.entity");
		immutable tgtEnt = creek.emit_state.emitUnaryCall(state, entType, "std.meta.entity_of", argIds[0]);
		immutable attrEnt = creek.emit_state.emitUnaryCall(state, entType, "std.meta.entity_of", argIds[1]);
		if (tgtEnt == doir.core.strings.refused || attrEnt == doir.core.strings.refused)
			return creek.emit_state.EmittedValue.init;
		argIds[0] = tgtEnt;
		argIds[1] = attrEnt;
		if (doirCallee == "std.attributes.mark") {
			immutable doir.core.strings.StringId[2] markArgs = [tgtEnt, attrEnt];
			if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, entType, doir.core.strings.intern(*state.strings, "std.meta.attributes.mark"), markArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.EmittedValue.init;
			return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
		}
		if (doirCallee == "std.attributes.has") effectiveCallee = "std.meta.attributes.has";
		else if (doirCallee == "std.attributes.get") effectiveCallee = "std.meta.attributes.get";
		else effectiveCallee = "std.meta.attributes.set";
	}

	immutable effectiveInfo = effectiveCallee == doirCallee ? symInfo : creek.comptime_eval.inspectDoirSymbol(state, effectiveCallee);
	bool isFallbackReturn = false;
	immutable retType = inferDoirCallReturnType(state, doirCallee, fp.dynarray.slice(argNodes), depth + 1, &isFallbackReturn);
	immutable retKind = creek.types.typeOf(*state.types, retType).kind;
	immutable isVoid = isDiscarded || retKind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_doir_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "_") : inferDoirResultBindingType(state, effectiveCallee, effectiveInfo, retType);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, doir.core.strings.intern(*state.strings, effectiveCallee), fp.dynarray.slice(argIds)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (isVoid)
		return creek.emit_state.EmittedValue(doir.core.strings.unnamed, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), false, true, true);
	auto finalized = finalizeDoirCallResult(state, resName, retType, isComptimeApi, savedPure);
	if (isFallbackReturn) finalized.isRawDoirReturn = true;
	return finalized;
}

private creek.emit_state.EmittedValue finalizeDoirCallResult(ref creek.emit_state.EmitState state, doir.core.strings.StringId resName, creek.types.TypeId retType, bool isComptimeApi, bool callerPure) {
	immutable retKind = creek.types.typeOf(*state.types, retType).kind;
	if (retKind == creek.types.TypeKind.bool_) {
		immutable u8Type = doir.core.strings.intern(*state.strings, "creek.types.c_bool");
		immutable widened = creek.emit_state.emitUnaryCall(state, u8Type, "std.numbers.widen", resName);
		if (!isComptimeApi || callerPure || state.inComptimeExpr || !state.inFunction)
			return creek.emit_state.EmittedValue(widened, retType, false, false, widened != doir.core.strings.refused);
		immutable runtimeBool = creek.emit_state.emitUnaryCall(state, u8Type, "std.comptime_to_runtime", widened);
		return creek.emit_state.EmittedValue(runtimeBool, retType, false, false, runtimeBool != doir.core.strings.refused);
	}
	if (retKind == creek.types.TypeKind.record && isComptimeApi) {
		auto recordValue = creek.emit_state.EmittedValue(resName, retType, false, false, true);
		recordValue.isComptimeValue = true;
		return recordValue;
	}
	if (!isComptimeApi || callerPure || state.inComptimeExpr || !state.inFunction || retKind == creek.types.TypeKind.doirType)
		return creek.emit_state.EmittedValue(resName, retType, false, false, true);
	if (creek.types.isIntegerKind(retKind) || creek.types.isFloatKind(retKind)) {
		immutable destDoir = creek.emit_state.emitTypeName(state, retType);
		immutable crossed = creek.emit_state.emitUnaryCall(state, destDoir, "std.comptime_to_runtime", resName);
		return creek.emit_state.EmittedValue(crossed, retType, false, false, crossed != doir.core.strings.refused);
	}
	return creek.emit_state.EmittedValue(resName, retType, false, false, true);
}

private doir.core.strings.StringId tryEmitDoirRawSymbolArg(ref creek.emit_state.EmitState state, const(char)[] doirCallee, ref const creek.comptime_eval.DoirSymbolInfo symInfo, size_t argIndex, const(char)[] rawText) {
	if (fp.string.contains(rawText, "::") && !fp.string.contains(rawText, "(") && !fp.string.contains(rawText, " ")) {
		fp.string.String rawDoirDot;
		scope(exit) fp.string.free(rawDoirDot);
		if (creek.emit_ns.resolveDoirPassthroughPath(state, rawText, rawDoirDot))
			return doir.core.strings.intern(*state.strings, fp.string.slice(rawDoirDot));
	}
	if (!expectsRawEntityOrSymbolArg(doirCallee, symInfo, argIndex)) return doir.core.strings.unnamed;
	immutable fieldRef = tryResolveRecordFieldDoirRef(state, rawText);
	if (fieldRef != doir.core.strings.unnamed) return fieldRef;
	auto sym = creek.emit_state.lookupSymbol(state, rawText);
	if (sym !is null && (sym.kind == creek.emit_state.SymbolKind.functionDecl || sym.kind == creek.emit_state.SymbolKind.globalSlot || sym.kind == creek.emit_state.SymbolKind.localSlot || sym.kind == creek.emit_state.SymbolKind.doirSymbol || sym.kind == creek.emit_state.SymbolKind.enumConstant || sym.kind == creek.emit_state.SymbolKind.comptimeConstant)) {
		if (!creek.emit_state.materializeExternSymbol(state, *sym)) return doir.core.strings.refused;
		if (fp.string.size(sym.doirName) > 0)
			return doir.core.strings.intern(*state.strings, fp.string.slice(sym.doirName));
	}
	size_t nsIndex = 0;
	fp.string.String nsDot;
	scope(exit) fp.string.free(nsDot);
	if (creek.emit_ns.resolveKnownNamespacePrefix(state, rawText, nsIndex, nsDot) && nsIndex < fp.dynarray.size(state.namespaces)) {
		const nsPath = fp.string.slice(state.namespaces[nsIndex].doirPath);
		if (nsPath.length > 0) return doir.core.strings.intern(*state.strings, nsPath);
	}
	return doir.core.strings.unnamed;
}

private doir.core.strings.StringId emitDoirCallArg(ref creek.emit_state.EmitState state, const(char)[] doirCallee, ref const creek.comptime_eval.DoirSymbolInfo symInfo, size_t argIndex, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	const rawText = creek.emit_types.cstTrimmedText(state, argNode);
	if (rawText.length >= 2 && rawText[0] == '"') {
		fp.string.String decoded;
		scope(exit) fp.string.free(decoded);
		if (creek.emit_types.decodeAdjacentStrings(state, argNode, decoded)) {
			immutable litConst = creek.emit_state.freshName(state, "_dstr_");
			immutable hasParamInfo = symInfo.found && argIndex < symInfo.paramCount && argIndex < symInfo.paramClasses.length;
			immutable wantsBytePtr = hasParamInfo
				? symInfo.paramClasses[argIndex] == creek.comptime_eval.DoirValueClass.bytePointer
				: fp.string.startsWith(doirCallee, "compiler.builder.string_");
			const strType = wantsBytePtr ? "compiler.byte_pointer" : "std.null_terminated_string";
			immutable litId = doir.core.strings.intern(*state.strings, fp.string.slice(decoded));
			if (doir.core.builders.pushConstant(state.activeBlock, litConst, doir.core.strings.intern(*state.strings, strType), doir.core.components.ast.bytesConstant(litId)) != ecrs.registry.invalidEntity)
				return litConst;
		}
	}
	immutable rawSym = tryEmitDoirRawSymbolArg(state, doirCallee, symInfo, argIndex, rawText);
	if (rawSym != doir.core.strings.unnamed) return rawSym;
	immutable maybeType = tryResolveTypeArg(state, rawText, argNode, depth + 1);
	if (maybeType != creek.types.invalidType) {
		immutable typeDoir = creek.emit_state.emitTypeName(state, maybeType);
		immutable wantsEntityArg = symInfo.found && argIndex < symInfo.paramCount && argIndex < symInfo.paramClasses.length
			&& symInfo.paramClasses[argIndex] == creek.comptime_eval.DoirValueClass.entity;
		if ((wantsEntityArg || (fp.string.startsWith(doirCallee, "std.meta.attributes.") && argIndex == 1)) && typeDoir != doir.core.strings.refused)
			return creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.meta.entity"), "std.meta.entity_of", typeDoir);
		return typeDoir;
	}
	if ((fp.string.startsWith(doirCallee, "std.attributes.") || fp.string.startsWith(doirCallee, "std.meta.attributes.")) && argIndex == 1) {
		const doirSym = creek.emit_state.lookupSymbol(state, rawText);
		if (doirSym !is null && doirSym.kind == creek.emit_state.SymbolKind.doirSymbol && fp.string.size(doirSym.doirName) > 0) {
			immutable symDoir = doir.core.strings.intern(*state.strings, fp.string.slice(doirSym.doirName));
			if (fp.string.startsWith(doirCallee, "std.meta.attributes."))
				return creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.meta.entity"), "std.meta.entity_of", symDoir);
			return symDoir;
		}
	}

	if (isDoirComptimeApiPath(doirCallee, symInfo) && expectsUnsignedIndexArg(symInfo, argIndex)) {
		auto folded = creek.emit_types.evaluateComptimeOrFold(state, argNode, creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_), depth + 1);
		scope(exit) creek.emit_types.freeConstantValue(folded);
		if (folded.kind == creek.emit_types.ConstantKind.integer) {
			immutable idxConst = creek.emit_state.freshName(state, "_didx_");
			immutable isCompU64 = symInfo.found && argIndex < symInfo.paramIsCompilerU64.length && symInfo.paramIsCompilerU64[argIndex];
			const idxType = isCompU64 ? "compiler.u64" : "std.pointer_sized";
			if (doir.core.builders.pushConstant(state.activeBlock, idxConst, doir.core.strings.intern(*state.strings, idxType), doir.core.components.ast.integerConstant(cast(ulong) folded.signedValue)) != ecrs.registry.invalidEntity)
				return idxConst;
		}
	}
	immutable emittedArg = creek.emit_expr.emitRvalue(state, argNode, depth + 1);
	return emittedArg.valid ? emittedArg.doirName : doir.core.strings.refused;
}

private bool isDoirEntityType(ref const creek.types.TypeTable types, creek.types.TypeId typeId) {
	if (typeId == creek.types.invalidType) return false;
	const info = &creek.types.typeOf(types, typeId);
	return info.kind == creek.types.TypeKind.doirType && fp.string.slice(info.doirName) == "std.meta.entity";
}

private doir.core.strings.StringId emitAttributeTargetEntity(ref creek.emit_state.EmitState state, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	const rawText = creek.emit_types.cstTrimmedText(state, argNode);
	immutable fieldRef = tryResolveRecordFieldDoirRef(state, rawText);
	if (fieldRef != doir.core.strings.unnamed)
		return creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.meta.entity"), "std.meta.entity_of", fieldRef);
	immutable inferred = creek.emit_types.inferExpressionType(state, argNode, depth + 1);
	if (isDoirEntityType(*state.types, inferred)) {
		immutable entVal = creek.emit_expr.emitRvalue(state, argNode, depth + 1);
		return entVal.valid ? entVal.doirName : doir.core.strings.refused;
	}
	immutable attrSymInfo = creek.comptime_eval.inspectDoirSymbol(state, "std.attributes.has");
	immutable rawSym = tryEmitDoirRawSymbolArg(state, "std.attributes.has", attrSymInfo, 0, rawText);
	doir.core.strings.StringId rawRef = rawSym;
	if (rawRef == doir.core.strings.unnamed) {
		immutable maybeType = tryResolveTypeArg(state, rawText, argNode, depth + 1);
		if (maybeType != creek.types.invalidType)
			rawRef = creek.emit_state.emitTypeName(state, maybeType);
	}
	if (rawRef == doir.core.strings.unnamed) {
		immutable emittedValue = creek.emit_expr.emitRvalue(state, argNode, depth + 1);
		if (!emittedValue.valid) return doir.core.strings.refused;
		if (isDoirEntityType(*state.types, emittedValue.typeId)) return emittedValue.doirName;
		rawRef = emittedValue.doirName;
	}
	if (rawRef == doir.core.strings.refused) return doir.core.strings.refused;
	return creek.emit_state.emitUnaryCall(state, doir.core.strings.intern(*state.strings, "std.meta.entity"), "std.meta.entity_of", rawRef);
}

private struct AttrKeyResult {
	doir.core.strings.StringId entity = doir.core.strings.refused;
	creek.types.TypeId attrType = creek.types.invalidType;
}

private AttrKeyResult emitAttributeKeyEntity(ref creek.emit_state.EmitState state, ecrs.registry.EntityId attrNode, size_t depth) @trusted {
	AttrKeyResult result;
	const rawText = creek.emit_types.cstTrimmedText(state, attrNode);
	immutable entType = doir.core.strings.intern(*state.strings, "std.meta.entity");
	immutable resolvedType = tryResolveTypeArg(state, rawText, attrNode, depth + 1);
	if (resolvedType != creek.types.invalidType) {
		result.attrType = resolvedType;
		immutable typeDoir = creek.emit_state.emitTypeName(state, resolvedType);
		if (typeDoir != doir.core.strings.refused)
			result.entity = creek.emit_state.emitUnaryCall(state, entType, "std.meta.entity_of", typeDoir);
		return result;
	}
	const doirSym = creek.emit_state.lookupSymbol(state, rawText);
	if (doirSym !is null && doirSym.kind == creek.emit_state.SymbolKind.doirSymbol && fp.string.size(doirSym.doirName) > 0) {
		immutable symDoir = doir.core.strings.intern(*state.strings, fp.string.slice(doirSym.doirName));
		result.entity = creek.emit_state.emitUnaryCall(state, entType, "std.meta.entity_of", symDoir);
		return result;
	}
	fp.string.String doirPath;
	scope(exit) fp.string.free(doirPath);
	if (creek.emit_ns.resolveDoirPassthroughPath(state, rawText, doirPath)) {
		immutable pathDoir = doir.core.strings.intern(*state.strings, fp.string.slice(doirPath));
		result.entity = creek.emit_state.emitUnaryCall(state, entType, "std.meta.entity_of", pathDoir);
		return result;
	}
	cast(void) creek.emit_state.failEmit(state, "unknown attribute type in `creek::has_attribute`/`creek::get_attribute`");
	return result;
}

private doir.core.strings.StringId tryResolveRecordFieldDoirRef(ref creek.emit_state.EmitState state, const(char)[] rawText) {
	const(char)[] recText;
	const(char)[] fieldName;
	size_t lastSep = fp.pointer.notFound;
	for (size_t i = 0; i + 1 < rawText.length; ++i)
		if (rawText[i] == ':' && rawText[i + 1] == ':') lastSep = i;
	if (lastSep != fp.pointer.notFound && lastSep > 0 && lastSep + 2 < rawText.length) {
		recText = rawText[0 .. lastSep];
		fieldName = rawText[lastSep + 2 .. $];
		creek.types.TypeId recId = creek.emit_state.lookupTypedef(state, recText);
		if (recId == creek.types.invalidType) recId = creek.emit_state.lookupTag(state, recText);
		if (recId != creek.types.invalidType && creek.types.typeOf(*state.types, recId).kind == creek.types.TypeKind.record
			&& creek.types.findField(*state.types, recId, fieldName) != fp.pointer.notFound) {
			immutable recDoir = creek.types.ensureDoirType(*state.types, recId, state.typesBlock, *state.strings);
			if (recDoir == doir.core.strings.refused) return doir.core.strings.unnamed;
			const joined = fp.string.joined(doir.core.strings.text(*state.strings, recDoir), ".", fieldName);
			if (joined.isNull) return doir.core.strings.unnamed;
			auto owned = cast(fp.string.String) joined.get;
			scope(exit) fp.string.free(owned);
			return doir.core.strings.intern(*state.strings, fp.string.slice(owned));
		}
	}
	size_t dotPos = fp.pointer.notFound;
	foreach (index, byteChar; rawText) {
		if (byteChar == '.') { dotPos = index; break; }
	}
	if (dotPos == fp.pointer.notFound || dotPos == 0 || dotPos + 1 >= rawText.length)
		return doir.core.strings.unnamed;
	recText = rawText[0 .. dotPos];
	fieldName = rawText[dotPos + 1 .. $];
	creek.types.TypeId recId = creek.emit_state.lookupTypedef(state, recText);
	if (recId == creek.types.invalidType) recId = creek.emit_state.lookupTag(state, recText);
	if (recId == creek.types.invalidType || creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.record)
		return doir.core.strings.unnamed;
	if (creek.types.findField(*state.types, recId, fieldName) == fp.pointer.notFound)
		return doir.core.strings.unnamed;
	immutable recDoir = creek.types.ensureDoirType(*state.types, recId, state.typesBlock, *state.strings);
	if (recDoir == doir.core.strings.refused) return doir.core.strings.unnamed;
	const joined = fp.string.joined(doir.core.strings.text(*state.strings, recDoir), ".", fieldName);
	if (joined.isNull) return doir.core.strings.unnamed;
	auto owned = cast(fp.string.String) joined.get;
	scope(exit) fp.string.free(owned);
	return doir.core.strings.intern(*state.strings, fp.string.slice(owned));
}

private creek.types.TypeId tryResolveTypeArg(ref creek.emit_state.EmitState state, const(char)[] rawText, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	if (fp.string.startsWith(rawText, "type(") || fp.string.startsWith(rawText, "_Type("))
		return creek.emit_comptime.resolveTypeExpression(state, argNode, depth);
	if (fp.string.startsWith(rawText, "typeof(") || fp.string.startsWith(rawText, "typeof_unqual(")) {
		immutable savedRoot = state.cstRoot;
		auto reparsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, rawText, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
		if (reparsed.ok) {
			state.cstRoot = reparsed.root;
			scope(exit) state.cstRoot = savedRoot;
			immutable tnNode = creek.emit_types.findDirectChild(state, reparsed.root, state.grammar.rules.typeName);
			immutable resolved = creek.emit_types.resolveTypeName(state, tnNode, depth + 1);
			if (resolved != creek.types.invalidType) return resolved;
		}
	}
	const(char)[] tagQuery = rawText;
	if (fp.string.startsWith(tagQuery, "struct ")) tagQuery = tagQuery[7 .. $];
	else if (fp.string.startsWith(tagQuery, "union ")) tagQuery = tagQuery[6 .. $];
	else if (fp.string.startsWith(tagQuery, "enum ")) tagQuery = tagQuery[5 .. $];
	while (tagQuery.length > 0 && (tagQuery[0] == ' ' || tagQuery[0] == '\t')) tagQuery = tagQuery[1 .. $];
	if (tagQuery.length != rawText.length) {
		immutable tagged = creek.emit_state.lookupTag(state, tagQuery);
		if (tagged != creek.types.invalidType) return tagged;
	}
	immutable asTypedef = creek.emit_state.lookupTypedef(state, rawText);
	if (asTypedef != creek.types.invalidType) return asTypedef;
	if (creek.emit_state.lookupSymbol(state, rawText) is null) {
		immutable asTag = creek.emit_state.lookupTag(state, rawText);
		if (asTag != creek.types.invalidType) return asTag;
	}
	return resolveBuiltinScalarName(state, rawText);
}

private creek.types.TypeId resolveBuiltinScalarName(ref const creek.emit_state.EmitState state, const(char)[] text) {
	if (text == "int") return creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	if (text == "unsigned int") return creek.types.builtinType(*state.types, creek.types.TypeKind.uint_);
	if (text == "long") return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
	if (text == "unsigned long") return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
	if (text == "short") return creek.types.builtinType(*state.types, creek.types.TypeKind.short_);
	if (text == "char") return creek.types.builtinType(*state.types, creek.types.TypeKind.char_);
	if (text == "bool") return creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
	if (text == "float") return creek.types.builtinType(*state.types, creek.types.TypeKind.float_);
	if (text == "double") return creek.types.builtinType(*state.types, creek.types.TypeKind.double_);
	if (text == "void") return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	return creek.types.invalidType;
}

private bool isDoirComptimeApiPath(const(char)[] path, ref const creek.comptime_eval.DoirSymbolInfo symInfo) @safe {
	if (symInfo.found && symInfo.isFunction) return symInfo.isAlwaysComptime;
	if (path == "compiler.assembler.pin_register" || path == "compiler.assembler.share_register")
		return false;
	return fp.string.startsWith(path, "compiler.");
}

private bool expectsRawEntityOrSymbolArg(const(char)[] path, ref const creek.comptime_eval.DoirSymbolInfo symInfo, size_t argIndex) @safe {
	if (argIndex != 0) return false;
	if (symInfo.found && symInfo.isFunction && symInfo.isAlwaysComptime && symInfo.paramCount > 0) {
		if (symInfo.paramIsDeduced[0] || symInfo.paramClasses[0] == creek.comptime_eval.DoirValueClass.type_)
			return true;
	}
	return path == "std.meta.entity_of" || fp.string.startsWith(path, "std.attributes.")
		|| fp.string.startsWith(path, "std.functions.");
}

private bool expectsUnsignedIndexArg(ref const creek.comptime_eval.DoirSymbolInfo symInfo, size_t argIndex) @safe {
	return symInfo.found && symInfo.isFunction && argIndex < symInfo.paramCount
		&& argIndex < symInfo.paramClasses.length
		&& symInfo.paramClasses[argIndex] == creek.comptime_eval.DoirValueClass.unsignedInt;
}

private doir.core.strings.StringId inferDoirResultBindingType(ref creek.emit_state.EmitState state, const(char)[] path, ref const creek.comptime_eval.DoirSymbolInfo symInfo, creek.types.TypeId retType) {
	if (symInfo.found && symInfo.isFunction && symInfo.returnClass == creek.comptime_eval.DoirValueClass.u1_)
		return doir.core.strings.intern(*state.strings, "std.u1");
	if (isDoirComptimeApiPath(path, symInfo) || (retType != creek.types.invalidType && creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.typeParam))
		return creek.emit_state.emitTypeName(state, retType);
	return doir.core.strings.intern(*state.strings, "_");
}

private creek.types.TypeId mapDoirValueClassToCreekType(ref creek.emit_state.EmitState state, creek.comptime_eval.DoirValueClass valueClass) {
	final switch (valueClass) {
		case creek.comptime_eval.DoirValueClass.u1_:
			return creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
		case creek.comptime_eval.DoirValueClass.unsignedInt:
			return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		case creek.comptime_eval.DoirValueClass.signedInt:
			return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
		case creek.comptime_eval.DoirValueClass.float_:
			return creek.types.builtinType(*state.types, creek.types.TypeKind.double_);
		case creek.comptime_eval.DoirValueClass.entity:
			return creek.types.makeDoirType(*state.types, "std.meta.entity");
		case creek.comptime_eval.DoirValueClass.level:
			return creek.types.makeDoirType(*state.types, "compiler.level");
		case creek.comptime_eval.DoirValueClass.nullTerminatedString:
			return creek.types.makeDoirType(*state.types, "std.null_terminated_string");
		case creek.comptime_eval.DoirValueClass.bytePointer:
			return creek.types.makeDoirType(*state.types, "compiler.byte_pointer");
		case creek.comptime_eval.DoirValueClass.void_:
		case creek.comptime_eval.DoirValueClass.type_:
			return creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
		case creek.comptime_eval.DoirValueClass.deduced:
		case creek.comptime_eval.DoirValueClass.unknown:
			return creek.types.invalidType;
	}
}

private creek.types.TypeId inferDoirCallReturnType(ref creek.emit_state.EmitState state, const(char)[] path, const(ecrs.registry.EntityId)[] argNodes, size_t depth, bool* isFallbackOut = null) @trusted {
	immutable info = creek.comptime_eval.inspectDoirSymbol(state, path);
	if (info.found && info.isFunction) {
		if (info.returnClass == creek.comptime_eval.DoirValueClass.deduced) {
			if (info.returnDeducedParamIndex != fp.pointer.notFound && info.returnDeducedParamIndex < argNodes.length) {
				immutable argNode = argNodes[info.returnDeducedParamIndex];
				if (info.returnFromTypeArg) {
					immutable attrType = tryResolveTypeArg(state, creek.emit_types.cstTrimmedText(state, argNode), argNode, depth);
					if (attrType != creek.types.invalidType) return attrType;
				} else {
					immutable inferred = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, argNode, depth));
					if (inferred != creek.types.invalidType) return inferred;
				}
			}
			if (argNodes.length >= 2) {
				immutable attrType = tryResolveTypeArg(state, creek.emit_types.cstTrimmedText(state, argNodes[1]), argNodes[1], depth);
				if (attrType != creek.types.invalidType) return attrType;
			}
		} else {
			immutable mapped = mapDoirValueClassToCreekType(state, info.returnClass);
			if (mapped != creek.types.invalidType) return mapped;
		}
	}
	if (isFallbackOut !is null) *isFallbackOut = true;
	return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
}

private creek.types.TypeId inferDoirValueType(ref creek.emit_state.EmitState state, const(char)[] path) {
	immutable info = creek.comptime_eval.inspectDoirSymbol(state, path);
	if (info.found && !info.isFunction) {
		if (info.valueClass == creek.comptime_eval.DoirValueClass.type_)
			return creek.types.makeDoirType(*state.types, "std.meta.entity");
		immutable mapped = mapDoirValueClassToCreekType(state, info.valueClass);
		if (mapped != creek.types.invalidType) return mapped;
	}
	return creek.types.builtinType(*state.types, creek.types.TypeKind.long_);
}

// bounded: `creek.emit_state.maxEmitDepth`, collecting `argument_expression` CST nodes inside a call suffix
private void collectArgNodes(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output, size_t depth) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	if (parse.cst.syntaxNodeOf(*state.store, node).ruleId == state.grammar.rules.argumentExpression) {
		cast(void) fp.dynarray.pushBack(output, node);
		return;
	}
	foreach (child; parse.cst.childrenOf(*state.store, node))
		collectArgNodes(state, child, output, depth + 1);
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// `doir::` passthrough, `language "doir"`, foreign `LanguageBlock`, and `unittest` lower cleanly into the shared ECRS store.
	static import creek.syntax.grammar;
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
	state.includeUnittests = true;

	const source =
		"language \"doir\" { my_val : creek.types.c_int = 7 }\n" ~
		"language \"glsl\" { vec4 main() { return vec4(1.0); } }\n" ~
		"unittest \"basic\" { creek::expect(1); }\n";
	auto parsed = creek.syntax.grammar.parseInto(grammar, store, source);
	assert(parsed.ok, "interop snippet parses");
	state.cstRoot = parsed.root;
	assert(creek.emit_stmt.emitTranslationUnit(state, parsed.root), "interop snippet emits");
	assert(fp.dynarray.size(state.unittests) == 1, "one unittest recorded");
	assert(fp.string.slice(state.unittests[0].displayName) == "basic", "unittest display name preserved");
}
