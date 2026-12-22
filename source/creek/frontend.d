/// DOIR `FrontendRegistry` integration (`I-Language`) registering Creek (`"creek"`, `.ck`) and strict ISO C23 (`"c"`, `.c`) as native host frontends.
/// Allows DOIR builds to lower `language "creek" { ... }` and `language "c" { ... }` blocks as well as `.ck`/`.c` source files directly into the shared ECRS store.
module creek.frontend;

static import creek.driver;
static import creek.emit_overload;
static import creek.emit_state;
static import creek.emit_stmt;
static import creek.preprocess;
static import creek.syntax.grammar;
static import creek.types;
static import diagnose;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.strings;
static import doir.frontend;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.string;

@nogc nothrow:


// --- public registration API -------------------------------------------------

/// Registers Creek (`"creek"` / `".ck"`) and strict ISO C23 (`"c"` / `".c"`) as native host frontends on `registry` (`I-Language`).
///
/// Params:
///   registry = Target DOIR `FrontendRegistry` (for example `build.frontends`).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.frontend;
/// doir.frontend.FrontendRegistry registry;
/// scope(exit) doir.frontend.free(registry);
/// assert(registerCreekFrontends(registry));
/// assert(doir.frontend.findFrontend(registry, "creek") !is null);
/// assert(doir.frontend.findFrontend(registry, "c") !is null);
/// assert(doir.frontend.findFrontendForPath(registry, "app.ck") !is null);
/// assert(doir.frontend.findFrontendForPath(registry, "legacy.c") !is null);
/// ---
bool registerCreekFrontends(ref doir.frontend.FrontendRegistry registry) {
	if (!doir.frontend.registerNativeFrontend(registry, "creek", &lowerCreekNativeCallback, null))
		return false;
	if (!doir.frontend.registerNativeFrontend(registry, "c", &lowerC23NativeCallback, null))
		return false;
	if (!doir.frontend.registerExtension(registry, ".ck", "creek", ecrs.registry.invalidEntity))
		return false;
	return doir.frontend.registerExtension(registry, ".c", "c", ecrs.registry.invalidEntity);
}


// --- native frontend callbacks -----------------------------------------------

// wrapper: `NativeFrontendCallback` binding Creek dialect for `language "creek"` / `.ck`
private int lowerCreekNativeCallback(void*, void* hostContext, const(char)* source, size_t sourceLen, const(char)* filePath, uint, uint, uint, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId insertBefore) @trusted {
	return lowerForeignSource(creek.driver.Dialect.creek, hostContext, source, sourceLen, filePath, targetBlock, insertBefore);
}

// wrapper: `NativeFrontendCallback` binding strict C23 dialect for `language "c"` / `.c`
private int lowerC23NativeCallback(void*, void* hostContext, const(char)* source, size_t sourceLen, const(char)* filePath, uint, uint, uint, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId insertBefore) @trusted {
	return lowerForeignSource(creek.driver.Dialect.strictC23, hostContext, source, sourceLen, filePath, targetBlock, insertBefore);
}

private int lowerForeignSource(creek.driver.Dialect dialect, void* hostContext, const(char)* source, size_t sourceLen, const(char)* filePath, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId insertBefore) @trusted {
	auto evaluation = cast(doir.core.evaluation.Evaluation*) hostContext;
	if (evaluation is null || evaluation.store is null || evaluation.strings is null || targetBlock == ecrs.registry.invalidEntity)
		return 1;
	const sourceSlice = (source !is null && sourceLen > 0) ? source[0 .. sourceLen] : "";
	const pathSlice = cStringSlice(filePath);
	const displayPath = pathSlice.length > 0 ? pathSlice : (dialect == creek.driver.Dialect.creek ? "<creek>" : "<c>");

	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	if (!creek.syntax.grammar.loadGrammar(grammar, dialect))
		return reportFrontendFailure(*evaluation, insertBefore, "failed loading Creek grammar");

	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	if (!creek.types.initialize(types))
		return reportFrontendFailure(*evaluation, insertBefore, "out of memory initializing Creek type table");

	auto scratchRoot = doir.core.builders.createRoot(*evaluation.store);
	if (scratchRoot.block == ecrs.registry.invalidEntity)
		return reportFrontendFailure(*evaluation, insertBefore, "out of memory creating Creek scratch block");
	scope(exit) cast(void) ecrs.context.removeEntity(*evaluation.store, scratchRoot.block);

	auto typesBlock = doir.core.builders.createRoot(*evaluation.store);
	if (typesBlock.block == ecrs.registry.invalidEntity)
		return reportFrontendFailure(*evaluation, insertBefore, "out of memory creating Creek types block");
	bool ownsTypesBlock = true;
	scope(exit) if (ownsTypesBlock) cast(void) ecrs.context.removeEntity(*evaluation.store, typesBlock.block);

	creek.preprocess.PreprocessOptions preOptions;
	preOptions.dialect = dialect;
	auto pre = creek.preprocess.preprocessSource(*evaluation.store, displayPath, sourceSlice, preOptions);
	scope(exit) creek.preprocess.free(pre);
	if (!pre.ok)
		return reportFrontendFailure(*evaluation, insertBefore, fp.string.size(pre.errorMessage) > 0 ? fp.string.slice(pre.errorMessage) : "Creek preprocessing failed");

	const parsed = creek.syntax.grammar.parseInto(grammar, *evaluation.store, fp.string.slice(pre.output));
	if (!parsed.ok)
		return reportFrontendFailure(*evaluation, insertBefore, "Creek syntax error in embedded `language` block");

	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	if (!creek.emit_state.initializeEmitState(state, *evaluation.store, *evaluation.strings, grammar, types, scratchRoot, creek.emit_state.EmitMode.objectFile))
		return reportFrontendFailure(*evaluation, insertBefore, "out of memory initializing Creek emitter");
	state.typesBlock = typesBlock;
	state.currentUnitEntity = pre.unitEntity;
	state.currentSourcePath = displayPath;
	if (!hasNamedChild(*evaluation.store, *evaluation.strings, targetBlock, "creek")) {
		if (!creek.emit_state.mountCreekLibrary(state, *evaluation.positions))
			return reportFrontendFailure(*evaluation, insertBefore, "failed mounting embedded creek.doir library");
	}
	if (!creek.emit_stmt.collectUnitDefinedSymbols(state, parsed.root)
		|| !creek.emit_stmt.emitTranslationUnit(state, parsed.root)
		|| !creek.emit_overload.materializePendingOverloadExterns(state)) {
		const errorText = fp.string.size(state.errorMessage) > 0 ? fp.string.slice(state.errorMessage) : "Creek lowering failed";
		return reportFrontendFailure(*evaluation, insertBefore, errorText);
	}
	immutable spliced = creek.emit_state.spliceTypesIntoRoot(*evaluation.store, scratchRoot.block, typesBlock.block);
	if (spliced) ownsTypesBlock = false;
	if (!spliced)
		return reportFrontendFailure(*evaluation, insertBefore, "out of memory ordering Creek DOIR type declarations");
	if (!spliceDeclarationsBefore(*evaluation, targetBlock, insertBefore, scratchRoot.block))
		return reportFrontendFailure(*evaluation, insertBefore, "out of memory splicing lowered Creek declarations into DOIR block");
	return 0;
}


// --- AST splicing and lexical positioning ------------------------------------

private const(char)[] cStringSlice(const(char)* ptr) @trusted {
	if (ptr is null) return "";
	size_t length = 0;
	while (ptr[length] != '\0') ++length;
	return ptr[0 .. length];
}

private int reportFrontendFailure(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] message) {
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, message, "check the Creek/C23 source inside this `language` block");
	return 1;
}

private bool hasNamedChild(ref const ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId blockEntity, const(char)[] name) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	if (block is null) return false;
	immutable targetId = doir.core.strings.find(strings, name);
	if (targetId == doir.core.strings.unnamed) return false;
	foreach (child; fp.dynarray.slice(block.related)) {
		const childName = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, child);
		if (childName !is null && childName.value == targetId) return true;
	}
	return false;
}

private bool spliceDeclarationsBefore(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId insertBefore, ecrs.registry.EntityId scratchRoot) {
	auto store = evaluation.store;
	const srcBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, scratchRoot);
	if (srcBlock is null) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) items;
	scope(exit) fp.dynarray.free(items);
	foreach (child; fp.dynarray.slice(srcBlock.related))
		if (!fp.dynarray.pushBack(items, child)) return false;

	auto dstBlock = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, targetBlock);
	if (dstBlock is null) return false;
	size_t insertAt = fp.dynarray.size(dstBlock.related);
	if (insertBefore != ecrs.registry.invalidEntity) {
		foreach (index, existing; fp.dynarray.slice(dstBlock.related)) {
			if (existing == insertBefore) {
				insertAt = index;
				break;
			}
		}
	}

	foreach (child; fp.dynarray.slice(items)) {
		if (!insertChildAt(evaluation, targetBlock, insertAt, child)) return false;
		++insertAt;
	}
	if (auto mutableSrc = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, scratchRoot))
		fp.dynarray.clear(mutableSrc.related);
	if (ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*store, targetBlock)) {
		cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*store, targetBlock);
		++evaluation.nameIndexEpoch;
	}
	++evaluation.storeMutations;
	return true;
}

private bool insertChildAt(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetBlock, size_t insertAt, ecrs.registry.EntityId child) {
	auto store = evaluation.store;
	auto dstBlock = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, targetBlock);
	if (dstBlock is null || !fp.dynarray.pushBack(dstBlock.related, child)) return false;
	auto updated = fp.dynarray.slice(dstBlock.related);
	for (size_t i = updated.length; i-- > insertAt + 1;)
		updated[i] = updated[i - 1];
	updated[insertAt] = child;
	if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, child, doir.core.components.ast.Parent([targetBlock])))
		return false;
	if (evaluation.positions is null) return true;

	doir.core.positions.Position parentPos = doir.core.positions.root;
	if (const pPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, targetBlock))
		parentPos = pPos.at;
	doir.core.positions.Position before = doir.core.positions.end;
	if (insertAt > 0)
		if (const prevPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, updated[insertAt - 1]))
			before = prevPos.at;
	doir.core.positions.Position after = doir.core.positions.end;
	if (insertAt + 1 < updated.length)
		if (const nextPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, updated[insertAt + 1]))
			after = nextPos.at;
	immutable assigned = doir.core.positions.between(*evaluation.positions, parentPos, before, after);
	if (assigned == doir.core.positions.refused) return false;
	return assignSubtreePositions(*store, *evaluation.positions, child, assigned, 0);
}

// bounded: `doir.core.limits.maxNesting`, assigning lexical positions to a spliced Creek DOIR subtree
private bool assignSubtreePositions(ref ecrs.context.Context store, ref doir.core.positions.Positions positions, ecrs.registry.EntityId entity, doir.core.positions.Position pos, size_t depth) {
	if (depth >= doir.core.limits.maxNesting) return true;
	if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(store, entity, doir.core.components.source.LexicalPosition(pos)))
		return false;
	if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, entity)) {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) children;
		scope(exit) fp.dynarray.free(children);
		foreach (child; fp.dynarray.slice(block.related))
			if (!fp.dynarray.pushBack(children, child)) return false;
		doir.core.positions.Position previous = doir.core.positions.end;
		foreach (child; fp.dynarray.slice(children)) {
			immutable childPos = doir.core.positions.between(positions, pos, previous, doir.core.positions.end);
			if (childPos == doir.core.positions.refused) return false;
			if (!assignSubtreePositions(store, positions, child, childPos, depth + 1)) return false;
			previous = childPos;
		}
	}
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(store, entity)) {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) parameters;
		scope(exit) fp.dynarray.free(parameters);
		foreach (parameter; fp.dynarray.slice(inputs.related))
			if (!fp.dynarray.pushBack(parameters, parameter)) return false;
		doir.core.positions.Position previous = doir.core.positions.end;
		foreach (parameter; fp.dynarray.slice(parameters)) {
			immutable paramPos = doir.core.positions.between(positions, pos, previous, doir.core.positions.end);
			if (paramPos == doir.core.positions.refused) return false;
			if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(store, parameter, doir.core.components.source.LexicalPosition(paramPos)))
				return false;
			previous = paramPos;
		}
	}
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Registering Creek on `doir.build.Build.frontends` lowers `language "creek" { ... }` directly inside a DOIR module.
	static import doir.build;

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	assert(registerCreekFrontends(build.frontends), "registers Creek and C23 frontends");
	assert(doir.frontend.findFrontend(build.frontends, "creek") !is null, "creek frontend registered");
	assert(doir.frontend.findFrontendForPath(build.frontends, "demo.ck") !is null, ".ck extension registered");
	assert(doir.frontend.findFrontendForPath(build.frontends, "demo.c") !is null, ".c extension registered");

	auto preludeDir = creek.driver.discoverDoirPrelude(null, null);
	scope(exit) fp.string.free(preludeDir);
	if (fp.string.size(preludeDir) == 0) return;
	fp.string.String normalized;
	scope(exit) fp.string.free(normalized);
	assert(fp.string.concatenate(normalized, fp.string.slice(preludeDir)), "copies prelude path");
	if (fp.string.slice(normalized)[$ - 1] != '/')
		assert(fp.string.concatenate(normalized, "/"), "adds trailing slash");

	build.emitAsLibrary = true;
	const targetCopy = fp.string.clone("targets.x86_linux");
	assert(!targetCopy.isNull, "clones target name");
	build.explicitTargetName = cast(fp.string.String) targetCopy.get;
	const prelude = doir.build.Prelude(fp.string.slice(normalized), null, null, null);
	static immutable string doirSource =
		"language \"creek\" {\n"
		~ "\tconstexpr int add_seven(int x) { return x + 7; }\n"
		~ "}\n"
		~ "three : creek.types.c_int = 3\n"
		~ "ten : creek.types.c_int = add_seven(three)\n";
	assert(doir.build.open(build, prelude, "embed_creek.doir", doirSource, doir.build.Role.program), "opens DOIR build with embedded Creek block");
	assert(doir.build.evaluate(build) == doir.build.Outcome.built, "DOIR evaluates embedded language \"creek\" block cleanly");
}
