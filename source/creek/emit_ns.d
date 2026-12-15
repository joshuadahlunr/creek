/// Creek namespaces (`R-Merge`), `using` declarations/directives, target-dispatched pure-DOIR C++ ABI mangling (`machine.cxx_mangle`), `[[creek::method]]`/`[[creek::cxx_class]]`, and general UFCS (`creek.spec.md` §5.5).
module creek.emit_ns;

static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_expr;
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


// --- public types ------------------------------------------------------------

/// Parsed Creek linkage, class, method, and specialization attributes extracted from `[[...]]` specifiers on a declaration or type.
/// Release with `scope(exit) freeDeclAttrInfo(info)`.
struct DeclAttrInfo {
	fp.string.String linkName; /// Explicit symbol name from `[[creek::link_name("...")]]`; owned.
	fp.string.String methodTypeName; /// Target record name from `[[creek::method(TYPE)]]`; owned.
	fp.dynarray.DynamicArray!(fp.string.String) specializationClauses; /// Raw argument clauses from `[[creek::export_specialization(...)]]` / `[[creek::instantiate(...)]]`; owned.
	bool hasLinkName = false; /// True when `[[creek::link_name("...")]]` appeared.
	bool hasMethod = false; /// True when `[[creek::method(TYPE)]]` appeared.
	bool isUnmangled = false; /// True when `[[creek::unmangled]]` appeared.
	bool isCxxClass = false; /// True when `[[creek::cxx_class]]` appeared.
}

/// Entity category for `applyCxxSymbolMangling`.
enum MangleEntityKind : ubyte {
	function_, /// Function or `[[creek::method(TYPE)]]` member function.
	variable_, /// Namespaced external-linkage global variable.
}

/// Releases all owned strings inside `info`.
///
/// Params:
///   info = Attribute bundle to free.
///
/// Examples:
/// ---
/// DeclAttrInfo info;
/// freeDeclAttrInfo(info);
/// assert(!info.hasMethod);
/// ---
void freeDeclAttrInfo(ref DeclAttrInfo info) {
	fp.string.free(info.linkName);
	fp.string.free(info.methodTypeName);
	foreach (ref item; fp.dynarray.slice(info.specializationClauses))
		fp.string.free(item);
	fp.dynarray.free(info.specializationClauses);
	info = DeclAttrInfo.init;
}


// --- namespace & using lowering ----------------------------------------------

// bounded: `creek.emit_state.maxEmitDepth`, nested `namespace a::b { ... }` and `namespace alias = a::b;`
/// Lowers a Creek `namespace_declaration` (`namespace a::b { ... }` or `namespace alias = a::b;`) (`CK-Namespace`, `R-Merge`).
///
/// Params:
///   state = Emitter state.
///   node = `namespace_declaration` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitNamespaceDeclaration(state, ecrs.registry.invalidEntity));
/// ---
bool emitNamespaceDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	const raw = creek.emit_types.cstTrimmedText(state, node);

	ecrs.registry.EntityId aliasIdent = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId qualNode = ecrs.registry.invalidEntity;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.identifier && aliasIdent == ecrs.registry.invalidEntity) aliasIdent = child;
		else if (rule == rules.qualifiedIdentifier && qualNode == ecrs.registry.invalidEntity) qualNode = child;
	}
	if (qualNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed `namespace` declaration");

	const pathText = creek.emit_types.extractIdentifierText(state, qualNode);
	if (aliasIdent != ecrs.registry.invalidEntity && !fp.string.contains(raw, "{")) {
		const aliasName = creek.emit_types.extractIdentifierText(state, aliasIdent);
		immutable targetNs = resolveNamespacePathOrPassthrough(state, pathText);
		if (targetNs == fp.pointer.notFound)
			return creek.emit_state.failEmit(state, "unknown target namespace in `namespace` alias");
		return registerNamespaceAlias(state, aliasName, targetNs);
	}

	immutable targetNs = openNamespaceChain(state, pathText);
	if (targetNs == fp.pointer.notFound) return false;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) nsAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(nsAttrs);
	creek.emit_attr.collectAttributes(state, node, nsAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	immutable savedNs = state.currentNamespace;
	state.currentNamespace = targetNs;
	scope(exit) state.currentNamespace = savedNs;

	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		if (parse.cst.syntaxNodeOf(*state.store, child).ruleId == rules.externalDeclaration) {
			if (!creek.emit_stmt.emitExternalDeclarationNode(state, child)) return false;
		}
	}
	if (fp.dynarray.size(nsAttrs) > 0) {
		const nsDotPath = fp.string.slice(state.namespaces[targetNs].doirPath);
		immutable nsDoirId = nsDotPath.length > 0 ? doir.core.strings.intern(*state.strings, nsDotPath) : doir.core.strings.unnamed;
		if (!creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(nsAttrs), creek.types.AttrTarget.ns, nsDoirId))
			return false;
	}
	return true;
}

/// Resolves a namespace prefix path (including aliases and `doir::` / imported `.doir` passthroughs) for qualified attribute lookup (`CK-Attr`).
///
/// Params:
///   state = Emitter state.
///   prefix = `::`-separated namespace prefix (without trailing leaf name).
///   nsIndexOut = Receives the resolved namespace index in `state.namespaces`.
///   doirDotOut = Receives the dot-joined DOIR prefix when the resolved namespace is a passthrough.
///
/// Returns: True if `prefix` resolves to a known namespace in scope, or false for unknown vendor prefixes.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import fp.string;
/// creek.emit_state.EmitState state;
/// size_t nsIdx = 0;
/// fp.string.String dotPath;
/// scope(exit) fp.string.free(dotPath);
/// assert(!resolveKnownNamespacePrefix(state, "clang", nsIdx, dotPath));
/// ---
bool resolveKnownNamespacePrefix(ref creek.emit_state.EmitState state, const(char)[] prefix, ref size_t nsIndexOut, ref fp.string.String doirDotOut) {
	nsIndexOut = 0;
	if (prefix.length == 0 || fp.dynarray.size(state.namespaces) == 0) return false;
	immutable resolved = resolveNamespacePathOrPassthrough(state, prefix);
	if (resolved == fp.pointer.notFound) return false;
	nsIndexOut = resolved;
	if (resolved < fp.dynarray.size(state.namespaces) && state.namespaces[resolved].isDoirPassthrough) {
		const baseDot = fp.string.slice(state.namespaces[resolved].doirPath);
		if (baseDot.length > 0 && !fp.string.concatenate(doirDotOut, baseDot)) return false;
	}
	return true;
}

// bounded: `creek.emit_state.maxEmitDepth`, `using namespace a::b;`, `using Alias = Type;`, and `using a::b::sym;`
/// Lowers a Creek `using_declaration` (`CK-Using`) at file, namespace, or block scope.
///
/// Params:
///   state = Emitter state.
///   node = `using_declaration` CST entity.
///   depth = Recursion depth counter.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(emitUsingDeclaration(state, ecrs.registry.invalidEntity));
/// ---
bool emitUsingDeclaration(ref creek.emit_state.EmitState state, ecrs.registry.EntityId node, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return true;
	const rules = &state.grammar.rules;
	const raw = creek.emit_types.cstTrimmedText(state, node);

	immutable typeNode = creek.emit_types.findDirectChild(state, node, rules.typeName);
	if (typeNode != ecrs.registry.invalidEntity) {
		immutable identNode = creek.emit_types.findDirectChild(state, node, rules.identifier);
		const aliasName = creek.emit_types.extractIdentifierText(state, identNode);
		immutable resolvedType = creek.emit_types.resolveTypeName(state, typeNode, depth + 1);
		if (aliasName.length == 0 || resolvedType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "invalid `using Alias = Type` declaration");
		if (!creek.emit_state.registerTypedef(state, aliasName, resolvedType)) return false;
		fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) aliasAttrs;
		scope(exit) creek.emit_attr.freeRawAttributes(aliasAttrs);
		creek.emit_attr.collectAttributes(state, node, aliasAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
		if (fp.dynarray.size(aliasAttrs) > 0) {
			immutable targetDoir = creek.types.ensureDoirType(*state.types, resolvedType, state.typesBlock, *state.strings);
			immutable aliasId = creek.emit_state.freshName(state, "_c_ta_");
			immutable typeKeyword = doir.core.strings.intern(*state.strings, "type");
			immutable doir.core.strings.StringId[1] copyArgs = [targetDoir];
			if (doir.core.builders.pushCall(state.rootBlock, aliasId, typeKeyword, doir.core.strings.intern(*state.strings, "std.types.distinct_copy"), copyArgs[]) == ecrs.registry.invalidEntity)
				return creek.emit_state.failEmit(state, "out of memory emitting attributed type alias");
			return creek.emit_attr.applyEntityAttributes(state, fp.dynarray.slice(aliasAttrs), creek.types.AttrTarget.typeAlias, aliasId);
		}
		return true;
	}

	immutable qualNode = creek.emit_types.findDirectChild(state, node, rules.qualifiedIdentifier);
	if (qualNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed `using` declaration");
	const pathText = creek.emit_types.extractIdentifierText(state, qualNode);

	if (isUsingNamespaceForm(raw)) {
		immutable targetNs = resolveNamespacePathOrPassthrough(state, pathText);
		if (targetNs == fp.pointer.notFound)
			return creek.emit_state.failEmit(state, "unknown namespace in `using namespace` directive");
		return registerUsedNamespace(state, targetNs);
	}

	const(char)[] prefix;
	const(char)[] leaf;
	if (!splitQualifiedTail(pathText, prefix, leaf))
		return creek.emit_state.failEmit(state, "`using` declaration requires a qualified name");
	immutable targetNs = prefix.length == 0 ? 0 : resolveNamespacePathOrPassthrough(state, prefix);
	if (targetNs == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "unknown namespace in `using` declaration");
	if (!state.namespaces[targetNs].isDoirPassthrough && !namespaceDefinesName(state, targetNs, leaf))
		return creek.emit_state.failEmit(state, "target symbol or type not found in `using` declaration");
	return registerUsingBinding(state, leaf, targetNs);
}

/// Builds the DOIR dot-qualified reference name for declaration `leafName` inside `ownerNs` (e.g. `"math.add"`).
///
/// Params:
///   state = Emitter state.
///   ownerNs = Owning namespace index (`0` for global root).
///   leafName = Unqualified declaration identifier.
///
/// Returns: Owned DOIR reference string, or empty on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import fp.string;
/// creek.emit_state.EmitState state;
/// auto built = buildQualifiedDoirName(state, 0, "foo");
/// scope(exit) fp.string.free(built);
/// assert(fp.string.slice(built) == "foo");
/// ---
fp.string.String buildQualifiedDoirName(ref const creek.emit_state.EmitState state, size_t ownerNs, const(char)[] leafName) {
	if (ownerNs == 0 || ownerNs >= fp.dynarray.size(state.namespaces)) {
		const copy = fp.string.clone(leafName);
		return copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get;
	}
	const nsDoir = fp.string.slice(state.namespaces[ownerNs].doirPath);
	const joined = fp.string.joined(nsDoir, ".", leafName);
	return joined.isNull ? fp.string.String.init : cast(fp.string.String) joined.get;
}

/// Opens or creates a Creek namespace `name` under `state.currentNamespace` (for macro-free `import <hdr.h> as ns;`).
///
/// Params:
///   state = Emitter state.
///   name = Leaf namespace identifier.
///
/// Returns: Namespace index in `state.namespaces`, or `fp.pointer.notFound` on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import fp.pointer;
/// creek.emit_state.EmitState state;
/// assert(openCreekNamespaceAtCurrent(state, "") == fp.pointer.notFound);
/// ---
size_t openCreekNamespaceAtCurrent(ref creek.emit_state.EmitState state, const(char)[] name) @trusted {
	if (name.length == 0 || state.store is null) return fp.pointer.notFound;
	return getOrCreateNamespace(state, state.currentNamespace, name);
}

/// Registers a virtual DOIR passthrough namespace `aliasName` mapping `aliasName::x` directly to `<doirRootPath>.x` (for `import "mod.doir" as ns;`).
///
/// Params:
///   state = Emitter state.
///   aliasName = Creek namespace identifier visible in the current scope.
///   doirRootPath = DOIR namespace path backing this import.
///
/// Returns: Namespace index in `state.namespaces`, or `fp.pointer.notFound` on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import fp.pointer;
/// creek.emit_state.EmitState state;
/// assert(registerDoirPassthroughNamespace(state, "", "") == fp.pointer.notFound);
/// ---
size_t registerDoirPassthroughNamespace(ref creek.emit_state.EmitState state, const(char)[] aliasName, const(char)[] doirRootPath) {
	if (aliasName.length == 0) return fp.pointer.notFound;
	immutable parentIdx = state.currentNamespace;
	foreach (index, ref existing; fp.dynarray.slice(state.namespaces)) {
		if (index != 0 && existing.parentIndex == parentIdx && fp.string.slice(existing.name) == aliasName) {
			existing.isDoirPassthrough = true;
			fp.string.free(existing.doirPath);
			const pathCopy = fp.string.clone(doirRootPath);
			if (!pathCopy.isNull) existing.doirPath = cast(fp.string.String) pathCopy.get;
			return index;
		}
	}
	creek.emit_state.NamespaceEntry created;
	created.parentIndex = parentIdx;
	created.isDoirPassthrough = true;
	const nameCopy = fp.string.clone(aliasName);
	const fullCopy = fp.string.clone(aliasName);
	const doirCopy = fp.string.clone(doirRootPath);
	if (nameCopy.isNull || fullCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!fullCopy.isNull) { auto owned = cast(fp.string.String) fullCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return fp.pointer.notFound;
	}
	created.name = cast(fp.string.String) nameCopy.get;
	created.fullPath = cast(fp.string.String) fullCopy.get;
	created.doirPath = cast(fp.string.String) doirCopy.get;
	immutable newIdx = fp.dynarray.size(state.namespaces);
	if (!fp.dynarray.pushBack(state.namespaces, created)) {
		fp.string.free(created.name);
		fp.string.free(created.fullPath);
		fp.string.free(created.doirPath);
		return fp.pointer.notFound;
	}
	return newIdx;
}

/// Resolves `identText` through built-in `doir::`, `namespace alias = doir::...`, `using`, or `import "mod.doir"` passthrough namespaces into a dot-separated DOIR path.
///
/// Params:
///   state = Emitter state.
///   identText = Qualified or unqualified Creek identifier text.
///   doirDotOut = Output string receiving the mapped DOIR path when matched.
///
/// Returns: True if `identText` resolves to a DOIR passthrough path, or false otherwise.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import fp.string;
/// creek.emit_state.EmitState state;
/// fp.string.String mapped;
/// scope(exit) fp.string.free(mapped);
/// assert(!resolveDoirPassthroughPath(state, "plain", mapped));
/// ---
bool resolveDoirPassthroughPath(ref const creek.emit_state.EmitState state, const(char)[] identText, ref fp.string.String doirDotOut) {
	fp.string.free(doirDotOut);
	if (identText.length == 0 || fp.dynarray.size(state.namespaces) == 0) return false;
	if (fp.string.contains(identText, "::"))
		return resolveQualifiedDoirPassthrough(state, identText, doirDotOut);
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		const frame = &fp.dynarray.slice(state.scopes)[index - 1];
		foreach (ref item; fp.dynarray.slice(frame.usingBindings)) {
			if (fp.string.slice(item.name) == identText && item.targetNamespace < fp.dynarray.size(state.namespaces) && state.namespaces[item.targetNamespace].isDoirPassthrough)
				return joinDoirPassthroughLeaf(fp.string.slice(state.namespaces[item.targetNamespace].doirPath), identText, doirDotOut);
		}
		foreach (nsIdx; fp.dynarray.slice(frame.usedNamespaces)) {
			if (nsIdx < fp.dynarray.size(state.namespaces) && state.namespaces[nsIdx].isDoirPassthrough)
				return joinDoirPassthroughLeaf(fp.string.slice(state.namespaces[nsIdx].doirPath), identText, doirDotOut);
		}
	}
	return false;
}

/// Resolves `identText` as a `doir::` passthrough type (`doir::std::meta::entity`, `doir::compiler::level`, `doir::std::c_string`, etc.) into a canonical `TypeKind.doirType`.
///
/// Params:
///   state = Emitter state.
///   identText = Qualified or unqualified type identifier.
///
/// Returns: Canonical `TypeId`, or `creek.types.invalidType` if not a DOIR type.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(lookupDoirPassthroughType(state, "int") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupDoirPassthroughType(ref creek.emit_state.EmitState state, const(char)[] identText) {
	fp.string.String doirPath;
	scope(exit) fp.string.free(doirPath);
	if (!resolveDoirPassthroughPath(state, identText, doirPath))
		return creek.types.invalidType;
	const full = fp.string.slice(doirPath);
	if (!isKnownDoirTypePath(full)) return creek.types.invalidType;
	return creek.types.makeDoirType(*state.types, full);
}


// --- qualified & namespace lookup --------------------------------------------

/// Resolves a qualified symbol name (`a::b::x` or `::x`) across Creek namespaces.
///
/// Params:
///   state = Emitter state.
///   path = Qualified identifier text containing `::`.
///
/// Returns: Borrowed pointer to the matching `SymbolEntry`, or null if unresolved.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(lookupQualifiedSymbol(state, "missing::x") is null);
/// ---
creek.emit_state.SymbolEntry* lookupQualifiedSymbol(ref creek.emit_state.EmitState state, const(char)[] path) {
	const(char)[] prefix;
	const(char)[] leaf;
	if (!splitQualifiedTail(path, prefix, leaf)) return null;
	if (prefix.length == 0)
		return findSymbolInRootFrame(state, leaf);
	immutable targetNs = resolveNamespacePath(state, prefix);
	if (targetNs == fp.pointer.notFound) return null;
	return findSymbolInNamespace(state, targetNs, leaf);
}

/// Resolves a qualified typedef name (`a::b::T` or `::T`) across Creek namespaces.
///
/// Params:
///   state = Emitter state.
///   path = Qualified identifier text containing `::`.
///
/// Returns: Matching `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(lookupQualifiedTypedef(state, "missing::T") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupQualifiedTypedef(ref const creek.emit_state.EmitState state, const(char)[] path) {
	const(char)[] prefix;
	const(char)[] leaf;
	if (!splitQualifiedTail(path, prefix, leaf)) return creek.types.invalidType;
	if (prefix.length == 0)
		return findTypedefInRootFrame(state, leaf);
	immutable targetNs = resolveNamespacePath(state, prefix);
	if (targetNs == fp.pointer.notFound) return creek.types.invalidType;
	return findTypedefInNamespace(state, targetNs, leaf);
}

/// Resolves a qualified struct/union/enum tag (`a::b::Vec2` or `::Vec2`) across Creek namespaces.
///
/// Params:
///   state = Emitter state.
///   path = Qualified identifier text containing `::`.
///
/// Returns: Matching `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(lookupQualifiedTag(state, "missing::S") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupQualifiedTag(ref const creek.emit_state.EmitState state, const(char)[] path) {
	const(char)[] prefix;
	const(char)[] leaf;
	if (!splitQualifiedTail(path, prefix, leaf)) return creek.types.invalidType;
	if (prefix.length == 0)
		return findTagInRootFrame(state, leaf);
	immutable targetNs = resolveNamespacePath(state, prefix);
	if (targetNs == fp.pointer.notFound) return creek.types.invalidType;
	return findTagInNamespace(state, targetNs, leaf);
}

/// Looks up `name` via `using a::b::x;` and `using namespace a::b;` bindings stored in lexical `frame`, diagnosing ambiguities.
///
/// Params:
///   state = Emitter state.
///   frame = Lexical `ScopeFrame` being searched.
///   name = Unqualified identifier.
///
/// Returns: Matching `SymbolEntry*`, or null if absent or ambiguous (`state.failed` set on ambiguity).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.ScopeFrame frame;
/// assert(lookupFrameUsingSymbol(state, frame, "x") is null);
/// ---
creek.emit_state.SymbolEntry* lookupFrameUsingSymbol(ref creek.emit_state.EmitState state, ref const creek.emit_state.ScopeFrame frame, const(char)[] name) {
	foreach (ref item; fp.dynarray.slice(frame.usingBindings)) {
		if (fp.string.slice(item.name) == name) {
			auto found = findSymbolInNamespace(state, item.targetNamespace, name);
			if (found !is null) return found;
		}
	}
	return searchUsedNamespaceSymbols(state, fp.dynarray.slice(frame.usedNamespaces), name);
}

/// Looks up typedef `name` via `using` declarations and `using namespace` directives in `frame`.
///
/// Params:
///   state = Emitter state.
///   frame = Lexical `ScopeFrame`.
///   name = Unqualified type identifier.
///
/// Returns: Matching `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_state.ScopeFrame frame;
/// assert(lookupFrameUsingTypedef(state, frame, "T") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupFrameUsingTypedef(ref const creek.emit_state.EmitState state, ref const creek.emit_state.ScopeFrame frame, const(char)[] name) {
	foreach (ref item; fp.dynarray.slice(frame.usingBindings)) {
		if (fp.string.slice(item.name) == name) {
			immutable found = findTypedefInNamespace(state, item.targetNamespace, name);
			if (found != creek.types.invalidType) return found;
		}
	}
	foreach (nsIdx; fp.dynarray.slice(frame.usedNamespaces)) {
		immutable found = findTypedefInNamespace(state, nsIdx, name);
		if (found != creek.types.invalidType) return found;
	}
	return creek.types.invalidType;
}

/// Looks up tag `name` via `using` declarations and `using namespace` directives in `frame`.
///
/// Params:
///   state = Emitter state.
///   frame = Lexical `ScopeFrame`.
///   name = Unqualified tag identifier.
///
/// Returns: Matching `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.emit_state.ScopeFrame frame;
/// assert(lookupFrameUsingTag(state, frame, "S") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupFrameUsingTag(ref const creek.emit_state.EmitState state, ref const creek.emit_state.ScopeFrame frame, const(char)[] name) {
	foreach (ref item; fp.dynarray.slice(frame.usingBindings)) {
		if (fp.string.slice(item.name) == name) {
			immutable found = findTagInNamespace(state, item.targetNamespace, name);
			if (found != creek.types.invalidType) return found;
		}
	}
	foreach (nsIdx; fp.dynarray.slice(frame.usedNamespaces)) {
		immutable found = findTagInNamespace(state, nsIdx, name);
		if (found != creek.types.invalidType) return found;
	}
	return creek.types.invalidType;
}

/// Searches the enclosing namespace chain from `state.currentNamespace` outward to global root `0` for symbol `name`.
///
/// Params:
///   state = Emitter state.
///   name = Unqualified symbol identifier.
///
/// Returns: Matching `SymbolEntry*`, or null if absent or ambiguous.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(lookupNamespaceSymbol(state, "x") is null);
/// ---
creek.emit_state.SymbolEntry* lookupNamespaceSymbol(ref creek.emit_state.EmitState state, const(char)[] name) {
	size_t cursor = state.currentNamespace;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		auto direct = findSymbolInNamespace(state, cursor, name);
		if (direct !is null) return direct;
		const nsPtr = &state.namespaces[cursor];
		foreach (ref item; fp.dynarray.slice(nsPtr.usingBindings)) {
			if (fp.string.slice(item.name) == name) {
				auto viaItem = findSymbolInNamespace(state, item.targetNamespace, name);
				if (viaItem !is null) return viaItem;
			}
		}
		auto viaDir = searchUsedNamespaceSymbols(state, fp.dynarray.slice(nsPtr.usedNamespaces), name);
		if (viaDir !is null || state.failed) return viaDir;
		cursor = state.namespaces[cursor].parentIndex;
	}
	return null;
}

/// Searches the enclosing namespace chain from `state.currentNamespace` outward to root `0` for typedef `name`.
///
/// Params:
///   state = Emitter state.
///   name = Unqualified type identifier.
///
/// Returns: Matching `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(lookupNamespaceTypedef(state, "T") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupNamespaceTypedef(ref const creek.emit_state.EmitState state, const(char)[] name) {
	size_t cursor = state.currentNamespace;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		immutable direct = findTypedefInNamespace(state, cursor, name);
		if (direct != creek.types.invalidType) return direct;
		const nsPtr = &state.namespaces[cursor];
		foreach (ref item; fp.dynarray.slice(nsPtr.usingBindings)) {
			if (fp.string.slice(item.name) == name) {
				immutable viaItem = findTypedefInNamespace(state, item.targetNamespace, name);
				if (viaItem != creek.types.invalidType) return viaItem;
			}
		}
		foreach (nsIdx; fp.dynarray.slice(nsPtr.usedNamespaces)) {
			immutable viaDir = findTypedefInNamespace(state, nsIdx, name);
			if (viaDir != creek.types.invalidType) return viaDir;
		}
		cursor = state.namespaces[cursor].parentIndex;
	}
	return creek.types.invalidType;
}

/// Searches the enclosing namespace chain from `state.currentNamespace` outward to root `0` for tag `name`.
///
/// Params:
///   state = Emitter state.
///   name = Unqualified tag identifier.
///
/// Returns: Matching `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// assert(lookupNamespaceTag(state, "S") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupNamespaceTag(ref const creek.emit_state.EmitState state, const(char)[] name) {
	size_t cursor = state.currentNamespace;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		immutable direct = findTagInNamespace(state, cursor, name);
		if (direct != creek.types.invalidType) return direct;
		const nsPtr = &state.namespaces[cursor];
		foreach (ref item; fp.dynarray.slice(nsPtr.usingBindings)) {
			if (fp.string.slice(item.name) == name) {
				immutable viaItem = findTagInNamespace(state, item.targetNamespace, name);
				if (viaItem != creek.types.invalidType) return viaItem;
			}
		}
		foreach (nsIdx; fp.dynarray.slice(nsPtr.usedNamespaces)) {
			immutable viaDir = findTagInNamespace(state, nsIdx, name);
			if (viaDir != creek.types.invalidType) return viaDir;
		}
		cursor = state.namespaces[cursor].parentIndex;
	}
	return creek.types.invalidType;
}


// --- Creek linkage & C++ attributes + pure-DOIR ABI mangling -----------------

// bounded: `creek.emit_state.maxEmitDepth`, scanning declaration specifier attribute lists
/// Scans direct `attribute_specifier` children of `node` (and any nested `declaration_specifiers`) for `creek::*` linkage, class, method, and specialization attributes.
///
/// Params:
///   state = Emitter state.
///   node = CST entity (`function_definition`, `declaration`, `standalone_type_definition`, `struct_or_union_*`, etc.).
///   info = Output `DeclAttrInfo` receiving extracted attributes.
///   depth = Recursion depth counter.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// DeclAttrInfo info;
/// scope(exit) freeDeclAttrInfo(info);
/// extractDeclAttrs(state, ecrs.registry.invalidEntity, info);
/// assert(!info.isCxxClass);
/// ---
void extractDeclAttrs(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node, ref DeclAttrInfo info, size_t depth = 0) @trusted {
	if (node == ecrs.registry.invalidEntity || depth >= creek.emit_state.maxEmitDepth) return;
	const rules = &state.grammar.rules;
	foreach (child; parse.cst.childrenOf(*state.store, node)) {
		immutable rule = parse.cst.syntaxNodeOf(*state.store, child).ruleId;
		if (rule == rules.attributeSpecifier) {
			parseAttrSpecifierText(creek.emit_types.cstTrimmedText(state, child), info);
		} else if (rule != rules.blockExpression && rule != rules.memberDeclaration && rule != rules.declarator
			&& rule != rules.initDeclarator && rule != rules.initializer && rule != rules.parameterTypeList
			&& rule != rules.structOrUnionSpecifier && rule != rules.structOrUnionDefinition
			&& rule != rules.enumSpecifier && rule != rules.enumDefinition && rule != rules.enumerator) {
			extractDeclAttrs(state, child, info, depth + 1);
		}
	}
}

/// Validates `[[creek::method(TYPE)]]` on function `fnType`, resolving `TYPE` and verifying its first runtime parameter is `TYPE *` (or `const`/`volatile` `TYPE *`).
///
/// Params:
///   state = Emitter state.
///   fnType = Resolved `TypeKind.function_` type id.
///   targetTypeName = Argument text from `[[creek::method(TYPE)]]`.
///   recordIdOut = Receives the owning `TypeKind.record` type id.
///   selfQualsOut = Receives pointee `const`/`volatile` qualifiers from the first runtime parameter.
///
/// Returns: True if valid, or false after reporting a diagnostic on `state`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.types.TypeId rec = creek.types.invalidType;
/// creek.types.PointerQualifiers quals = creek.types.PointerQualifiers.none;
/// assert(!validateMethodAttr(state, creek.types.invalidType, "", rec, quals));
/// ---
bool validateMethodAttr(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(char)[] targetTypeName, ref creek.types.TypeId recordIdOut, ref creek.types.PointerQualifiers selfQualsOut) {
	recordIdOut = creek.types.invalidType;
	selfQualsOut = creek.types.PointerQualifiers.none;
	if (fnType == creek.types.invalidType || targetTypeName.length == 0)
		return creek.emit_state.failEmit(state, "`[[creek::method(TYPE)]]` requires a valid record type name");
	creek.types.TypeId targetRecord = creek.emit_state.lookupTypedef(state, targetTypeName);
	if (targetRecord == creek.types.invalidType)
		targetRecord = creek.emit_state.lookupTag(state, targetTypeName);
	if (targetRecord == creek.types.invalidType || creek.types.typeOf(*state.types, targetRecord).kind != creek.types.TypeKind.record)
		return creek.emit_state.failEmit(state, "`[[creek::method(TYPE)]]` target must be a `struct` or `union` type");

	const fnInfo = creek.types.typeOf(*state.types, fnType);
	if (fnInfo.kind != creek.types.TypeKind.function_)
		return creek.emit_state.failEmit(state, "`[[creek::method(TYPE)]]` can only be applied to a function");

	creek.types.TypeId firstRuntimeParam = creek.types.invalidType;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages)
			? fnInfo.paramStages[index]
			: creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.runtime_) {
			firstRuntimeParam = fnInfo.parameters[index];
			break;
		}
	}
	if (firstRuntimeParam == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "`[[creek::method(TYPE)]]` requires a first runtime parameter of type `TYPE *`");
	const paramInfo = creek.types.typeOf(*state.types, firstRuntimeParam);
	if (paramInfo.kind != creek.types.TypeKind.pointer || paramInfo.inner != targetRecord)
		return creek.emit_state.failEmit(state, "`[[creek::method(TYPE)]]` first runtime parameter must have type `TYPE *`");

	recordIdOut = targetRecord;
	selfQualsOut = paramInfo.pointerQuals;
	return true;
}

/// Emits pure-DOIR `machine.cxx_mangle.*` comptime calls and `std.functions.set_symbol_name` to assign the target C++ ABI symbol name (or custom `[[creek::link_name]]` override) to `targetDoirRef`.
///
/// Params:
///   state = Emitter state.
///   targetDoirRef = Interned DOIR reference name of the function or static slot.
///   targetDoirType = Interned DOIR type name of `targetDoirRef`.
///   cName = Unqualified C/Creek source identifier.
///   entityType = Canonical C/Creek function or variable `TypeId`.
///   ownerNs = Owning Creek namespace index (`0` = global root).
///   methodRecord = Owning record `TypeId` when `[[creek::method(TYPE)]]`, else `invalidType`.
///   selfQuals = Receiver CV qualifiers copied from `self` for member functions.
///   attrs = Extracted `DeclAttrInfo` (`link_name`, `unmangled`).
///   kind = `MangleEntityKind.function_` or `MangleEntityKind.variable_`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// DeclAttrInfo attrs;
/// assert(applyCxxSymbolMangling(state, doir.core.strings.unnamed, doir.core.strings.unnamed, "", creek.types.invalidType, 0, creek.types.invalidType, creek.types.PointerQualifiers.none, attrs, MangleEntityKind.function_));
/// ---
bool applyCxxSymbolMangling(ref creek.emit_state.EmitState state, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, const(char)[] cName, creek.types.TypeId entityType, size_t ownerNs, creek.types.TypeId methodRecord, creek.types.PointerQualifiers selfQuals, ref const DeclAttrInfo attrs, MangleEntityKind kind) @trusted {
	if (targetDoirRef == doir.core.strings.unnamed || cName.length == 0 || entityType == creek.types.invalidType)
		return true;
	if (attrs.hasLinkName && fp.string.size(attrs.linkName) > 0)
		return emitLiteralSymbolRename(state, targetDoirRef, targetDoirType, fp.string.slice(attrs.linkName));
	if (attrs.isUnmangled)
		return emitLiteralSymbolRename(state, targetDoirRef, targetDoirType, cName);
	if (ownerNs == 0 && methodRecord == creek.types.invalidType)
		return true;

	auto block = state.rootBlock;
	immutable emptyStr = emitBpConst(state, block, "");
	immutable nsEnc = emitNamespaceEncoding(state, block, methodRecord != creek.types.invalidType ? creek.types.typeOf(*state.types, methodRecord).ownerNamespace : ownerNs, emptyStr);
	if (nsEnc == doir.core.strings.refused) return false;

	doir.core.strings.StringId rawMangled = doir.core.strings.refused;
	if (kind == MangleEntityKind.variable_) {
		immutable varNameStr = emitBpConst(state, block, cName);
		immutable varLen = emitU64Const(state, block, cast(ulong) cName.length);
		immutable varTypeEnc = emitMangleType(state, block, entityType, nsEnc, null, null);
		if (varTypeEnc == doir.core.strings.refused) return false;
		immutable doir.core.strings.StringId[4] varArgs = [nsEnc, varNameStr, varLen, varTypeEnc];
		rawMangled = emitMangleCall(state, block, "machine.cxx_mangle.mangle_variable", varArgs[]);
	} else {
		rawMangled = emitMangledFunctionName(state, block, cName, entityType, ownerNs, nsEnc, methodRecord, selfQuals, emptyStr, null, null, doir.core.strings.unnamed, false);
	}
	if (rawMangled == doir.core.strings.refused) return false;
	return applyRetypedSymbolName(state, block, targetDoirRef, targetDoirType, rawMangled);
}

/// Emits exported `std.functions.bind_arguments` specializations and C++ ABI mangled symbol names for every `[[creek::export_specialization(...)]]` / `[[creek::instantiate(...)]]` clause on a leading-`comptime` function.
///
/// Params:
///   state = Emitter state.
///   fnDoirRef = Interned DOIR reference name of the parameterized function.
///   cName = Unqualified Creek function name.
///   fnType = Parameterized `TypeKind.function_` type id.
///   ownerNs = Owning Creek namespace index.
///   methodRecord = Owning record `TypeId` when `[[creek::method(TYPE)]]`, else `invalidType`.
///   selfQuals = Receiver CV qualifiers for member functions.
///   attrs = Extracted `DeclAttrInfo` containing `specializationClauses`.
///
/// Returns: True on success, or false on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// DeclAttrInfo attrs;
/// assert(emitSpecializationExports(state, doir.core.strings.unnamed, "", creek.types.invalidType, 0, creek.types.invalidType, creek.types.PointerQualifiers.none, attrs));
/// ---
bool emitSpecializationExports(ref creek.emit_state.EmitState state, doir.core.strings.StringId fnDoirRef, const(char)[] cName, creek.types.TypeId fnType, size_t ownerNs, creek.types.TypeId methodRecord, creek.types.PointerQualifiers selfQuals, ref const DeclAttrInfo attrs) @trusted {
	if (fp.dynarray.size(attrs.specializationClauses) == 0 || fnDoirRef == doir.core.strings.unnamed || fnType == creek.types.invalidType)
		return true;
	foreach (ref clause; fp.dynarray.slice(attrs.specializationClauses)) {
		if (!emitOneSpecializationExport(state, fnDoirRef, cName, fnType, ownerNs, methodRecord, selfQuals, fp.string.slice(clause)))
			return false;
	}
	return true;
}


// --- general Creek UFCS (`x.f(args...)` / `p->f(args...)`) -------------------

// bounded: `creek.emit_state.maxEmitDepth`, Creek UFCS member-call lowering (`CK-UFCS`)
/// Attempts to lower a member-call pair `receiver.member(callArgs)` or `receiver->member(callArgs)` via Creek UFCS when `receiver` has no real struct/union field named `member`.
///
/// Params:
///   state = Emitter state.
///   receiver = Already-emitted receiver `EmittedValue`.
///   memberSuffix = `.ident` or `->ident` `postfix_suffix` CST entity.
///   callSuffix = `(...)` `postfix_suffix` CST entity.
///   isArrow = `MemberAccessKind.arrow` for `->`, `MemberAccessKind.dot` for `.`.
///   depth = Recursion depth counter.
///   resultOut = Receives the emitted call result when UFCS matched.
///
/// Returns: `UfcsOutcome.matched` on UFCS emission, `UfcsOutcome.notApplicable` if a real field or non-Creek dialect applies, or `UfcsOutcome.failed` on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue recv;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitUfcsCall(state, recv, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, MemberAccessKind.dot, 0, result) == UfcsOutcome.notApplicable);
/// ---
UfcsOutcome tryEmitUfcsCall(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, ecrs.registry.EntityId memberSuffix, ecrs.registry.EntityId callSuffix, MemberAccessKind isArrow, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	resultOut = creek.emit_state.EmittedValue.init;
	if (memberSuffix == ecrs.registry.invalidEntity || callSuffix == ecrs.registry.invalidEntity || state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek)
		return UfcsOutcome.notApplicable;

	immutable identNode = creek.emit_types.findDirectChild(state, memberSuffix, state.grammar.rules.identifier);
	const memberName = creek.emit_types.extractIdentifierText(state, identNode);
	if (memberName.length == 0) return UfcsOutcome.notApplicable;
	if (receiverHasRealField(state, receiver.typeId, isArrow == MemberAccessKind.arrow, memberName))
		return UfcsOutcome.notApplicable;

	auto fnSym = resolveUfcsFunction(state, receiver.typeId, isArrow == MemberAccessKind.arrow, memberName);
	if (fnSym is null) return state.failed ? UfcsOutcome.failed : UfcsOutcome.notApplicable;
	if (!creek.emit_state.materializeExternSymbol(state, *fnSym)) return UfcsOutcome.failed;

	immutable fnTypeId = fnSym.typeId;
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	if (fnInfo.kind != creek.types.TypeKind.function_) return UfcsOutcome.notApplicable;

	creek.emit_state.EmittedValue firstArg;
	if (!prepareUfcsReceiverArg(state, receiver, fnTypeId, isArrow == MemberAccessKind.arrow, firstArg))
		return UfcsOutcome.failed;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extraNodes;
	scope(exit) fp.dynarray.free(extraNodes);
	collectArgNodes(state, callSuffix, extraNodes, 0);

	const calleeText = fp.string.slice(fnSym.doirName);
	immutable calleeId = doir.core.strings.intern(*state.strings, calleeText);

	if (creek.types.isParameterizedFunction(*state.types, fnTypeId))
		resultOut = emitParameterizedUfcsCall(state, calleeId, fnTypeId, firstArg, fp.dynarray.slice(extraNodes), depth + 1);
	else
		resultOut = emitPlainUfcsCall(state, calleeId, fnTypeId, firstArg, fp.dynarray.slice(extraNodes), depth + 1);
	return resultOut.valid ? UfcsOutcome.matched : UfcsOutcome.failed;
}

/// Member access operator category (`dot` vs `arrow`) for `tryEmitUfcsCall` and `tryInferUfcsCallType`.
enum MemberAccessKind : ubyte {
	dot, /// Value member operator `.`.
	arrow, /// Pointer member operator `->`.
}

/// Result status returned by `tryEmitUfcsCall`.
enum UfcsOutcome : ubyte {
	notApplicable, /// Real field exists or no UFCS candidate found; caller falls back to normal member access.
	matched, /// UFCS call was lowered into `resultOut`.
	failed, /// UFCS matched but lowering hit a semantic or allocation error.
}

/// Infers the return `TypeId` of a Creek UFCS member call `receiver.member(callArgs)` or `receiver->member(callArgs)` for `auto` and expression type inference.
///
/// Params:
///   state = Emitter state.
///   receiverType = Inferred type of the receiver expression.
///   memberSuffix = `.ident` or `->ident` `postfix_suffix` CST entity.
///   callSuffix = `(...)` `postfix_suffix` CST entity.
///   accessKind = `MemberAccessKind.dot` or `MemberAccessKind.arrow`.
///   depth = Recursion depth counter.
///
/// Returns: Inferred UFCS return `TypeId`, or `creek.types.invalidType` if not a UFCS call.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(tryInferUfcsCallType(state, creek.types.invalidType, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, MemberAccessKind.dot) == creek.types.invalidType);
/// ---
creek.types.TypeId tryInferUfcsCallType(ref creek.emit_state.EmitState state, creek.types.TypeId receiverType, ecrs.registry.EntityId memberSuffix, ecrs.registry.EntityId callSuffix, MemberAccessKind accessKind, size_t depth = 0) @trusted {
	if (receiverType == creek.types.invalidType || memberSuffix == ecrs.registry.invalidEntity || callSuffix == ecrs.registry.invalidEntity || state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek)
		return creek.types.invalidType;
	immutable identNode = creek.emit_types.findDirectChild(state, memberSuffix, state.grammar.rules.identifier);
	const memberName = creek.emit_types.extractIdentifierText(state, identNode);
	if (memberName.length == 0 || receiverHasRealField(state, receiverType, accessKind == MemberAccessKind.arrow, memberName))
		return creek.types.invalidType;
	const fnSym = resolveUfcsFunction(state, receiverType, accessKind == MemberAccessKind.arrow, memberName);
	if (fnSym is null || creek.types.typeOf(*state.types, fnSym.typeId).kind != creek.types.TypeKind.function_)
		return creek.types.invalidType;
	if (!creek.types.isParameterizedFunction(*state.types, fnSym.typeId))
		return creek.types.typeOf(*state.types, fnSym.typeId).inner;
	return inferParameterizedUfcsReturn(state, fnSym.typeId, receiverType, accessKind == MemberAccessKind.arrow, callSuffix, depth + 1);
}


// --- internal helpers: namespace tree & path resolution ----------------------

private bool isUsingNamespaceForm(const(char)[] raw) @safe {
	if (!fp.string.startsWith(raw, "using") && !fp.string.startsWith(raw, "_Using")) return false;
	size_t cursor = fp.string.startsWith(raw, "_Using") ? 6 : 5;
	while (cursor < raw.length && (raw[cursor] == ' ' || raw[cursor] == '\t' || raw[cursor] == '\n' || raw[cursor] == '\r'))
		++cursor;
	return fp.string.startsWith(raw[cursor .. $], "namespace") || fp.string.startsWith(raw[cursor .. $], "_Namespace");
}

private size_t openNamespaceChain(ref creek.emit_state.EmitState state, const(char)[] pathText) @trusted {
	size_t cursor = state.currentNamespace;
	size_t pos = 0;
	if (fp.string.startsWith(pathText, "::")) {
		cursor = 0;
		pos = 2;
	}
	while (pos < pathText.length) {
		size_t colonPos = pos;
		while (colonPos + 1 < pathText.length && !(pathText[colonPos] == ':' && pathText[colonPos + 1] == ':'))
			++colonPos;
		immutable end = (colonPos + 1 < pathText.length && pathText[colonPos] == ':' && pathText[colonPos + 1] == ':') ? colonPos : pathText.length;
		const segment = pathText[pos .. end];
		if (segment.length == 0) {
			cast(void) creek.emit_state.failEmit(state, "empty segment in `namespace` path");
			return fp.pointer.notFound;
		}
		cursor = getOrCreateNamespace(state, cursor, segment);
		if (cursor == fp.pointer.notFound) return fp.pointer.notFound;
		pos = end < pathText.length ? end + 2 : pathText.length;
	}
	return cursor;
}

private size_t getOrCreateNamespace(ref creek.emit_state.EmitState state, size_t parentIdx, const(char)[] segment) @trusted {
	foreach (index, ref entry; fp.dynarray.slice(state.namespaces)) {
		if (index != 0 && entry.parentIndex == parentIdx && fp.string.slice(entry.name) == segment)
			return index;
	}
	creek.emit_state.NamespaceEntry created;
	created.parentIndex = parentIdx;
	const nameCopy = fp.string.clone(segment);
	if (nameCopy.isNull) {
		cast(void) creek.emit_state.failEmit(state, "out of memory creating namespace");
		return fp.pointer.notFound;
	}
	created.name = cast(fp.string.String) nameCopy.get;
	fp.string.String doirSeg = sanitizeDoirNsSegment(segment);
	scope(exit) fp.string.free(doirSeg);

	if (parentIdx == 0) {
		const fullCopy = fp.string.clone(segment);
		const doirCopy = fp.string.clone(fp.string.slice(doirSeg));
		if (fullCopy.isNull || doirCopy.isNull) {
			fp.string.free(created.name);
			if (!fullCopy.isNull) { auto owned = cast(fp.string.String) fullCopy.get; fp.string.free(owned); }
			if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
			return fp.pointer.notFound;
		}
		created.fullPath = cast(fp.string.String) fullCopy.get;
		created.doirPath = cast(fp.string.String) doirCopy.get;
	} else {
		const fullJoined = fp.string.joined(fp.string.slice(state.namespaces[parentIdx].fullPath), "::", segment);
		const doirJoined = fp.string.joined(fp.string.slice(state.namespaces[parentIdx].doirPath), ".", fp.string.slice(doirSeg));
		if (fullJoined.isNull || doirJoined.isNull) {
			fp.string.free(created.name);
			if (!fullJoined.isNull) { auto owned = cast(fp.string.String) fullJoined.get; fp.string.free(owned); }
			if (!doirJoined.isNull) { auto owned = cast(fp.string.String) doirJoined.get; fp.string.free(owned); }
			return fp.pointer.notFound;
		}
		created.fullPath = cast(fp.string.String) fullJoined.get;
		created.doirPath = cast(fp.string.String) doirJoined.get;
	}

	auto parentBlock = parentIdx == 0
		? state.rootBlock
		: doir.core.builders.BlockBuilder(state.store, state.namespaces[parentIdx].doirBlock);
	immutable segId = doir.core.strings.intern(*state.strings, fp.string.slice(doirSeg));
	auto nsBlock = doir.core.builders.pushNamespace(parentBlock, segId);
	if (nsBlock.block == ecrs.registry.invalidEntity
		|| !doir.core.builders.addFlags(*state.store, nsBlock.block, doir.core.components.ast.Flags.Export)) {
		fp.string.free(created.name);
		fp.string.free(created.fullPath);
		fp.string.free(created.doirPath);
		cast(void) creek.emit_state.failEmit(state, "out of memory creating DOIR namespace block");
		return fp.pointer.notFound;
	}
	created.doirBlock = nsBlock.block;
	immutable newIdx = fp.dynarray.size(state.namespaces);
	if (!fp.dynarray.pushBack(state.namespaces, created)) {
		fp.string.free(created.name);
		fp.string.free(created.fullPath);
		fp.string.free(created.doirPath);
		return fp.pointer.notFound;
	}
	return newIdx;
}

private fp.string.String sanitizeDoirNsSegment(const(char)[] segment) {
	immutable reserved = segment == "type" || segment == "void" || segment == "namespace" || segment == "block"
		|| segment == "alias" || segment == "export" || segment == "pack" || segment == "deduced"
		|| segment == "std" || segment == "compiler" || segment == "creek" || segment == "machine";
	if (!reserved) {
		const copy = fp.string.clone(segment);
		return copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get;
	}
	const prefixed = fp.string.joined("_cns_", segment);
	return prefixed.isNull ? fp.string.String.init : cast(fp.string.String) prefixed.get;
}

private size_t resolveNamespacePath(ref const creek.emit_state.EmitState state, const(char)[] pathText) {
	if (pathText.length == 0) return fp.pointer.notFound;
	bool rooted = false;
	size_t pos = 0;
	if (fp.string.startsWith(pathText, "::")) {
		rooted = true;
		pos = 2;
	}
	size_t colonPos = pos;
	while (colonPos + 1 < pathText.length && !(pathText[colonPos] == ':' && pathText[colonPos + 1] == ':'))
		++colonPos;
	immutable firstEnd = (colonPos + 1 < pathText.length && pathText[colonPos] == ':' && pathText[colonPos + 1] == ':') ? colonPos : pathText.length;
	const firstSeg = pathText[pos .. firstEnd];
	if (firstSeg.length == 0) return fp.pointer.notFound;

	size_t cursor = rooted ? findChildNamespace(state, 0, firstSeg) : resolveFirstNamespaceSegment(state, firstSeg);
	if (cursor == fp.pointer.notFound) return fp.pointer.notFound;

	pos = firstEnd < pathText.length ? firstEnd + 2 : pathText.length;
	while (pos < pathText.length) {
		size_t nextSep = pos;
		while (nextSep + 1 < pathText.length && !(pathText[nextSep] == ':' && pathText[nextSep + 1] == ':'))
			++nextSep;
		immutable end = (nextSep + 1 < pathText.length && pathText[nextSep] == ':' && pathText[nextSep + 1] == ':') ? nextSep : pathText.length;
		const segment = pathText[pos .. end];
		cursor = findChildNamespace(state, cursor, segment);
		if (cursor == fp.pointer.notFound) return fp.pointer.notFound;
		pos = end < pathText.length ? end + 2 : pathText.length;
	}
	return cursor;
}

private size_t resolveNamespacePathOrPassthrough(ref creek.emit_state.EmitState state, const(char)[] pathText) {
	if (pathText.length == 0) return fp.pointer.notFound;
	bool rooted = false;
	size_t pos = 0;
	if (fp.string.startsWith(pathText, "::")) { rooted = true; pos = 2; }
	size_t colonPos = pos;
	while (colonPos + 1 < pathText.length && !(pathText[colonPos] == ':' && pathText[colonPos + 1] == ':')) ++colonPos;
	immutable firstEnd = (colonPos + 1 < pathText.length && pathText[colonPos] == ':' && pathText[colonPos + 1] == ':') ? colonPos : pathText.length;
	const firstSeg = pathText[pos .. firstEnd];
	if (firstSeg.length == 0) return fp.pointer.notFound;

	size_t cursor = rooted ? findChildNamespace(state, 0, firstSeg) : resolveFirstNamespaceSegment(state, firstSeg);
	if (cursor == fp.pointer.notFound) return fp.pointer.notFound;

	pos = firstEnd < pathText.length ? firstEnd + 2 : pathText.length;
	while (pos < pathText.length) {
		size_t nextSep = pos;
		while (nextSep + 1 < pathText.length && !(pathText[nextSep] == ':' && pathText[nextSep + 1] == ':')) ++nextSep;
		immutable end = (nextSep + 1 < pathText.length && pathText[nextSep] == ':' && pathText[nextSep + 1] == ':') ? nextSep : pathText.length;
		const segment = pathText[pos .. end];
		if (state.namespaces[cursor].isDoirPassthrough) {
			cursor = getOrCreatePassthroughChild(state, cursor, segment);
		} else {
			cursor = findChildNamespace(state, cursor, segment);
		}
		if (cursor == fp.pointer.notFound) return fp.pointer.notFound;
		pos = end < pathText.length ? end + 2 : pathText.length;
	}
	return cursor;
}

private size_t getOrCreatePassthroughChild(ref creek.emit_state.EmitState state, size_t parentIdx, const(char)[] segment) {
	immutable existing = findChildNamespace(state, parentIdx, segment);
	if (existing != fp.pointer.notFound) return existing;
	creek.emit_state.NamespaceEntry created;
	created.parentIndex = parentIdx;
	created.isDoirPassthrough = true;
	const nameCopy = fp.string.clone(segment);
	const parentDoir = fp.string.slice(state.namespaces[parentIdx].doirPath);
	const doirJoined = parentDoir.length == 0 ? fp.string.clone(segment) : fp.string.joined(parentDoir, ".", segment);
	const fullJoined = fp.string.joined(fp.string.slice(state.namespaces[parentIdx].fullPath), "::", segment);
	if (nameCopy.isNull || doirJoined.isNull || fullJoined.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirJoined.isNull) { auto owned = cast(fp.string.String) doirJoined.get; fp.string.free(owned); }
		if (!fullJoined.isNull) { auto owned = cast(fp.string.String) fullJoined.get; fp.string.free(owned); }
		return fp.pointer.notFound;
	}
	created.name = cast(fp.string.String) nameCopy.get;
	created.doirPath = cast(fp.string.String) doirJoined.get;
	created.fullPath = cast(fp.string.String) fullJoined.get;
	immutable newIdx = fp.dynarray.size(state.namespaces);
	if (!fp.dynarray.pushBack(state.namespaces, created)) {
		fp.string.free(created.name);
		fp.string.free(created.doirPath);
		fp.string.free(created.fullPath);
		return fp.pointer.notFound;
	}
	return newIdx;
}

private bool resolveQualifiedDoirPassthrough(ref const creek.emit_state.EmitState state, const(char)[] pathText, ref fp.string.String doirDotOut) {
	bool rooted = false;
	size_t pos = 0;
	if (fp.string.startsWith(pathText, "::")) { rooted = true; pos = 2; }
	size_t colonPos = pos;
	while (colonPos + 1 < pathText.length && !(pathText[colonPos] == ':' && pathText[colonPos + 1] == ':')) ++colonPos;
	if (colonPos + 1 >= pathText.length) return false;
	const firstSeg = pathText[pos .. colonPos];
	size_t cursor = rooted ? findChildNamespace(state, 0, firstSeg) : resolveFirstNamespaceSegment(state, firstSeg);
	if (cursor == fp.pointer.notFound) return false;

	pos = colonPos + 2;
	while (pos < pathText.length && !state.namespaces[cursor].isDoirPassthrough) {
		size_t nextSep = pos;
		while (nextSep + 1 < pathText.length && !(pathText[nextSep] == ':' && pathText[nextSep + 1] == ':')) ++nextSep;
		if (nextSep + 1 >= pathText.length) return false;
		cursor = findChildNamespace(state, cursor, pathText[pos .. nextSep]);
		if (cursor == fp.pointer.notFound) return false;
		pos = nextSep + 2;
	}
	if (!state.namespaces[cursor].isDoirPassthrough || pos >= pathText.length) return false;

	const baseDoir = fp.string.slice(state.namespaces[cursor].doirPath);
	if (baseDoir.length > 0 && !fp.string.concatenate(doirDotOut, baseDoir)) return false;
	while (pos < pathText.length) {
		size_t nextSep = pos;
		while (nextSep + 1 < pathText.length && !(pathText[nextSep] == ':' && pathText[nextSep + 1] == ':')) ++nextSep;
		immutable end = (nextSep + 1 < pathText.length && pathText[nextSep] == ':' && pathText[nextSep + 1] == ':') ? nextSep : pathText.length;
		if (fp.string.size(doirDotOut) > 0 && !fp.string.concatenate(doirDotOut, ".")) return false;
		if (!fp.string.concatenate(doirDotOut, pathText[pos .. end])) return false;
		pos = end < pathText.length ? end + 2 : pathText.length;
	}
	return fp.string.size(doirDotOut) > 0;
}

private bool joinDoirPassthroughLeaf(const(char)[] baseDoir, const(char)[] leaf, ref fp.string.String doirDotOut) {
	if (baseDoir.length == 0) {
		const copy = fp.string.clone(leaf);
		if (copy.isNull) return false;
		doirDotOut = cast(fp.string.String) copy.get;
		return true;
	}
	const joined = fp.string.joined(baseDoir, ".", leaf);
	if (joined.isNull) return false;
	doirDotOut = cast(fp.string.String) joined.get;
	return true;
}

private bool isKnownDoirTypePath(const(char)[] path) @safe {
	size_t lastDot = path.length;
	foreach (index, byteChar; path)
		if (byteChar == '.') lastDot = index;
	const leaf = lastDot < path.length ? path[lastDot + 1 .. $] : path;
	return leaf == "entity" || leaf == "level" || leaf == "c_string" || leaf == "byte_pointer"
		|| leaf == "pointer_sized" || leaf == "pointer_difference" || leaf == "pack"
		|| leaf == "location" || leaf == "library" || leaf == "label"
		|| leaf == "u1" || leaf == "u8" || leaf == "u16" || leaf == "u32" || leaf == "u64" || leaf == "u128"
		|| leaf == "i8" || leaf == "i16" || leaf == "i32" || leaf == "i64" || leaf == "i128"
		|| leaf == "f32" || leaf == "f64" || leaf == "f80";
}

private size_t resolveFirstNamespaceSegment(ref const creek.emit_state.EmitState state, const(char)[] segment) {
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		const frame = &fp.dynarray.slice(state.scopes)[index - 1];
		foreach (ref item; fp.dynarray.slice(frame.nsAliases))
			if (fp.string.slice(item.aliasName) == segment) return item.targetNamespace;
	}
	size_t nsCursor = state.currentNamespace;
	while (nsCursor < fp.dynarray.size(state.namespaces)) {
		const nsPtr = &fp.dynarray.slice(state.namespaces)[nsCursor];
		foreach (ref item; fp.dynarray.slice(nsPtr.aliases))
			if (fp.string.slice(item.aliasName) == segment) return item.targetNamespace;
		immutable direct = findChildNamespace(state, nsCursor, segment);
		if (direct != fp.pointer.notFound) return direct;
		if (nsCursor == 0) break;
		nsCursor = nsPtr.parentIndex;
	}
	return fp.pointer.notFound;
}

private size_t findChildNamespace(ref const creek.emit_state.EmitState state, size_t parentIdx, const(char)[] segment) {
	foreach (index, ref entry; fp.dynarray.slice(state.namespaces)) {
		if (index != 0 && entry.parentIndex == parentIdx && fp.string.slice(entry.name) == segment)
			return index;
	}
	return fp.pointer.notFound;
}

private bool splitQualifiedTail(const(char)[] pathText, ref const(char)[] prefixOut, ref const(char)[] leafOut) @safe {
	size_t lastSep = fp.pointer.notFound;
	for (size_t index = 0; index + 1 < pathText.length; ++index) {
		if (pathText[index] == ':' && pathText[index + 1] == ':') {
			lastSep = index;
			++index;
		}
	}
	if (lastSep == fp.pointer.notFound) return false;
	prefixOut = pathText[0 .. lastSep];
	leafOut = pathText[lastSep + 2 .. $];
	return leafOut.length > 0;
}

private bool registerNamespaceAlias(ref creek.emit_state.EmitState state, const(char)[] aliasName, size_t targetNs) {
	const copy = fp.string.clone(aliasName);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory registering namespace alias");
	auto entry = creek.emit_state.NamespaceAlias(cast(fp.string.String) copy.get, targetNs);
	if (fp.dynarray.size(state.scopes) == 1 && state.currentNamespace != 0) {
		if (!fp.dynarray.pushBack(state.namespaces[state.currentNamespace].aliases, entry)) {
			fp.string.free(entry.aliasName);
			return creek.emit_state.failEmit(state, "out of memory storing namespace alias");
		}
		return true;
	}
	if (!fp.dynarray.pushBack(state.scopes[fp.dynarray.size(state.scopes) - 1].nsAliases, entry)) {
		fp.string.free(entry.aliasName);
		return creek.emit_state.failEmit(state, "out of memory storing local namespace alias");
	}
	return true;
}

private bool registerUsedNamespace(ref creek.emit_state.EmitState state, size_t targetNs) {
	if (fp.dynarray.size(state.scopes) == 1 && state.currentNamespace != 0)
		return fp.dynarray.pushBack(state.namespaces[state.currentNamespace].usedNamespaces, targetNs);
	return fp.dynarray.pushBack(state.scopes[fp.dynarray.size(state.scopes) - 1].usedNamespaces, targetNs);
}

private bool registerUsingBinding(ref creek.emit_state.EmitState state, const(char)[] leafName, size_t targetNs) {
	const copy = fp.string.clone(leafName);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory registering `using` binding");
	auto entry = creek.emit_state.UsingBinding(cast(fp.string.String) copy.get, targetNs);
	if (fp.dynarray.size(state.scopes) == 1 && state.currentNamespace != 0) {
		if (!fp.dynarray.pushBack(state.namespaces[state.currentNamespace].usingBindings, entry)) {
			fp.string.free(entry.name);
			return false;
		}
		return true;
	}
	if (!fp.dynarray.pushBack(state.scopes[fp.dynarray.size(state.scopes) - 1].usingBindings, entry)) {
		fp.string.free(entry.name);
		return false;
	}
	return true;
}

private bool namespaceDefinesName(ref creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	return findSymbolInNamespace(state, nsIdx, name) !is null
		|| findTypedefInNamespace(state, nsIdx, name) != creek.types.invalidType
		|| findTagInNamespace(state, nsIdx, name) != creek.types.invalidType;
}

private creek.emit_state.SymbolEntry* findSymbolInRootFrame(ref creek.emit_state.EmitState state, const(char)[] name) {
	if (fp.dynarray.size(state.scopes) == 0) return null;
	auto rootFrame = &state.scopes[0];
	foreach (index, ref item; fp.dynarray.slice(rootFrame.symbols))
		if (fp.string.slice(item.name) == name) return &rootFrame.symbols[index];
	return null;
}

private creek.types.TypeId findTypedefInRootFrame(ref const creek.emit_state.EmitState state, const(char)[] name) {
	if (fp.dynarray.size(state.scopes) == 0) return creek.types.invalidType;
	const rootFrame = &fp.dynarray.slice(state.scopes)[0];
	foreach (ref item; fp.dynarray.slice(rootFrame.typedefs))
		if (fp.string.slice(item.name) == name) return item.typeId;
	return creek.types.invalidType;
}

private creek.types.TypeId findTagInRootFrame(ref const creek.emit_state.EmitState state, const(char)[] name) {
	if (fp.dynarray.size(state.scopes) == 0) return creek.types.invalidType;
	const rootFrame = &fp.dynarray.slice(state.scopes)[0];
	foreach (ref item; fp.dynarray.slice(rootFrame.tags))
		if (fp.string.slice(item.name) == name) return item.typeId;
	return creek.types.invalidType;
}

private creek.emit_state.SymbolEntry* findSymbolInNamespace(ref creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	if (nsIdx == 0) return findSymbolInRootFrame(state, name);
	if (nsIdx >= fp.dynarray.size(state.namespaces)) return null;
	auto nsPtr = &state.namespaces[nsIdx];
	foreach (index, ref item; fp.dynarray.slice(nsPtr.symbols))
		if (fp.string.slice(item.name) == name) return &nsPtr.symbols[index];
	return null;
}

private creek.types.TypeId findTypedefInNamespace(ref const creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	if (nsIdx == 0) return findTypedefInRootFrame(state, name);
	if (nsIdx >= fp.dynarray.size(state.namespaces)) return creek.types.invalidType;
	const nsPtr = &fp.dynarray.slice(state.namespaces)[nsIdx];
	foreach (ref item; fp.dynarray.slice(nsPtr.typedefs))
		if (fp.string.slice(item.name) == name) return item.typeId;
	return creek.types.invalidType;
}

private creek.types.TypeId findTagInNamespace(ref const creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	if (nsIdx == 0) return findTagInRootFrame(state, name);
	if (nsIdx >= fp.dynarray.size(state.namespaces)) return creek.types.invalidType;
	const nsPtr = &fp.dynarray.slice(state.namespaces)[nsIdx];
	foreach (ref item; fp.dynarray.slice(nsPtr.tags))
		if (fp.string.slice(item.name) == name) return item.typeId;
	return creek.types.invalidType;
}

private creek.emit_state.SymbolEntry* searchUsedNamespaceSymbols(ref creek.emit_state.EmitState state, const(size_t)[] usedList, const(char)[] name) {
	creek.emit_state.SymbolEntry* found = null;
	foreach (nsIdx; usedList) {
		if (auto candidate = findSymbolInNamespace(state, nsIdx, name)) {
			if (candidate is found) continue;
			if (found !is null) {
				cast(void) creek.emit_state.failEmit(state, "ambiguous unqualified lookup across `using namespace` directives");
				return null;
			}
			found = candidate;
		}
	}
	return found;
}


// --- internal helpers: attribute parsing -------------------------------------

private void parseAttrSpecifierText(const(char)[] raw, ref DeclAttrInfo info) {
	if (raw.length < 4 || raw[0] != '[' || raw[1] != '[') return;
	const inner = trimAttrWhitespace(raw[2 .. $ - 2]);
	size_t cursor = 0;
	while (cursor < inner.length) {
		size_t itemEnd = cursor;
		int parenDepth = 0;
		bool inQuotes = false;
		while (itemEnd < inner.length) {
			immutable byteChar = inner[itemEnd];
			if (byteChar == '"' && (itemEnd == cursor || inner[itemEnd - 1] != '\\')) inQuotes = !inQuotes;
			else if (!inQuotes && byteChar == '(') ++parenDepth;
			else if (!inQuotes && byteChar == ')' && parenDepth > 0) --parenDepth;
			else if (!inQuotes && parenDepth == 0 && byteChar == ',') break;
			++itemEnd;
		}
		parseOneAttributeItem(trimAttrWhitespace(inner[cursor .. itemEnd]), info);
		cursor = itemEnd < inner.length ? itemEnd + 1 : inner.length;
	}
}

private void parseOneAttributeItem(const(char)[] item, ref DeclAttrInfo info) {
	if (item.length == 0) return;
	size_t openParen = fp.pointer.notFound;
	foreach (index, byteChar; item) {
		if (byteChar == '(') { openParen = index; break; }
	}
	const attrName = trimAttrWhitespace(openParen == fp.pointer.notFound ? item : item[0 .. openParen]);
	const(char)[] argText;
	if (openParen != fp.pointer.notFound && item[$ - 1] == ')')
		argText = trimAttrWhitespace(item[openParen + 1 .. $ - 1]);

	if (attrName == "creek::cxx_class") {
		info.isCxxClass = true;
	} else if (attrName == "creek::unmangled") {
		info.isUnmangled = true;
	} else if (attrName == "creek::method" && argText.length > 0) {
		fp.string.free(info.methodTypeName);
		const copy = fp.string.clone(argText);
		if (!copy.isNull) {
			info.methodTypeName = cast(fp.string.String) copy.get;
			info.hasMethod = true;
		}
	} else if (attrName == "creek::link_name" && argText.length >= 2 && argText[0] == '"' && argText[$ - 1] == '"') {
		fp.string.free(info.linkName);
		const copy = fp.string.clone(argText[1 .. $ - 1]);
		if (!copy.isNull) {
			info.linkName = cast(fp.string.String) copy.get;
			info.hasLinkName = true;
		}
	} else if ((attrName == "creek::export_specialization" || attrName == "creek::instantiate") && argText.length > 0) {
		const copy = fp.string.clone(argText);
		if (!copy.isNull) {
			if (!fp.dynarray.pushBack(info.specializationClauses, cast(fp.string.String) copy.get)) {
				auto owned = cast(fp.string.String) copy.get;
				fp.string.free(owned);
			}
		}
	}
}

private const(char)[] trimAttrWhitespace(const(char)[] text) @safe {
	size_t start = 0;
	while (start < text.length && (text[start] == ' ' || text[start] == '\t' || text[start] == '\n' || text[start] == '\r'))
		++start;
	size_t end = text.length;
	while (end > start && (text[end - 1] == ' ' || text[end - 1] == '\t' || text[end - 1] == '\n' || text[end - 1] == '\r'))
		--end;
	return text[start .. end];
}


// --- internal helpers: pure-DOIR `machine.cxx_mangle.*` emission -------------

private struct MangleSubTracker {
	fp.dynarray.DynamicArray!(creek.types.TypeId) seenTypes;
	fp.dynarray.DynamicArray!ulong itaniumIndices;
	fp.dynarray.DynamicArray!ulong msvcIndices;
	size_t nextItaniumSub = 0;
	size_t nextMsvcSub = 0;
}

private bool emitLiteralSymbolRename(ref creek.emit_state.EmitState state, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, const(char)[] symbolText) @trusted {
	immutable symConst = creek.emit_state.freshName(state, "_c_sym_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
	immutable symLit = doir.core.strings.intern(*state.strings, symbolText);
	if (doir.core.builders.pushConstant(state.rootBlock, symConst, cstrType, doir.core.components.ast.bytesConstant(symLit)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting custom symbol name");
	immutable doir.core.strings.StringId[2] renameArgs = [targetDoirRef, symConst];
	return doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, targetDoirType, doir.core.strings.intern(*state.strings, "std.functions.set_symbol_name"), renameArgs[]) != ecrs.registry.invalidEntity;
}

private bool applyRetypedSymbolName(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, doir.core.strings.StringId rawBpName) @trusted {
	immutable cstrName = creek.emit_state.freshName(state, "_cm_cstr_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
	immutable doir.core.strings.StringId[1] retypeArgs = [rawBpName];
	if (doir.core.builders.pushCall(block, cstrName, cstrType, doir.core.strings.intern(*state.strings, "compiler.retype_string"), retypeArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory retyping mangled symbol string");
	immutable doir.core.strings.StringId[2] renameArgs = [targetDoirRef, cstrName];
	if (doir.core.builders.pushCall(block, doir.core.strings.unnamed, targetDoirType, doir.core.strings.intern(*state.strings, "std.functions.set_symbol_name"), renameArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory applying mangled symbol name");
	return true;
}

private doir.core.strings.StringId emitBpConst(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, const(char)[] text) @trusted {
	immutable nameId = creek.emit_state.freshName(state, "_cm_s_");
	immutable bpType = doir.core.strings.intern(*state.strings, "compiler.byte_pointer");
	immutable litId = doir.core.strings.intern(*state.strings, text);
	if (doir.core.builders.pushConstant(block, nameId, bpType, doir.core.components.ast.bytesConstant(litId)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return nameId;
}

private doir.core.strings.StringId emitU64Const(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, ulong value) @trusted {
	immutable nameId = creek.emit_state.freshName(state, "_cm_u_");
	immutable u64Type = doir.core.strings.intern(*state.strings, "compiler.u64");
	if (doir.core.builders.pushConstant(block, nameId, u64Type, doir.core.components.ast.integerConstant(value)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return nameId;
}

private doir.core.strings.StringId emitMangleCall(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, const(char)[] callee, const(doir.core.strings.StringId)[] arguments) @trusted {
	immutable outName = creek.emit_state.freshName(state, "_cm_r_");
	immutable bpType = doir.core.strings.intern(*state.strings, "compiler.byte_pointer");
	if (doir.core.builders.pushCall(block, outName, bpType, doir.core.strings.intern(*state.strings, callee), arguments) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return outName;
}

private doir.core.strings.StringId emitNamespaceEncoding(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, size_t nsIdx, doir.core.strings.StringId emptyStr) @trusted {
	if (nsIdx == 0 || nsIdx >= fp.dynarray.size(state.namespaces)) return emptyStr;
	fp.dynarray.DynamicArray!size_t chain;
	scope(exit) fp.dynarray.free(chain);
	size_t cursor = nsIdx;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		if (!fp.dynarray.pushBack(chain, cursor)) return doir.core.strings.refused;
		cursor = state.namespaces[cursor].parentIndex;
	}
	doir.core.strings.StringId acc = emptyStr;
	for (size_t index = fp.dynarray.size(chain); index > 0; --index) {
		const segText = fp.string.slice(state.namespaces[chain[index - 1]].name);
		immutable segStr = emitBpConst(state, block, segText);
		immutable segLen = emitU64Const(state, block, cast(ulong) segText.length);
		immutable doir.core.strings.StringId[3] joinArgs = [acc, segStr, segLen];
		acc = emitMangleCall(state, block, "machine.cxx_mangle.ns_join", joinArgs[]);
		if (acc == doir.core.strings.refused) return doir.core.strings.refused;
	}
	return acc;
}

private size_t namespaceDepth(ref const creek.emit_state.EmitState state, size_t nsIdx) {
	size_t count = 0;
	size_t cursor = nsIdx;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		++count;
		cursor = state.namespaces[cursor].parentIndex;
	}
	return count;
}

private doir.core.strings.StringId emitMangledFunctionName(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, const(char)[] fnName, creek.types.TypeId fnType, size_t fnOwnerNs, doir.core.strings.StringId nsEnc, creek.types.TypeId methodRecord, creek.types.PointerQualifiers selfQuals, doir.core.strings.StringId emptyStr, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, doir.core.strings.StringId tmplArgsEnc, bool isTemplate) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnType);
	MangleSubTracker tracker;
	scope(exit) {
		fp.dynarray.free(tracker.seenTypes);
		fp.dynarray.free(tracker.itaniumIndices);
		fp.dynarray.free(tracker.msvcIndices);
	}
	immutable ownerNs = methodRecord != creek.types.invalidType
		? creek.types.typeOf(*state.types, methodRecord).ownerNamespace
		: fnOwnerNs;
	tracker.nextItaniumSub = namespaceDepth(state, ownerNs);
	if (methodRecord != creek.types.invalidType) ++tracker.nextItaniumSub;
	if (isTemplate) ++tracker.nextItaniumSub;

	immutable retEnc = emitMangleType(state, block, fnInfo.inner, nsEnc, tpNames, tpBindings);
	if (retEnc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable retIsTparam = isTemplate && creek.types.typeOf(*state.types, fnInfo.inner).kind == creek.types.TypeKind.typeParam;
	if (retIsTparam) {
		cast(void) fp.dynarray.pushBack(tracker.seenTypes, fnInfo.inner);
		cast(void) fp.dynarray.pushBack(tracker.itaniumIndices, cast(ulong) tracker.nextItaniumSub);
		cast(void) fp.dynarray.pushBack(tracker.msvcIndices, 99UL);
		++tracker.nextItaniumSub;
	}

	doir.core.strings.StringId paramsAcc = emptyStr;
	bool skippedMethodSelf = false;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		if (methodRecord != creek.types.invalidType && !skippedMethodSelf) {
			skippedMethodSelf = true;
			continue;
		}
		immutable pType = fnInfo.parameters[index];
		paramsAcc = appendMangledParam(state, block, paramsAcc, pType, nsEnc, tpNames, tpBindings, tracker);
		if (paramsAcc == doir.core.strings.refused) return doir.core.strings.refused;
	}

	const clsText = methodRecord != creek.types.invalidType ? fp.string.slice(creek.types.typeOf(*state.types, methodRecord).tagName) : "";
	immutable clsStr = emitBpConst(state, block, clsText);
	immutable clsLen = emitU64Const(state, block, cast(ulong) clsText.length);
	immutable fnStr = emitBpConst(state, block, fnName);
	immutable fnLen = emitU64Const(state, block, cast(ulong) fnName.length);
	immutable tmplStr = tmplArgsEnc != doir.core.strings.unnamed ? tmplArgsEnc : emptyStr;
	immutable qBits = emitU64Const(state, block, mangleQualBits(selfQuals));
	immutable isMem = emitU64Const(state, block, methodRecord != creek.types.invalidType ? 1UL : 0UL);
	immutable doir.core.strings.StringId[10] fnArgs = [nsEnc, clsStr, clsLen, fnStr, fnLen, tmplStr, retEnc, paramsAcc, qBits, isMem];
	return emitMangleCall(state, block, "machine.cxx_mangle.mangle_function", fnArgs[]);
}

private doir.core.strings.StringId appendMangledParam(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId paramsAcc, creek.types.TypeId paramType, doir.core.strings.StringId fnNsEnc, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref MangleSubTracker tracker) @trusted {
	immutable pKind = creek.types.typeOf(*state.types, paramType).kind;
	immutable isSubEligible = pKind == creek.types.TypeKind.pointer || pKind == creek.types.TypeKind.record || pKind == creek.types.TypeKind.typeParam;
	size_t matchIndex = fp.pointer.notFound;
	if (isSubEligible) {
		foreach (index, seen; fp.dynarray.slice(tracker.seenTypes)) {
			if (seen == paramType) { matchIndex = index; break; }
		}
	}
	immutable encoded = emitMangleType(state, block, paramType, fnNsEnc, tpNames, tpBindings);
	if (encoded == doir.core.strings.refused) return doir.core.strings.refused;
	if (matchIndex != fp.pointer.notFound) {
		immutable itIdx = emitU64Const(state, block, tracker.itaniumIndices[matchIndex]);
		immutable msIdx = emitU64Const(state, block, tracker.msvcIndices[matchIndex]);
		immutable repFlag = emitU64Const(state, block, 1UL);
		immutable doir.core.strings.StringId[5] appArgs = [paramsAcc, encoded, itIdx, msIdx, repFlag];
		return emitMangleCall(state, block, "machine.cxx_mangle.param_append", appArgs[]);
	}
	if (isSubEligible) {
		immutable newItIdx = advanceItaniumSubCount(state, paramType, tracker.nextItaniumSub);
		immutable concreteType = creek.types.substituteTypeParam(*state.types, paramType, tpNames, tpBindings);
		immutable cKind = creek.types.typeOf(*state.types, concreteType).kind;
		immutable msvcEligible = cKind == creek.types.TypeKind.pointer || cKind == creek.types.TypeKind.record;
		immutable ulong newMsIdx = msvcEligible ? cast(ulong) (tracker.nextMsvcSub++) : 99UL;
		cast(void) fp.dynarray.pushBack(tracker.seenTypes, paramType);
		cast(void) fp.dynarray.pushBack(tracker.itaniumIndices, cast(ulong) newItIdx);
		cast(void) fp.dynarray.pushBack(tracker.msvcIndices, newMsIdx);
		tracker.nextItaniumSub = newItIdx + 1;
	}
	immutable zConst = emitU64Const(state, block, 0UL);
	immutable doir.core.strings.StringId[5] appArgs = [paramsAcc, encoded, zConst, zConst, zConst];
	return emitMangleCall(state, block, "machine.cxx_mangle.param_append", appArgs[]);
}

private size_t advanceItaniumSubCount(ref const creek.emit_state.EmitState state, creek.types.TypeId typeId, size_t currentNext) {
	const info = creek.types.typeOf(*state.types, typeId);
	if (info.kind == creek.types.TypeKind.pointer) {
		size_t cursor = currentNext;
		const inner = creek.types.typeOf(*state.types, info.inner);
		if (inner.kind == creek.types.TypeKind.record) ++cursor;
		if (mangleQualBits(info.pointerQuals) != 0) ++cursor;
		return cursor;
	}
	return currentNext;
}

// bounded: `32`, recursively encoding C/C++ types via `machine.cxx_mangle.*`
private doir.core.strings.StringId emitMangleType(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId typeId, doir.core.strings.StringId fnNsEnc, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, size_t depth = 0) @trusted {
	if (typeId == creek.types.invalidType || depth >= 32) return doir.core.strings.refused;
	const info = creek.types.typeOf(*state.types, typeId);
	if (info.kind == creek.types.TypeKind.typeParam) {
		const tpName = fp.string.slice(info.tagName);
		size_t tpIndex = 0;
		creek.types.TypeId concrete = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
		foreach (index; 0 .. tpNames.length) {
			if (tpNames[index] == tpName) { tpIndex = index; concrete = tpBindings[index]; break; }
		}
		immutable concEnc = emitMangleType(state, block, concrete, fnNsEnc, null, null, depth + 1);
		immutable idxConst = emitU64Const(state, block, cast(ulong) tpIndex);
		immutable doir.core.strings.StringId[2] tpArgs = [idxConst, concEnc];
		return emitMangleCall(state, block, "machine.cxx_mangle.encode_tparam", tpArgs[]);
	}
	if (info.kind == creek.types.TypeKind.pointer) {
		immutable innerEnc = emitMangleType(state, block, info.inner, fnNsEnc, tpNames, tpBindings, depth + 1);
		immutable qConst = emitU64Const(state, block, mangleQualBits(info.pointerQuals));
		immutable doir.core.strings.StringId[2] ptrArgs = [innerEnc, qConst];
		return emitMangleCall(state, block, "machine.cxx_mangle.encode_ptr", ptrArgs[]);
	}
	if (info.kind == creek.types.TypeKind.record) {
		immutable emptyStr = emitBpConst(state, block, "");
		immutable recNsEnc = emitNamespaceEncoding(state, block, info.ownerNamespace, emptyStr);
		const tagText = fp.string.slice(info.tagName);
		immutable tagStr = emitBpConst(state, block, tagText);
		immutable tagLen = emitU64Const(state, block, cast(ulong) tagText.length);
		immutable clsFlag = emitU64Const(state, block, info.isCxxClass ? 1UL : 0UL);
		immutable doir.core.strings.StringId[5] recArgs = [fnNsEnc, recNsEnc, tagStr, tagLen, clsFlag];
		return emitMangleCall(state, block, "machine.cxx_mangle.encode_record", recArgs[]);
	}
	immutable primConst = emitU64Const(state, block, manglePrimCode(info.kind));
	immutable doir.core.strings.StringId[1] primArgs = [primConst];
	return emitMangleCall(state, block, "machine.cxx_mangle.encode_prim", primArgs[]);
}

private ulong mangleQualBits(creek.types.PointerQualifiers quals) @safe {
	ulong bits = 0;
	if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0) bits |= 1UL;
	if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0) bits |= 2UL;
	return bits;
}

private ulong manglePrimCode(creek.types.TypeKind kind) @safe {
	switch (kind) {
		case creek.types.TypeKind.void_: return 0;
		case creek.types.TypeKind.bool_: return 1;
		case creek.types.TypeKind.char_: return 2;
		case creek.types.TypeKind.schar: return 3;
		case creek.types.TypeKind.uchar: return 4;
		case creek.types.TypeKind.short_: return 5;
		case creek.types.TypeKind.ushort_: return 6;
		case creek.types.TypeKind.int_: return 7;
		case creek.types.TypeKind.uint_: return 8;
		case creek.types.TypeKind.long_: return 9;
		case creek.types.TypeKind.ulong_: return 10;
		case creek.types.TypeKind.llong: return 11;
		case creek.types.TypeKind.ullong: return 12;
		case creek.types.TypeKind.int128: return 13;
		case creek.types.TypeKind.uint128: return 14;
		case creek.types.TypeKind.float_: return 15;
		case creek.types.TypeKind.double_: return 16;
		case creek.types.TypeKind.ldouble: return 17;
		default: return 7;
	}
}


// --- internal helpers: specialization exports (`std.functions.bind_arguments`)

private bool bindSpecializationParam(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId nsEnc, creek.types.TypeId paramType, const(char)[] tpName, const(char)[] argText, ref fp.dynarray.DynamicArray!(const(char)[]) tpNames, ref fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) bindArgs, ref doir.core.strings.StringId tmplAcc) @trusted {
	if (creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_) {
		immutable concreteType = parseStandaloneTypeText(state, argText);
		if (concreteType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "invalid type in `[[creek::export_specialization(...)]]`");
		if (!fp.dynarray.pushBack(tpNames, tpName) || !fp.dynarray.pushBack(tpBindings, concreteType)) return false;
		immutable doirT = creek.types.ensureDoirType(*state.types, concreteType, state.typesBlock, *state.strings);
		if (doirT == doir.core.strings.refused || !fp.dynarray.pushBack(bindArgs, doirT)) return false;
		immutable encT = emitMangleType(state, block, concreteType, nsEnc, null, null);
		tmplAcc = emitConcatStrings(state, block, tmplAcc, encT);
		return tmplAcc != doir.core.strings.refused;
	}
	immutable parsedInt = parseSignedIntText(argText);
	if (!parsedInt.ok)
		return creek.emit_state.failEmit(state, "non-integer comptime argument in `[[creek::export_specialization(...)]]`");
	immutable pKind = creek.types.typeOf(*state.types, paramType).kind;
	const ctTypeName = creek.types.comptimeValueDoirName(pKind);
	immutable ctTypeId = doir.core.strings.intern(*state.strings, ctTypeName.length > 0 ? ctTypeName : "creek.types.ct_int");
	immutable constId = creek.emit_state.freshName(state, "_csp_v_");
	immutable isNeg = parsedInt.value < 0;
	immutable ulong mag = isNeg ? (0UL - cast(ulong) parsedInt.value) : cast(ulong) parsedInt.value;
	immutable astVal = isNeg ? doir.core.components.ast.negativeIntegerConstant(mag) : doir.core.components.ast.integerConstant(mag);
	if (doir.core.builders.pushConstant(block, constId, ctTypeId, astVal) == ecrs.registry.invalidEntity || !fp.dynarray.pushBack(bindArgs, constId))
		return false;
	immutable pCode = emitU64Const(state, block, manglePrimCode(pKind));
	immutable negU = emitU64Const(state, block, isNeg ? 1UL : 0UL);
	immutable magU = emitU64Const(state, block, mag);
	immutable doir.core.strings.StringId[3] nttpArgs = [pCode, negU, magU];
	immutable encNttp = emitMangleCall(state, block, "machine.cxx_mangle.encode_tmpl_int", nttpArgs[]);
	tmplAcc = emitConcatStrings(state, block, tmplAcc, encNttp);
	return tmplAcc != doir.core.strings.refused;
}

private bool emitOneSpecializationExport(ref creek.emit_state.EmitState state, doir.core.strings.StringId fnDoirRef, const(char)[] cName, creek.types.TypeId fnType, size_t ownerNs, creek.types.TypeId methodRecord, creek.types.PointerQualifiers selfQuals, const(char)[] argListText) @trusted {
	fp.dynarray.DynamicArray!(const(char)[]) rawArgs;
	scope(exit) fp.dynarray.free(rawArgs);
	splitTopLevelCommas(argListText, rawArgs);

	const fnInfo = creek.types.typeOf(*state.types, fnType);
	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	scope(exit) fp.dynarray.free(tpNames);
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	scope(exit) fp.dynarray.free(tpBindings);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) bindArgs;
	scope(exit) fp.dynarray.free(bindArgs);
	if (!fp.dynarray.pushBack(bindArgs, fnDoirRef)) return false;

	auto block = state.rootBlock;
	immutable emptyStr = emitBpConst(state, block, "");
	immutable nsEnc = emitNamespaceEncoding(state, block, ownerNs, emptyStr);
	doir.core.strings.StringId tmplAcc = emptyStr;
	size_t argCursor = 0;

	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.runtime_) break;
		if (argCursor >= fp.dynarray.size(rawArgs))
			return creek.emit_state.failEmit(state, "too few arguments in `[[creek::export_specialization(...)]]`");
		const tpName = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
		if (!bindSpecializationParam(state, block, nsEnc, fnInfo.parameters[index], tpName, rawArgs[argCursor++], tpNames, tpBindings, bindArgs, tmplAcc))
			return false;
	}

	immutable concreteFnType = buildConcreteSpecializedFnType(state, fnType, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
	immutable concreteFnDoir = creek.types.ensureDoirType(*state.types, concreteFnType, state.typesBlock, *state.strings);
	if (concreteFnDoir == doir.core.strings.refused) return false;
	immutable specName = creek.emit_state.freshName(state, "_c_spec_");
	immutable specEnt = doir.core.builders.pushCall(block, specName, concreteFnDoir, doir.core.strings.intern(*state.strings, "std.functions.bind_arguments"), fp.dynarray.slice(bindArgs));
	if (specEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, specEnt, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory emitting `std.functions.bind_arguments` specialization");

	immutable mangled = emitMangledFunctionName(state, block, cName, fnType, ownerNs, nsEnc, methodRecord, selfQuals, emptyStr, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), tmplAcc, true);
	if (mangled == doir.core.strings.refused) return false;
	return applyRetypedSymbolName(state, block, specName, concreteFnDoir, mangled);
}

private creek.types.TypeId buildConcreteSpecializedFnType(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings) {
	const fnInfo = creek.types.typeOf(*state.types, fnType);
	immutable retType = creek.types.substituteTypeParam(*state.types, fnInfo.inner, tpNames, tpBindings);
	fp.dynarray.DynamicArray!(creek.types.TypeId) rtParams;
	scope(exit) fp.dynarray.free(rtParams);
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		immutable concreteParam = creek.types.substituteTypeParam(*state.types, fnInfo.parameters[index], tpNames, tpBindings);
		cast(void) fp.dynarray.pushBack(rtParams, concreteParam);
	}
	return creek.types.makeFunction(*state.types, retType, fp.dynarray.slice(rtParams), fnInfo.variadic);
}

private doir.core.strings.StringId emitConcatStrings(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId left, doir.core.strings.StringId right) @trusted {
	immutable doir.core.strings.StringId[2] pair = [left, right];
	return emitMangleCall(state, block, "compiler.builder.string_concat", pair[]);
}

private void splitTopLevelCommas(const(char)[] text, ref fp.dynarray.DynamicArray!(const(char)[]) output) {
	size_t cursor = 0;
	while (cursor < text.length) {
		size_t end = cursor;
		int depth = 0;
		while (end < text.length) {
			if (text[end] == '(') ++depth;
			else if (text[end] == ')' && depth > 0) --depth;
			else if (depth == 0 && text[end] == ',') break;
			++end;
		}
		const part = trimAttrWhitespace(text[cursor .. end]);
		if (part.length > 0) cast(void) fp.dynarray.pushBack(output, part);
		cursor = end < text.length ? end + 1 : text.length;
	}
}

private creek.types.TypeId parseStandaloneTypeText(ref creek.emit_state.EmitState state, const(char)[] typeText) @trusted {
	static import creek.syntax.grammar;
	immutable savedRoot = state.cstRoot;
	auto parsed = creek.syntax.grammar.parseInto(*state.grammar, *state.store, typeText, creek.syntax.grammar.GrammarEntry.standaloneTypeName);
	if (!parsed.ok) return creek.types.invalidType;
	state.cstRoot = parsed.root;
	scope(exit) state.cstRoot = savedRoot;
	immutable tn = creek.emit_types.findDirectChild(state, parsed.root, state.grammar.rules.typeName);
	return creek.emit_types.resolveTypeName(state, tn, 0);
}

private struct ParsedSignedInt {
	long value = 0;
	bool ok = false;
}

private ParsedSignedInt parseSignedIntText(const(char)[] text) @safe {
	if (text.length == 0) return ParsedSignedInt.init;
	bool neg = false;
	size_t pos = 0;
	if (text[0] == '-') { neg = true; pos = 1; }
	else if (text[0] == '+') { pos = 1; }
	if (pos >= text.length) return ParsedSignedInt.init;
	ulong acc = 0;
	foreach (byteChar; text[pos .. $]) {
		if (byteChar < '0' || byteChar > '9') return ParsedSignedInt.init;
		acc = acc * 10 + cast(ulong) (byteChar - '0');
	}
	return ParsedSignedInt(neg ? -cast(long) acc : cast(long) acc, true);
}


// --- internal helpers: general UFCS ------------------------------------------

private bool receiverHasRealField(ref const creek.emit_state.EmitState state, creek.types.TypeId receiverType, bool isArrow, const(char)[] fieldName) {
	creek.types.TypeId recId = receiverType;
	if (isArrow) {
		if (creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.pointer) return false;
		recId = creek.types.typeOf(*state.types, recId).inner;
	}
	if (creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.record) return false;
	return creek.types.findField(*state.types, recId, fieldName) != fp.pointer.notFound;
}

private creek.emit_state.SymbolEntry* resolveUfcsFunction(ref creek.emit_state.EmitState state, creek.types.TypeId receiverType, bool isArrow, const(char)[] funcName) {
	auto direct = creek.emit_state.lookupSymbol(state, funcName);
	if (direct !is null && direct.kind == creek.emit_state.SymbolKind.functionDecl)
		return direct;
	creek.types.TypeId recId = receiverType;
	if (isArrow && creek.types.typeOf(*state.types, recId).kind == creek.types.TypeKind.pointer)
		recId = creek.types.typeOf(*state.types, recId).inner;
	else if (creek.types.typeOf(*state.types, recId).kind == creek.types.TypeKind.pointer)
		recId = creek.types.typeOf(*state.types, recId).inner;
	if (creek.types.typeOf(*state.types, recId).kind == creek.types.TypeKind.record) {
		immutable recNs = creek.types.typeOf(*state.types, recId).ownerNamespace;
		if (recNs != 0) {
			auto inOwner = findSymbolInNamespace(state, recNs, funcName);
			if (inOwner !is null && inOwner.kind == creek.emit_state.SymbolKind.functionDecl)
				return inOwner;
		}
	}
	return null;
}

private bool prepareUfcsReceiverArg(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, creek.types.TypeId fnTypeId, bool isArrow, ref creek.emit_state.EmittedValue argOut) {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	creek.types.TypeId firstParam = creek.types.invalidType;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.runtime_) { firstParam = fnInfo.parameters[index]; break; }
	}
	if (firstParam == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "UFCS target function takes no runtime parameters");

	if (isArrow) {
		argOut = creek.emit_expr.toRvalue(state, receiver);
		return argOut.valid;
	}
	immutable wantsPtr = creek.types.typeOf(*state.types, firstParam).kind == creek.types.TypeKind.pointer;
	immutable recvIsPtr = creek.types.typeOf(*state.types, receiver.typeId).kind == creek.types.TypeKind.pointer;
	if (wantsPtr && !recvIsPtr) {
		if (receiver.isLvalue) {
			immutable ptrType = creek.types.makePointer(*state.types, receiver.typeId);
			argOut = creek.emit_state.EmittedValue(receiver.doirName, ptrType, false, false, true);
			return true;
		}
		immutable valDoir = creek.emit_state.emitTypeName(state, receiver.typeId);
		immutable ptrType = creek.types.makePointer(*state.types, receiver.typeId);
		immutable ptrDoir = creek.emit_state.emitTypeName(state, ptrType);
		immutable slot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", valDoir);
		if (slot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slot, receiver.doirName) == doir.core.strings.refused)
			return false;
		argOut = creek.emit_state.EmittedValue(slot, ptrType, false, false, true);
		return true;
	}
	argOut = creek.emit_expr.toRvalue(state, receiver);
	return argOut.valid;
}

private creek.emit_state.EmittedValue emitPlainUfcsCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeId, creek.types.TypeId fnTypeId, const creek.emit_state.EmittedValue firstArg, const(ecrs.registry.EntityId)[] extraNodes, size_t depth) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	immutable fixedCount = fp.dynarray.size(fnInfo.parameters);
	immutable isVariadic = fnInfo.variadic == creek.types.VariadicKind.variadic;
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);

	immutable firstTarget = fixedCount > 0 ? fnInfo.parameters[0] : firstArg.typeId;
	immutable firstConv = creek.emit_state.emitConvert(state, firstArg.doirName, firstArg.typeId, firstTarget);
	if (firstConv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, firstConv))
		return creek.emit_state.EmittedValue.init;

	foreach (index, argNode; extraNodes) {
		immutable evaluated = creek.emit_expr.emitRvalue(state, argNode, depth);
		if (!evaluated.valid) return creek.emit_state.EmittedValue.init;
		immutable paramPos = index + 1;
		creek.types.TypeId targetType = evaluated.typeId;
		if (paramPos < fixedCount) targetType = fnInfo.parameters[paramPos];
		else if (isVariadic) targetType = creek.types.defaultArgumentPromotion(*state.types, evaluated.typeId);
		immutable conv = creek.emit_state.emitConvert(state, evaluated.doirName, evaluated.typeId, targetType);
		if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv))
			return creek.emit_state.EmittedValue.init;
	}

	immutable retType = fnInfo.inner;
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ufcs_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, retType, false, isVoid, true);
}

private creek.emit_state.EmittedValue emitParameterizedUfcsCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeId, creek.types.TypeId fnTypeId, const creek.emit_state.EmittedValue firstArg, const(ecrs.registry.EntityId)[] extraNodes, size_t depth) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	scope(exit) fp.dynarray.free(tpNames);
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	scope(exit) fp.dynarray.free(tpBindings);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);

	bool usedFirst = false;
	size_t extraCursor = 0;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		immutable paramType = fnInfo.parameters[index];
		if (stage == creek.types.ParamStage.deducedType) {
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			cast(void) fp.dynarray.pushBack(tpNames, name);
			cast(void) fp.dynarray.pushBack(tpBindings, creek.types.invalidType);
		} else if (stage == creek.types.ParamStage.comptime_) {
			if (extraCursor >= extraNodes.length) return creek.emit_state.EmittedValue.init;
			immutable argNode = extraNodes[extraCursor++];
			if (creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_) {
				immutable concrete = creek.emit_comptime.resolveTypeExpression(state, argNode, depth + 1);
				if (concrete == creek.types.invalidType) return creek.emit_state.EmittedValue.init;
				const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
				cast(void) fp.dynarray.pushBack(tpNames, name);
				cast(void) fp.dynarray.pushBack(tpBindings, concrete);
				cast(void) fp.dynarray.pushBack(callArgs, creek.emit_state.emitTypeName(state, concrete));
			} else {
				auto folded = creek.emit_types.evaluateComptimeOrFold(state, argNode, paramType, depth + 1);
				scope(exit) creek.emit_types.freeConstantValue(folded);
				if (folded.kind != creek.emit_types.ConstantKind.integer) return creek.emit_state.EmittedValue.init;
				immutable kind = creek.types.typeOf(*state.types, paramType).kind;
				const ctName = creek.types.comptimeValueDoirName(kind);
				immutable ctType = doir.core.strings.intern(*state.strings, ctName.length > 0 ? ctName : "creek.types.ct_int");
				immutable cid = creek.emit_state.freshName(state, "_uct_");
				if (doir.core.builders.pushConstant(state.activeBlock, cid, ctType, doir.core.components.ast.integerConstant(cast(ulong) folded.signedValue)) == ecrs.registry.invalidEntity)
					return creek.emit_state.EmittedValue.init;
				cast(void) fp.dynarray.pushBack(callArgs, cid);
			}
		} else if (!usedFirst) {
			usedFirst = true;
			unifyUfcsPattern(*state.types, paramType, firstArg.typeId, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0);
			immutable targetT = creek.types.substituteTypeParam(*state.types, paramType, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
			immutable conv = creek.emit_state.emitConvert(state, firstArg.doirName, firstArg.typeId, targetT);
			if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv)) return creek.emit_state.EmittedValue.init;
		} else {
			if (extraCursor >= extraNodes.length) return creek.emit_state.EmittedValue.init;
			immutable evaluated = creek.emit_expr.emitRvalue(state, extraNodes[extraCursor++], depth + 1);
			if (!evaluated.valid) return creek.emit_state.EmittedValue.init;
			unifyUfcsPattern(*state.types, paramType, evaluated.typeId, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0);
			immutable targetT = creek.types.substituteTypeParam(*state.types, paramType, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
			immutable conv = creek.emit_state.emitConvert(state, evaluated.doirName, evaluated.typeId, targetT);
			if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv)) return creek.emit_state.EmittedValue.init;
		}
	}

	immutable retType = creek.types.substituteTypeParam(*state.types, fnInfo.inner, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ufcs_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, retType, false, isVoid, true);
}

private creek.types.TypeId inferParameterizedUfcsReturn(ref creek.emit_state.EmitState state, creek.types.TypeId fnTypeId, creek.types.TypeId receiverType, bool isArrow, ecrs.registry.EntityId callSuffix, size_t depth) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extraNodes;
	scope(exit) fp.dynarray.free(extraNodes);
	collectArgNodes(state, callSuffix, extraNodes, 0);
	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	scope(exit) fp.dynarray.free(tpNames);
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	scope(exit) fp.dynarray.free(tpBindings);

	creek.types.TypeId effRecv = receiverType;
	if (!isArrow && creek.types.typeOf(*state.types, receiverType).kind != creek.types.TypeKind.pointer)
		effRecv = creek.types.makePointer(*state.types, receiverType);
	bool usedFirst = false;
	size_t extraCursor = 0;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType) {
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			cast(void) fp.dynarray.pushBack(tpNames, name);
			cast(void) fp.dynarray.pushBack(tpBindings, creek.types.invalidType);
		} else if (stage == creek.types.ParamStage.comptime_ && creek.types.typeOf(*state.types, fnInfo.parameters[index]).kind == creek.types.TypeKind.type_) {
			if (extraCursor >= fp.dynarray.size(extraNodes)) break;
			immutable concrete = creek.emit_comptime.resolveTypeExpression(state, extraNodes[extraCursor++], depth + 1);
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			cast(void) fp.dynarray.pushBack(tpNames, name);
			cast(void) fp.dynarray.pushBack(tpBindings, concrete);
		} else if (stage == creek.types.ParamStage.comptime_) {
			if (extraCursor < fp.dynarray.size(extraNodes)) ++extraCursor;
		} else if (!usedFirst) {
			usedFirst = true;
			immutable argT = creek.types.typeOf(*state.types, fnInfo.parameters[index]).kind == creek.types.TypeKind.pointer ? effRecv : receiverType;
			unifyUfcsPattern(*state.types, fnInfo.parameters[index], argT, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0);
		} else if (extraCursor < fp.dynarray.size(extraNodes)) {
			immutable argT = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, extraNodes[extraCursor++], depth + 1));
			unifyUfcsPattern(*state.types, fnInfo.parameters[index], argT, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0);
		}
	}
	return creek.types.substituteTypeParam(*state.types, fnInfo.inner, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
}

// bounded: `32`, unifying a UFCS parameter pattern (`T`, `T *`) against an argument type
private void unifyUfcsPattern(ref const creek.types.TypeTable types, creek.types.TypeId pattern, creek.types.TypeId actual, const(char)[][] tpNames, creek.types.TypeId[] tpBindings, size_t depth) {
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
		unifyUfcsPattern(types, patInfo.inner, actInfo.inner, tpNames, tpBindings, depth + 1);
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
	// Nested namespaces, re-opening (`R-Merge`), `namespace alias`, `using`, and C++ linkage attributes lower cleanly.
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
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.objectFile), "state initializes");

	const source =
		"namespace math::inner { int sub(int a, int b) { a - b } }\n" ~
		"namespace m = math::inner;\n" ~
		"using m::sub;\n" ~
		"using IntAlias = int;\n";
	auto parsed = creek.syntax.grammar.parseInto(grammar, store, source);
	assert(parsed.ok, "namespace snippet parses");
	state.cstRoot = parsed.root;
	assert(creek.emit_stmt.emitTranslationUnit(state, parsed.root), "namespace snippet emits");
	assert(creek.emit_state.lookupSymbol(state, "math::inner::sub") !is null, "qualified lookup finds sub");
	assert(creek.emit_state.lookupSymbol(state, "m::sub") !is null, "alias lookup finds sub");
	assert(creek.emit_state.lookupSymbol(state, "sub") !is null, "using lookup finds sub");
	assert(creek.emit_state.lookupTypedef(state, "IntAlias") == creek.types.builtinType(types, creek.types.TypeKind.int_), "using Alias = Type binds typedef");
}
