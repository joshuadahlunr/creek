/// Creek namespaces (`R-Merge`), `using` declarations/directives, target-dispatched pure-DOIR C++ ABI mangling (`machine.cxx_mangle`), `[[creek::cxx::method]]`/`[[creek::cxx::class]]`, and general UFCS (`creek.spec.md` §5.5).
module creek.emit_ns;

static import creek.driver;
static import creek.emit_attr;
static import creek.emit_comptime;
static import creek.emit_cxx;
static import creek.emit_expr;
static import creek.emit_init;
static import creek.emit_lambda;
static import creek.emit_operator;
static import creek.emit_overload;
static import creek.emit_reflect;
static import creek.emit_slice;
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
	fp.string.String methodTypeName; /// Target record name from `[[creek::cxx::method(TYPE)]]`; owned.
	fp.dynarray.DynamicArray!(fp.string.String) specializationClauses; /// Raw argument clauses from `[[creek::export_specialization(...)]]` / `[[creek::instantiate(...)]]`; owned.
	bool hasLinkName = false; /// True when `[[creek::link_name("...")]]` appeared.
	bool hasMethod = false; /// True when `[[creek::cxx::method(TYPE)]]` appeared.
	bool isStaticMethod = false; /// True when `[[creek::cxx::static_method]]` appeared (`CK-Linkage`).
	bool isUnmangled = false; /// True when `[[creek::unmangled]]` appeared.
	bool isCxxClass = false; /// True when `[[creek::cxx::class]]` appeared.
	bool isLvalueReturn = false; /// True when `[[creek::lvalue]]` appeared (`CK-Operator`).
	bool isComptimeOnly = false; /// True when `[[creek::comptime_only]]` appeared (forces `std.types.always_comptime`).
}

/// Selects whether a global-scope (`ownerNs == 0`) free function skips C++ ABI mangling or forces it (`CK-Linkage`, `CK-Overload`).
enum MangleGlobalPolicy : ubyte {
	keepPlainC, /// Retain unmangled C ABI linkage at global scope when not overloaded.
	forceMangle, /// Apply target C++ ABI mangling even at global scope (for overloaded global functions).
}

/// Entity category for `applyCxxSymbolMangling`.
enum MangleEntityKind : ubyte {
	function_, /// Function or member function.
	variable_, /// Namespaced external-linkage global or static class data member.
}

/// Constness qualifier for mangled external variables / static class data members.
enum MangleVarMutability : ubyte {
	mutable_, /// Mutable storage (`A` on MSVC).
	const_, /// Read-only `const` storage (`B` on MSVC).
}

/// C++ ABI member classification for functions inside a `struct`/`union` type-namespace (`CK-Linkage`).
enum MangleMemberKind : ubyte {
	free_, /// Free or namespace-scope function (`is_member = 0`).
	nonStaticMethod, /// Non-static C++ member function taking `[cv] T *` first (`is_member = 1`).
	staticMethod, /// Static C++ class member function (`is_member = 2`, MSVC `SA`).
}

/// Virtual-method mangling mode for `applyCxxSpecialManglingInBlock` (MSVC `UEAA@` vs `QEAA@`).
enum MangleVirtualMode : ubyte {
	nonVirtual = 0, /// Non-virtual constructor or destructor.
	virtual_ = 1, /// Virtual destructor (`UEAA@` on MSVC).
}

/// Weak COMDAT linkage option for vague-linkage C++ symbols (inline ctors/dtors, vtables, lambdas).
enum MangleComdatMode : ubyte {
	none = 0, /// Regular linkage (`set_symbol_name` only).
	weakComdat = 1, /// Weak binding + section group (`set_weak` + `set_section_group`).
}

/// Optional configuration for `applyCxxSymbolMangling` (`CK-Linkage`, `CK-Overload`, `[[creek::cxx::*]]`).
struct CxxMangleOptions {
	MangleVarMutability varMut = MangleVarMutability.mutable_; /// Variable mutability for MSVC static member variable mangling.
	MangleGlobalPolicy globalPolicy = MangleGlobalPolicy.keepPlainC; /// Whether global functions keep plain C ABI or receive C++ mangling.
	ecrs.registry.EntityId* symNameEntityOut = null; /// Optional pointer receiving the emitted `set_symbol_name` entity id; borrowed.
	creek.types.RefKind selfRefKind = creek.types.RefKind.pointer; /// Receiver ref-qualifier (`&` / `&&`) for ref-qualified methods.
	creek.types.CxxSpecialKind specialKind = creek.types.CxxSpecialKind.none; /// C++ constructor/destructor mangling role (`C1`/`D1`, `??0`/`??1`).
	MangleComdatMode comdatMode = MangleComdatMode.none; /// Optional weak COMDAT linkage for inline C++ special members.
	bool isVirtual = false; /// True when annotated with `[[creek::cxx::virtual(slot)]]` (MSVC `UE` vs `QE`).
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
		const targetFull = fp.string.slice(state.namespaces[targetNs].fullPath);
		if (targetFull == "creek" || fp.string.startsWith(targetFull, "creek::"))
			cast(void) creek.emit_slice.ensureCreekStdlibLoaded(state);
		return registerNamespaceAlias(state, aliasName, targetNs);
	}

	immutable targetNs = openNamespaceChain(state, pathText);
	if (targetNs == fp.pointer.notFound) return false;
	immutable hasExportKw = hasLeadingExportKeyword(raw);
	if (hasExportKw || state.inExportedScope)
		state.namespaces[targetNs].isExported = true;
	fp.dynarray.DynamicArray!(creek.emit_attr.RawAttribute) nsAttrs;
	scope(exit) creek.emit_attr.freeRawAttributes(nsAttrs);
	creek.emit_attr.collectAttributes(state, node, nsAttrs, creek.emit_attr.AttrScanMode.directOnly, 0);
	immutable isInternalNs = creek.emit_attr.hasBuiltinCreekAttr(state, fp.dynarray.slice(nsAttrs), "internal");
	if (isInternalNs) {
		state.namespaces[targetNs].isExported = false;
		if (state.namespaces[targetNs].doirBlock != ecrs.registry.invalidEntity)
			cast(void) doir.core.builders.addFlags(*state.store, state.namespaces[targetNs].doirBlock, doir.core.components.ast.Flags.Internal);
	}
	immutable savedNs = state.currentNamespace;
	immutable savedExport = state.inExportedScope;
	state.currentNamespace = targetNs;
	if (isInternalNs) state.inExportedScope = false;
	else if (hasExportKw) state.inExportedScope = true;
	scope(exit) {
		state.currentNamespace = savedNs;
		state.inExportedScope = savedExport;
	}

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

/// Resolves a namespace prefix path without mutating `state` (handles namespace aliases such as `namespace cxx = creek::cxx;`).
///
/// Params:
///   state = Read-only emitter state.
///   pathText = `::`-separated namespace path.
///
/// Returns: Namespace index in `state.namespaces`, or `fp.pointer.notFound` if not found.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import fp.pointer;
/// creek.emit_state.EmitState state;
/// assert(resolveStaticNamespacePath(state, "creek::cxx") == fp.pointer.notFound);
/// ---
size_t resolveStaticNamespacePath(ref const creek.emit_state.EmitState state, const(char)[] pathText) {
	if (pathText.length == 0 || fp.dynarray.size(state.namespaces) == 0) return fp.pointer.notFound;
	bool rooted = false;
	size_t pos = 0;
	if (fp.string.startsWith(pathText, "::")) { rooted = true; pos = 2; }
	immutable firstEnd = findNextTopLevelColon(pathText, pos);
	const firstSeg = pathText[pos .. firstEnd];
	if (firstSeg.length == 0) return fp.pointer.notFound;
	size_t cursor = rooted ? findChildNamespace(state, 0, firstSeg) : resolveFirstNamespaceSegment(state, firstSeg);
	if (cursor == fp.pointer.notFound) return fp.pointer.notFound;
	pos = firstEnd < pathText.length ? firstEnd + 2 : pathText.length;
	while (pos < pathText.length) {
		immutable end = findNextTopLevelColon(pathText, pos);
		cursor = findChildNamespace(state, cursor, pathText[pos .. end]);
		if (cursor == fp.pointer.notFound) return fp.pointer.notFound;
		pos = end < pathText.length ? end + 2 : pathText.length;
	}
	return cursor;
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
	immutable savedExport = state.inExportedScope;
	if (hasLeadingExportKeyword(raw)) state.inExportedScope = true;
	scope(exit) state.inExportedScope = savedExport;

	immutable qualNode = creek.emit_types.findDirectChild(state, node, rules.qualifiedIdentifier);
	if (qualNode == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "malformed `using` declaration");
	const pathText = creek.emit_types.extractIdentifierText(state, qualNode);

	if (isUsingNamespaceForm(raw))
		return creek.emit_state.failEmit(state, "`using namespace` is not supported in Creek; use `using ns::symbol;` or `namespace alias = a::b;`");

	const(char)[] prefix;
	const(char)[] leaf;
	if (!splitQualifiedTail(pathText, prefix, leaf))
		return creek.emit_state.failEmit(state, "`using` declaration requires a qualified name");
	immutable targetNs = prefix.length == 0 ? 0 : resolveNamespacePathOrPassthrough(state, prefix);
	if (targetNs == fp.pointer.notFound)
		return creek.emit_state.failEmit(state, "unknown namespace in `using` declaration");
	const targetFull = fp.string.slice(state.namespaces[targetNs].fullPath);
	if (targetFull == "creek" || fp.string.startsWith(targetFull, "creek::"))
		cast(void) creek.emit_slice.ensureCreekStdlibLoaded(state);
	if (!state.namespaces[targetNs].isDoirPassthrough && !namespaceDefinesName(state, targetNs, leaf))
		return creek.emit_state.failEmit(state, "target symbol or type not found in `using` declaration");
	return registerUsingBinding(state, leaf, targetNs);
}

/// Returns true when `leaf` is a compiler-recognized built-in inside `fullNsPath` (`"creek"` or `"creek::cxx"`).
package bool isBuiltinCreekLeaf(const(char)[] fullNsPath, const(char)[] leaf) @safe {
	if (fullNsPath == "creek::cxx") return leaf == "vtable_pointer";
	if (fullNsPath != "creek") return false;
	return leaf == "FunctionReference" || leaf == "Vector" || leaf == "Distinct"
		|| leaf == "nothing" || leaf == "length" || leaf == "pointer"
		|| leaf == "field" || leaf == "fields" || leaf == "enumerators" || leaf == "parameters"
		|| leaf == "expect" || leaf == "panic" || leaf == "unreachable"
		|| leaf == "assert" || leaf == "debug_assert" || leaf == "type_name"
		|| leaf == "overload_set" || leaf == "move"
		|| leaf == "has_attribute" || leaf == "get_attribute";
}

/// Resolves `rawName` (handling `creek::`, `::creek::`, `namespace alias = creek;`, and targeted `using creek::X;`) to its canonical built-in leaf (e.g. `"panic"`, `"FunctionReference"`, `"cxx::vtable_pointer"`), or empty if not a built-in (`CK-Using`).
package const(char)[] matchCreekBuiltinLeaf(ref const creek.emit_state.EmitState state, const(char)[] rawName) {
	if (rawName.length == 0) return null;
	if (fp.string.contains(rawName, "::")) {
		const(char)[] prefix;
		const(char)[] leaf;
		if (!splitQualifiedTail(rawName, prefix, leaf) || leaf.length == 0) return null;
		const cleanPrefix = fp.string.startsWith(prefix, "::") ? prefix[2 .. $] : prefix;
		if (cleanPrefix == "creek")
			return isBuiltinCreekLeaf("creek", leaf) ? leaf : null;
		if (cleanPrefix == "creek::cxx")
			return leaf == "vtable_pointer" ? "cxx::vtable_pointer" : null;
		immutable nsIdx = resolveStaticNamespacePath(state, prefix);
		if (nsIdx == fp.pointer.notFound || nsIdx >= fp.dynarray.size(state.namespaces)) return null;
		const nsFull = fp.string.slice(state.namespaces[nsIdx].fullPath);
		if (nsFull == "creek") return isBuiltinCreekLeaf("creek", leaf) ? leaf : null;
		if (nsFull == "creek::cxx") return leaf == "vtable_pointer" ? "cxx::vtable_pointer" : null;
		return null;
	}
	return matchUnqualifiedUsingBuiltin(state, rawName);
}

/// Returns true when `rawName` resolves to the built-in `creek::` leaf `expectedLeaf`.
package bool isCreekBuiltinName(ref const creek.emit_state.EmitState state, const(char)[] rawName, const(char)[] expectedLeaf) {
	const leaf = matchCreekBuiltinLeaf(state, rawName);
	return leaf.length > 0 && leaf == expectedLeaf;
}

/// Returns true when `rawName` targets any member inside `creek` or a sub-namespace of `creek` (including via alias or targeted `using`).
package bool resolvesIntoCreekNamespace(ref const creek.emit_state.EmitState state, const(char)[] rawName) {
	if (fp.string.startsWith(rawName, "creek::") || fp.string.startsWith(rawName, "::creek::"))
		return true;
	if (fp.string.contains(rawName, "::")) {
		const(char)[] prefix;
		const(char)[] leaf;
		if (!splitQualifiedTail(rawName, prefix, leaf)) return false;
		immutable nsIdx = resolveStaticNamespacePath(state, prefix);
		if (nsIdx == fp.pointer.notFound || nsIdx >= fp.dynarray.size(state.namespaces)) return false;
		const nsFull = fp.string.slice(state.namespaces[nsIdx].fullPath);
		return nsFull == "creek" || fp.string.startsWith(nsFull, "creek::");
	}
	return false;
}

private const(char)[] matchUnqualifiedUsingBuiltin(ref const creek.emit_state.EmitState state, const(char)[] leaf) {
	if (!isBuiltinCreekLeaf("creek", leaf) && !isBuiltinCreekLeaf("creek::cxx", leaf))
		return null;
	const scopes = fp.dynarray.slice(state.scopes);
	for (size_t i = scopes.length; i-- > 0;) {
		if (creek.emit_state.findNamedEntryIndex(fp.dynarray.slice(scopes[i].symbols), scopes[i].symbolIndex, leaf) != fp.pointer.notFound)
			return null;
		if (creek.emit_state.findNamedEntryIndex(fp.dynarray.slice(scopes[i].typedefs), scopes[i].typedefIndex, leaf) != fp.pointer.notFound)
			return null;
		foreach (ref ub; fp.dynarray.slice(scopes[i].usingBindings)) {
			if (fp.string.slice(ub.name) != leaf || ub.targetNamespace >= fp.dynarray.size(state.namespaces)) continue;
			const nsFull = fp.string.slice(state.namespaces[ub.targetNamespace].fullPath);
			if (nsFull == "creek" && isBuiltinCreekLeaf("creek", leaf)) return leaf;
			if (nsFull == "creek::cxx" && leaf == "vtable_pointer") return "cxx::vtable_pointer";
		}
	}
	size_t cursor = state.currentNamespace;
	for (size_t hops = 0; hops < 64 && cursor < fp.dynarray.size(state.namespaces); ++hops) {
		const ns = &state.namespaces[cursor];
		foreach (ref ub; fp.dynarray.slice(ns.usingBindings)) {
			if (fp.string.slice(ub.name) != leaf || ub.targetNamespace >= fp.dynarray.size(state.namespaces)) continue;
			const nsFull = fp.string.slice(state.namespaces[ub.targetNamespace].fullPath);
			if (nsFull == "creek" && isBuiltinCreekLeaf("creek", leaf)) return leaf;
			if (nsFull == "creek::cxx" && leaf == "vtable_pointer") return "cxx::vtable_pointer";
		}
		if (cursor == 0) break;
		cursor = ns.parentIndex;
	}
	return null;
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
	if (nsDoir.length == 0) {
		const copy = fp.string.clone(leafName);
		return copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get;
	}
	const joined = fp.string.joined(nsDoir, ".", leafName);
	return joined.isNull ? fp.string.String.init : cast(fp.string.String) joined.get;
}

/// Finds or creates the Creek type-namespace entry owned by `ownerTypeId` (`struct`, `union`, or `enum`) under `parentNs` (`CK-TypeNamespace`).
///
/// Params:
///   state = Emitter state.
///   ownerTypeId = Canonical `TypeId` of the owning `struct`, `union`, or `enum`.
///   parentNs = Enclosing namespace index (`0` = global root).
///   name = Tag identifier (may be empty for anonymous `comptime type` records).
///
/// Returns: Index in `state.namespaces`, or `fp.pointer.notFound` on allocation failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.pointer;
/// creek.emit_state.EmitState state;
/// assert(getOrCreateTypeNamespace(state, creek.types.invalidType, 0, "") == fp.pointer.notFound);
/// ---
size_t getOrCreateTypeNamespace(ref creek.emit_state.EmitState state, creek.types.TypeId ownerTypeId, size_t parentNs, const(char)[] name) {
	if (ownerTypeId == creek.types.invalidType || fp.dynarray.size(state.namespaces) == 0)
		return fp.pointer.notFound;
	if (name.length > 0) {
		immutable existing = findChildNamespace(state, parentNs, name);
		if (existing != fp.pointer.notFound) {
			state.namespaces[existing].ownerTypeId = ownerTypeId;
			return existing;
		}
	}
	creek.emit_state.NamespaceEntry created;
	created.parentIndex = parentNs;
	created.ownerTypeId = ownerTypeId;
	if (name.length > 0) {
		const nameCopy = fp.string.clone(name);
		if (nameCopy.isNull) {
			cast(void) creek.emit_state.failEmit(state, "out of memory creating type-namespace");
			return fp.pointer.notFound;
		}
		created.name = cast(fp.string.String) nameCopy.get;
		const fullJoined = (parentNs == 0 || fp.string.size(state.namespaces[parentNs].fullPath) == 0)
			? fp.string.clone(name)
			: fp.string.joined(fp.string.slice(state.namespaces[parentNs].fullPath), "::", name);
		if (fullJoined.isNull) {
			fp.string.free(created.name);
			cast(void) creek.emit_state.failEmit(state, "out of memory building type-namespace path");
			return fp.pointer.notFound;
		}
		created.fullPath = cast(fp.string.String) fullJoined.get;
	}
	immutable newIdx = fp.dynarray.size(state.namespaces);
	if (!fp.dynarray.pushBack(state.namespaces, created)) {
		fp.string.free(created.name);
		fp.string.free(created.fullPath);
		cast(void) creek.emit_state.failEmit(state, "out of memory storing type-namespace");
		return fp.pointer.notFound;
	}
	return newIdx;
}

/// Attaches the materialized DOIR aggregate `Block` entity and DOIR name onto type-namespace `typeNs` (`CK-TypeNamespace`).
///
/// Params:
///   state = Emitter state.
///   typeNs = Type-namespace index in `state.namespaces`.
///   aggBlockEnt = DOIR aggregate `Block` entity from `CType.doirBlock`.
///   aggDoirName = DOIR identifier of the aggregate type (e.g. `"_c_rec_1"`).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// assert(!bindTypeNamespaceDoirBlock(state, 0, ecrs.registry.invalidEntity, ""));
/// ---
bool bindTypeNamespaceDoirBlock(ref creek.emit_state.EmitState state, size_t typeNs, ecrs.registry.EntityId aggBlockEnt, const(char)[] aggDoirName) {
	if (typeNs == 0 || typeNs >= fp.dynarray.size(state.namespaces) || aggBlockEnt == ecrs.registry.invalidEntity)
		return false;
	state.namespaces[typeNs].doirBlock = aggBlockEnt;
	fp.string.free(state.namespaces[typeNs].doirPath);
	const copy = fp.string.clone(aggDoirName);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory binding type-namespace DOIR path");
	state.namespaces[typeNs].doirPath = cast(fp.string.String) copy.get;
	return true;
}

/// Splits a qualified out-of-line declarator name (`Vec2::dot`, `math::Vec2::count`) into its resolved target namespace index and leaf identifier (`CK-TypeNamespace`).
///
/// Params:
///   state = Emitter state.
///   qualifiedName = Qualified declarator text containing `::`.
///   targetNsOut = Receives the resolved target namespace / type-namespace index.
///   leafOut = Receives the unqualified trailing identifier slice.
///
/// Returns: True when the prefix resolves to a known namespace or type-namespace.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// size_t ns = 0;
/// const(char)[] leaf;
/// assert(!resolveQualifiedPrefix(state, "Missing::fn", ns, leaf));
/// ---
bool resolveQualifiedPrefix(ref creek.emit_state.EmitState state, const(char)[] qualifiedName, ref size_t targetNsOut, ref const(char)[] leafOut) {
	const(char)[] prefix;
	if (!splitQualifiedTail(qualifiedName, prefix, leafOut)) return false;
	if (prefix.length == 0) {
		targetNsOut = 0;
		return true;
	}
	immutable resolved = resolveNamespacePath(state, prefix);
	if (resolved == fp.pointer.notFound) return false;
	targetNsOut = resolved;
	return true;
}

/// Classifies the C++ ABI mangling role (`free_`, `nonStaticMethod`, `staticMethod`) for a function declared in `ownerNs` (`CK-Linkage`).
///
/// Params:
///   state = Emitter state.
///   ownerNs = Owning Creek namespace or type-namespace index.
///   fnType = Function `TypeId`.
///   attrs = Extracted declaration attributes (`method`, `static_method`).
///   methodRecordOut = Updated with owning record `TypeId` for member functions.
///   selfQualsOut = Updated with receiver CV qualifiers for non-static member functions.
///   memberKindOut = Receives the resulting `MangleMemberKind`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// DeclAttrInfo attrs;
/// creek.types.TypeId rec = creek.types.invalidType;
/// creek.types.PointerQualifiers quals = creek.types.PointerQualifiers.none;
/// MangleMemberKind kind = MangleMemberKind.free_;
/// classifyTypeMemberMangling(state, 0, creek.types.invalidType, attrs, rec, quals, kind);
/// assert(kind == MangleMemberKind.free_);
/// ---
void classifyTypeMemberMangling(ref const creek.emit_state.EmitState state, size_t ownerNs, creek.types.TypeId fnType, ref const DeclAttrInfo attrs, ref creek.types.TypeId methodRecordOut, ref creek.types.PointerQualifiers selfQualsOut, ref MangleMemberKind memberKindOut) {
	if (methodRecordOut != creek.types.invalidType) {
		memberKindOut = attrs.isStaticMethod ? MangleMemberKind.staticMethod : MangleMemberKind.nonStaticMethod;
		return;
	}
	if (ownerNs == 0 || ownerNs >= fp.dynarray.size(state.namespaces) || fnType == creek.types.invalidType) {
		memberKindOut = MangleMemberKind.free_;
		return;
	}
	immutable ownerType = state.namespaces[ownerNs].ownerTypeId;
	if (ownerType == creek.types.invalidType || creek.types.typeOf(*state.types, ownerType).kind != creek.types.TypeKind.record) {
		memberKindOut = MangleMemberKind.free_;
		return;
	}
	methodRecordOut = ownerType;
	if (attrs.isStaticMethod) {
		selfQualsOut = creek.types.PointerQualifiers.none;
		memberKindOut = MangleMemberKind.staticMethod;
		return;
	}
	const fnInfo = creek.types.typeOf(*state.types, fnType);
	if (fnInfo.kind == creek.types.TypeKind.function_) {
		foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
			immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
			if (stage != creek.types.ParamStage.runtime_) continue;
			const paramInfo = creek.types.typeOf(*state.types, fnInfo.parameters[index]);
			if (paramInfo.kind == creek.types.TypeKind.pointer && paramInfo.inner == ownerType) {
				selfQualsOut = paramInfo.pointerQuals;
				memberKindOut = MangleMemberKind.nonStaticMethod;
				return;
			}
			break;
		}
	}
	selfQualsOut = creek.types.PointerQualifiers.none;
	memberKindOut = MangleMemberKind.staticMethod;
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

/// Checks whether qualified lookup `path` resolved through a `using` field chain on a record type-namespace (`CK-UsingField`).
///
/// Params:
///   state = Emitter state.
///   path = Qualified identifier text containing `::`.
///   outerRecordOut = Receives the outer record `TypeId` owning the `using` chain.
///   usingPathOut = Receives the `using` field hop chain leading to the promoted record.
///
/// Returns: True when `path` resolved through one or more `using` fields.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// creek.emit_state.EmitState state;
/// creek.types.TypeId outerRec;
/// creek.types.PromotedFieldPath path;
/// assert(!lookupQualifiedUsingPath(state, "missing::fn", outerRec, path));
/// ---
bool lookupQualifiedUsingPath(ref creek.emit_state.EmitState state, const(char)[] path, ref creek.types.TypeId outerRecordOut, ref creek.types.PromotedFieldPath usingPathOut) {
	outerRecordOut = creek.types.invalidType;
	usingPathOut = creek.types.PromotedFieldPath.init;
	const(char)[] prefix;
	const(char)[] leaf;
	if (!splitQualifiedTail(path, prefix, leaf) || prefix.length == 0) return false;
	immutable targetNs = resolveNamespacePath(state, prefix);
	if (targetNs == fp.pointer.notFound || targetNs >= fp.dynarray.size(state.namespaces)) return false;
	immutable ownerType = state.namespaces[targetNs].ownerTypeId;
	if (ownerType == creek.types.invalidType || creek.types.typeOf(*state.types, ownerType).kind != creek.types.TypeKind.record)
		return false;
	if (findSymbolInNamespaceDirect(state, targetNs, leaf) !is null) return false;
	creek.types.TypeId[creek.types.PromotedFieldPath.maxDepth] visited;
	const foundSym = findSymbolViaUsingFields(state, ownerType, leaf, false, visited[], 0, usingPathOut);
	if (foundSym is null || usingPathOut.status != creek.types.FieldLookupStatus.found) return false;
	outerRecordOut = ownerType;
	return true;
}

/// Emits a qualified call whose first argument was projected through a `using` field chain (`CK-UsingField`).
///
/// Params:
///   state = Emitter state.
///   fnSym = Target promoted function symbol.
///   projectedReceiver = Projected embedded-record lvalue receiver.
///   extraArgNodes = Remaining argument CST nodes after the first argument.
///   depth = Recursion depth counter.
///   resultOut = Receives the emitted call result.
///
/// Returns: `UfcsOutcome.matched` or `UfcsOutcome.failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry sym;
/// creek.emit_state.EmittedValue recv;
/// creek.emit_state.EmittedValue result;
/// assert(emitUsingProjectedDirectCall(state, sym, recv, null, 0, result) == UfcsOutcome.notApplicable);
/// ---
UfcsOutcome emitUsingProjectedDirectCall(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry fnSym, const creek.emit_state.EmittedValue projectedReceiver, const(ecrs.registry.EntityId)[] extraArgNodes, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	resultOut = creek.emit_state.EmittedValue.init;
	if (!projectedReceiver.valid || fnSym.typeId == creek.types.invalidType)
		return UfcsOutcome.notApplicable;
	if (!creek.emit_state.materializeExternSymbol(state, fnSym))
		return UfcsOutcome.failed;
	immutable fnTypeId = fnSym.typeId;
	if (creek.types.typeOf(*state.types, fnTypeId).kind != creek.types.TypeKind.function_)
		return UfcsOutcome.notApplicable;
	immutable ptrRecv = wrapProjectedLvalueAsPtr(state, projectedReceiver);
	if (fnSym.isCxxVirtual) {
		immutable virtualOut = creek.emit_cxx.tryEmitVirtualMethodCall(state, fnSym, ptrRecv, creek.emit_cxx.VirtualAccessKind.arrow, extraArgNodes, depth + 1, resultOut);
		if (virtualOut == creek.emit_cxx.VirtualDispatchOutcome.failed) return UfcsOutcome.failed;
		if (virtualOut == creek.emit_cxx.VirtualDispatchOutcome.matched) {
			if (!resultOut.isLvalue) creek.emit_cxx.warnUnnamedRaiiTemporary(state, resultOut.typeId);
			return UfcsOutcome.matched;
		}
	}
	creek.emit_state.EmittedValue firstArg;
	if (!prepareUfcsReceiverArg(state, ptrRecv, fnTypeId, MemberAccessKind.arrow, firstArg))
		return UfcsOutcome.failed;
	immutable calleeId = doir.core.strings.intern(*state.strings, fp.string.slice(fnSym.doirName));
	if (creek.types.isParameterizedFunction(*state.types, fnTypeId))
		resultOut = emitParameterizedUfcsCall(state, calleeId, fnTypeId, firstArg, extraArgNodes, depth + 1, fnSym.defaultSetIndex);
	else
		resultOut = emitPlainUfcsCall(state, calleeId, fnTypeId, fnSym.cxxSpecialKind, firstArg, extraArgNodes, depth + 1, fnSym.defaultSetIndex);
	if (resultOut.valid) {
		resultOut = creek.emit_cxx.applyCxxRefReturn(state, resultOut);
		if (!resultOut.isLvalue) creek.emit_cxx.warnUnnamedRaiiTemporary(state, resultOut.typeId);
	}
	return resultOut.valid ? UfcsOutcome.matched : UfcsOutcome.failed;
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
creek.types.TypeId lookupQualifiedTypedef(ref creek.emit_state.EmitState state, const(char)[] path) {
	const(char)[] prefix;
	const(char)[] leaf;
	if (!splitQualifiedTail(path, prefix, leaf)) return creek.types.invalidType;
	if (prefix.length == 0)
		return findTypedefInRootFrame(state, leaf);
	immutable targetNs = resolveNamespacePath(state, prefix);
	if (targetNs == fp.pointer.notFound) return creek.types.invalidType;
	immutable found = findTypedefInNamespace(state, targetNs, leaf);
	if (found != creek.types.invalidType) return found;
	if (state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek)
		return findTagInNamespace(state, targetNs, leaf);
	return creek.types.invalidType;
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
creek.types.TypeId lookupQualifiedTag(ref creek.emit_state.EmitState state, const(char)[] path) {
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
	return null;
}

/// Looks up typedef `name` via `using` declarations in `frame`.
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
	return creek.types.invalidType;
}

/// Looks up tag `name` via `using` declarations in `frame`.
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
			parseAttrSpecifierText(state, creek.emit_types.cstTrimmedText(state, child), info);
		} else if (rule != rules.blockExpression && rule != rules.memberDeclaration && rule != rules.declarator
			&& rule != rules.initDeclarator && rule != rules.initializer && rule != rules.parameterTypeList
			&& rule != rules.structOrUnionSpecifier && rule != rules.enumSpecifier && rule != rules.enumerator) {
			extractDeclAttrs(state, child, info, depth + 1);
		}
	}
}

/// Validates `[[creek::cxx::method(TYPE)]]` on function `fnType`, resolving `TYPE` and verifying its first runtime parameter is `TYPE *` (or `const`/`volatile` `TYPE *`).
///
/// Params:
///   state = Emitter state.
///   fnType = Resolved `TypeKind.function_` type id.
///   targetTypeName = Argument text from `[[creek::cxx::method(TYPE)]]`.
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
		return creek.emit_state.failEmit(state, "`[[creek::cxx::method(TYPE)]]` requires a valid record type name");
	creek.types.TypeId targetRecord = creek.emit_state.lookupTypedef(state, targetTypeName);
	if (targetRecord == creek.types.invalidType)
		targetRecord = creek.emit_state.lookupTag(state, targetTypeName);
	if (targetRecord == creek.types.invalidType || creek.types.typeOf(*state.types, targetRecord).kind != creek.types.TypeKind.record)
		return creek.emit_state.failEmit(state, "`[[creek::cxx::method(TYPE)]]` target must be a `struct` or `union` type");

	const fnInfo = creek.types.typeOf(*state.types, fnType);
	if (fnInfo.kind != creek.types.TypeKind.function_)
		return creek.emit_state.failEmit(state, "`[[creek::cxx::method(TYPE)]]` can only be applied to a function");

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
		return creek.emit_state.failEmit(state, "`[[creek::cxx::method(TYPE)]]` requires a first runtime parameter of type `TYPE *`");
	const paramInfo = creek.types.typeOf(*state.types, firstRuntimeParam);
	if (paramInfo.kind != creek.types.TypeKind.pointer || paramInfo.inner != targetRecord)
		return creek.emit_state.failEmit(state, "`[[creek::cxx::method(TYPE)]]` first runtime parameter must have type `TYPE *`");

	recordIdOut = targetRecord;
	selfQualsOut = paramInfo.pointerQuals;
	return true;
}

private bool hasAnonymousOwnerType(ref const creek.emit_state.EmitState state, size_t nsIdx) {
	size_t cursor = nsIdx;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		const nsPtr = &fp.dynarray.slice(state.namespaces)[cursor];
		if (nsPtr.ownerTypeId != creek.types.invalidType) {
			const ownerInfo = &creek.types.typeOf(*state.types, nsPtr.ownerTypeId);
			if (fp.string.size(ownerInfo.tagName) == 0 && !ownerInfo.hasCxxTemplateProvenance)
				return true;
		}
		cursor = nsPtr.parentIndex;
	}
	return false;
}

/// Emits pure-DOIR `machine.cxx_mangle.*` comptime calls and `std.symbols.set_symbol_name` to assign the target C++ ABI symbol name (or custom `[[creek::link_name]]` override) to `targetDoirRef`.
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
///   opts = Optional `CxxMangleOptions` controlling variable mutability, forced global mangling, and `set_symbol_name` entity capture.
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
bool applyCxxSymbolMangling(ref creek.emit_state.EmitState state, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, const(char)[] cName, creek.types.TypeId entityType, size_t ownerNs, creek.types.TypeId methodRecord, creek.types.PointerQualifiers selfQuals, ref const DeclAttrInfo attrs, MangleEntityKind kind, CxxMangleOptions opts = CxxMangleOptions.init) @trusted {
	if (targetDoirRef == doir.core.strings.unnamed || cName.length == 0 || entityType == creek.types.invalidType)
		return true;
	if (isCreekOnlyOperatorName(cName))
		return true;
	if (attrs.hasLinkName && fp.string.size(attrs.linkName) > 0)
		return emitLiteralSymbolRename(state, targetDoirRef, targetDoirType, fp.string.slice(attrs.linkName), opts.symNameEntityOut);
	if (attrs.isUnmangled)
		return emitLiteralSymbolRename(state, targetDoirRef, targetDoirType, cName, opts.symNameEntityOut);
	immutable isCxxOperator = kind == MangleEntityKind.function_
		&& resolveCxxOperatorMangleCode(*state.types, cName, entityType) != ulong.max;
	if (ownerNs == 0 && methodRecord == creek.types.invalidType && opts.globalPolicy == MangleGlobalPolicy.keepPlainC && !isCxxOperator) {
		if (opts.comdatMode == MangleComdatMode.weakComdat)
			return applyRetypedWeakComdatName(state, state.rootBlock, targetDoirRef, targetDoirType, emitBpConst(state, state.rootBlock, cName));
		return true;
	}
	if (hasAnonymousOwnerType(state, ownerNs))
		return true;

	auto block = state.rootBlock;
	auto memberKind = MangleMemberKind.free_;
	if (kind == MangleEntityKind.function_)
		classifyTypeMemberMangling(state, ownerNs, entityType, attrs, methodRecord, selfQuals, memberKind);

	if (kind == MangleEntityKind.function_ && opts.specialKind != creek.types.CxxSpecialKind.none && methodRecord != creek.types.invalidType) {
		immutable ulong specialCode = opts.specialKind == creek.types.CxxSpecialKind.destructor ? 2UL : 0UL;
		immutable virtMode = opts.isVirtual ? MangleVirtualMode.virtual_ : MangleVirtualMode.nonVirtual;
		return applyCxxSpecialManglingInBlock(state, block, targetDoirRef, targetDoirType, methodRecord, entityType, specialCode, opts.comdatMode, virtMode, opts.symNameEntityOut);
	}

	immutable effectiveNs = (kind == MangleEntityKind.function_ && methodRecord != creek.types.invalidType)
		? effectiveRecordNamespace(*state.types, methodRecord)
		: ownerNs;
	immutable emptyStr = emitBpConst(state, block, "");
	immutable nsEnc = emitNamespaceEncoding(state, block, effectiveNs, emptyStr);
	if (nsEnc == doir.core.strings.refused) return false;

	MangleTracker tracker;
	scope(exit) freeMangleTracker(tracker);
	doir.core.strings.StringId rawMangled = doir.core.strings.refused;
	if (kind == MangleEntityKind.variable_) {
		rawMangled = emitMangledVariableName(state, block, cName, entityType, ownerNs, effectiveNs, nsEnc, opts.varMut, tracker);
	} else {
		seedItaniumScopeSubs(state, effectiveNs, methodRecord, MangleTemplateFlag.plain, tracker);
		seedMsvcScopeNames(state, cName, methodRecord, effectiveNs, MangleTemplateFlag.plain, tracker);
		immutable effRefKind = opts.selfRefKind != creek.types.RefKind.pointer
			? opts.selfRefKind
			: extractMethodSelfRefKind(*state.types, entityType, methodRecord);
		auto spec = MangleFnSpec(cName, entityType, nsEnc, methodRecord, selfQuals, emptyStr, null, null, doir.core.strings.unnamed, MangleTemplateFlag.plain, memberKind, effRefKind, opts.isVirtual);
		rawMangled = emitMangledFunctionName(state, block, spec, tracker);
	}
	if (rawMangled == doir.core.strings.refused) return false;
	if (opts.comdatMode == MangleComdatMode.weakComdat)
		return applyRetypedWeakComdatName(state, block, targetDoirRef, targetDoirType, rawMangled);
	return applyRetypedSymbolName(state, block, targetDoirRef, targetDoirType, rawMangled, opts.symNameEntityOut);
}

/// Applies Itanium (`C1`/`C2`/`D1`/`D2`) or MSVC (`??0`/`??1`) C++ special-member mangling inside `block` (`[[creek::cxx::constructor|copy_constructor|move_constructor|destructor]]`).
///
/// Params:
///   state = Emitter state.
///   block = Target DOIR block receiving the comptime mangling calls.
///   targetDoirRef = Interned DOIR function name to rename.
///   targetDoirType = Interned DOIR function type name.
///   ownerRecord = Owning `TypeKind.record` type id.
///   fnType = Function `TypeId`.
///   specialCode = `0`=C1, `1`=C2, `2`=D1, `3`=D2, `4`=D0.
///   comdatMode = Whether to attach `set_weak` + `set_section_group`.
///   virtualMode = Whether this destructor is virtual (MSVC `UEAA@`).
///   symNameEntityOut = Optional pointer receiving the `set_symbol_name` entity.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// doir.core.builders.BlockBuilder block;
/// assert(applyCxxSpecialManglingInBlock(state, block, doir.core.strings.unnamed, doir.core.strings.unnamed, creek.types.invalidType, creek.types.invalidType, 0UL, MangleComdatMode.none));
/// ---
bool applyCxxSpecialManglingInBlock(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, creek.types.TypeId ownerRecord, creek.types.TypeId fnType, ulong specialCode, MangleComdatMode comdatMode, MangleVirtualMode virtualMode = MangleVirtualMode.nonVirtual, ecrs.registry.EntityId* symNameEntityOut = null) @trusted {
	if (targetDoirRef == doir.core.strings.unnamed || ownerRecord == creek.types.invalidType || fnType == creek.types.invalidType)
		return true;
	immutable effectiveNs = effectiveRecordNamespace(*state.types, ownerRecord);
	immutable emptyStr = emitBpConst(state, block, "");
	immutable nsEnc = emitNamespaceEncoding(state, block, effectiveNs, emptyStr);
	if (nsEnc == doir.core.strings.refused) return false;

	MangleTracker tracker;
	scope(exit) freeMangleTracker(tracker);
	seedItaniumScopeSubs(state, effectiveNs, ownerRecord, MangleTemplateFlag.plain, tracker);
	seedMsvcScopeNames(state, "", ownerRecord, effectiveNs, MangleTemplateFlag.plain, tracker);

	immutable clsEnc = emitRecordClsStem(state, block, ownerRecord, tracker);
	if (clsEnc == doir.core.strings.refused) return false;

	const fnInfo = creek.types.typeOf(*state.types, fnType);
	immutable paramFlags = MangleEmitFlags(true, true, true);
	doir.core.strings.StringId paramsAcc = emptyStr;
	bool skippedSelf = false;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		if (!skippedSelf) { skippedSelf = true; continue; }
		paramsAcc = appendMangledParam(state, block, paramsAcc, fnInfo.parameters[index], emptyStr, null, null, tracker, paramFlags, 0);
		if (paramsAcc == doir.core.strings.refused) return false;
	}
	immutable spConst = emitU64Const(state, block, specialCode);
	immutable isVar = emitU64Const(state, block, fnInfo.variadic == creek.types.VariadicKind.variadic ? 1UL : 0UL);
	immutable isVirt = emitU64Const(state, block, virtualMode == MangleVirtualMode.virtual_ ? 1UL : 0UL);
	immutable doir.core.strings.StringId[7] spArgs = [nsEnc, clsEnc, clsEnc, spConst, paramsAcc, isVar, isVirt];
	immutable rawMangled = emitMangleCall(state, block, "machine.cxx_mangle.mangle_special", spArgs[]);
	if (rawMangled == doir.core.strings.refused) return false;
	if (comdatMode == MangleComdatMode.weakComdat)
		return applyRetypedWeakComdatName(state, block, targetDoirRef, targetDoirType, rawMangled);
	return applyRetypedSymbolName(state, block, targetDoirRef, targetDoirType, rawMangled, symNameEntityOut);
}

/// Applies Itanium (`_ZTV`/`_ZTI`/`_ZTS`) or MSVC (`??_7`) vtable/RTTI symbol mangling plus weak COMDAT linkage to static slot `targetDoirRef` (`[[creek::cxx::vtable]]`).
///
/// Params:
///   state = Emitter state.
///   targetDoirRef = Interned DOIR static slot identifier.
///   targetDoirType = Interned DOIR static slot pointer type.
///   recordId = Owning `TypeKind.record` type id.
///   vtableKind = `0`=vtable (`_ZTV`/`??_7`), `1`=typeinfo (`_ZTI`), `2`=typeinfo name (`_ZTS`).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(applyCxxVtableSymbolName(state, doir.core.strings.unnamed, doir.core.strings.unnamed, creek.types.invalidType, 0UL));
/// ---
bool applyCxxVtableSymbolName(ref creek.emit_state.EmitState state, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, creek.types.TypeId recordId, ulong vtableKind) @trusted {
	if (targetDoirRef == doir.core.strings.unnamed || recordId == creek.types.invalidType) return true;
	auto block = state.rootBlock;
	immutable effectiveNs = effectiveRecordNamespace(*state.types, recordId);
	immutable emptyStr = emitBpConst(state, block, "");
	immutable nsEnc = emitNamespaceEncoding(state, block, effectiveNs, emptyStr);
	if (nsEnc == doir.core.strings.refused) return false;
	MangleTracker tracker;
	scope(exit) freeMangleTracker(tracker);
	immutable clsEnc = emitRecordClsStem(state, block, recordId, tracker);
	if (clsEnc == doir.core.strings.refused) return false;
	immutable kindConst = emitU64Const(state, block, vtableKind);
	immutable doir.core.strings.StringId[4] vtArgs = [nsEnc, clsEnc, clsEnc, kindConst];
	immutable rawMangled = emitMangleCall(state, block, "machine.cxx_mangle.mangle_vtable", vtArgs[]);
	if (rawMangled == doir.core.strings.refused) return false;
	return applyRetypedWeakComdatName(state, block, targetDoirRef, targetDoirType, rawMangled);
}

/// Descriptor for C++ ABI vague-linkage lambda closure mangling (`CK-Lambda`).
struct CxxLambdaMangleSpec {
	doir.core.strings.StringId targetDoirRef = doir.core.strings.unnamed; /// Emitted DOIR `operator()` function name.
	doir.core.strings.StringId targetDoirType = doir.core.strings.unnamed; /// Emitted DOIR function type name.
	creek.types.TypeId callFnType = creek.types.invalidType; /// Lambda `operator()` `TypeKind.function_` (including leading `Env *self`).
	size_t lambdaIndex = 0; /// 0-based discriminator within the enclosing function or variable initializer.
	size_t ownerNamespace = 0; /// Enclosing namespace when emitted in a global/namespace variable initializer.
	const(char)[] varName; /// Enclosing variable name when emitted outside a function body.
	bool isConst = true; /// True when lambda receiver is `constant Env *`.
	bool isDeducedReturn = true; /// True when lambda return type was omitted/deduced (`auto`).
}

/// Applies Itanium §5.1.7 / MSVC `<lambda_N>` C++ ABI symbol mangling plus weak COMDAT vague linkage (`std.symbols.set_weak` + `std.symbols.set_section_group`) to a lambda `operator()` (`CK-Lambda`).
///
/// Params:
///   state = Emitter state.
///   spec = Lambda mangling descriptor and enclosing scope metadata.
///
/// Returns: True on success, or false on allocation or lowering refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// CxxLambdaMangleSpec spec;
/// assert(applyCxxLambdaMangling(state, spec));
/// ---
bool applyCxxLambdaMangling(ref creek.emit_state.EmitState state, ref const CxxLambdaMangleSpec spec) @trusted {
	if (spec.targetDoirRef == doir.core.strings.unnamed || spec.callFnType == creek.types.invalidType)
		return true;
	auto block = state.rootBlock;
	immutable emptyStr = emitBpConst(state, block, "");
	if (emptyStr == doir.core.strings.refused) return false;

	doir.core.strings.StringId enclosingEnc = emptyStr;
	size_t nsForCall = spec.ownerNamespace;
	if (fp.string.size(state.enclosingFn.cName) > 0 && state.enclosingFn.fnType != creek.types.invalidType) {
		enclosingEnc = emitEnclosingFunctionMangle(state, block, emptyStr);
		if (enclosingEnc == doir.core.strings.refused) return false;
		nsForCall = 0;
	}
	immutable nsEnc = emitNamespaceEncoding(state, block, nsForCall, emptyStr);
	if (nsEnc == doir.core.strings.refused) return false;

	MangleTracker tracker;
	scope(exit) freeMangleTracker(tracker);
	const fnInfo = creek.types.typeOf(*state.types, spec.callFnType);
	immutable paramFlags = MangleEmitFlags(true, true, true);
	doir.core.strings.StringId paramsAcc = emptyStr;
	bool skippedSelf = false;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		if (!skippedSelf) { skippedSelf = true; continue; }
		paramsAcc = appendMangledParam(state, block, paramsAcc, fnInfo.parameters[index], emptyStr, null, null, tracker, paramFlags, 0);
		if (paramsAcc == doir.core.strings.refused) return false;
	}

	immutable varStr = emitBpConst(state, block, spec.varName);
	immutable varLen = emitU64Const(state, block, cast(ulong) spec.varName.length);
	immutable lamIdx = emitU64Const(state, block, cast(ulong) spec.lambdaIndex);
	immutable constFlag = emitU64Const(state, block, spec.isConst ? 1UL : 0UL);
	immutable deducedFlag = emitU64Const(state, block, spec.isDeducedReturn ? 1UL : 0UL);
	immutable varFlag = emitU64Const(state, block, fnInfo.variadic == creek.types.VariadicKind.variadic ? 1UL : 0UL);
	immutable doir.core.strings.StringId[9] lamArgs = [enclosingEnc, nsEnc, varStr, varLen, lamIdx, paramsAcc, constFlag, deducedFlag, varFlag];
	immutable rawMangled = emitMangleCall(state, block, "machine.cxx_mangle.mangle_lambda_call", lamArgs[]);
	if (rawMangled == doir.core.strings.refused) return false;
	return applyRetypedWeakComdatName(state, block, spec.targetDoirRef, spec.targetDoirType, rawMangled);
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
///   receiverExprNode = Optional receiver CST entity for RAII destructor discharge tracking.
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
UfcsOutcome tryEmitUfcsCall(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, ecrs.registry.EntityId memberSuffix, ecrs.registry.EntityId callSuffix, MemberAccessKind isArrow, size_t depth, ref creek.emit_state.EmittedValue resultOut, ecrs.registry.EntityId receiverExprNode = ecrs.registry.invalidEntity) @trusted {
	resultOut = creek.emit_state.EmittedValue.init;
	if (memberSuffix == ecrs.registry.invalidEntity || callSuffix == ecrs.registry.invalidEntity || state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek)
		return UfcsOutcome.notApplicable;

	immutable qualNode = creek.emit_types.findDirectChild(state, memberSuffix, state.grammar.rules.qualifiedMemberName);
	if (qualNode != ecrs.registry.invalidEntity)
		return emitQualifiedUfcsCall(state, receiver, qualNode, callSuffix, isArrow, depth, resultOut, receiverExprNode);

	fp.string.String opMemberOwned;
	scope(exit) fp.string.free(opMemberOwned);
	const(char)[] memberName;
	immutable opFnNode = creek.emit_types.findDirectChild(state, memberSuffix, state.grammar.rules.operatorFunctionId);
	if (opFnNode != ecrs.registry.invalidEntity) {
		if (!creek.emit_operator.extractOperatorFunctionIdName(state, opFnNode, opMemberOwned))
			return UfcsOutcome.notApplicable;
		memberName = fp.string.slice(opMemberOwned);
	} else {
		immutable identNode = creek.emit_types.findMemberIdent(state, memberSuffix);
		memberName = creek.emit_types.extractIdentifierText(state, identNode);
	}
	if (memberName.length == 0 || receiverHasDirectField(state, receiver.typeId, isArrow == MemberAccessKind.arrow, memberName))
		return UfcsOutcome.notApplicable;

	creek.types.PromotedFieldPath usingPath;
	creek.types.TypeId outerRecordId = creek.types.invalidType;
	auto fnSym = resolveUfcsFunctionWithUsing(state, receiver.typeId, memberName, isArrow == MemberAccessKind.arrow, outerRecordId, usingPath);
	if (fnSym is null) return state.failed ? UfcsOutcome.failed : UfcsOutcome.notApplicable;

	creek.emit_state.EmittedValue effectiveReceiver = receiver;
	auto effectiveAccess = isArrow;
	if (usingPath.stepCount > 0) {
		immutable recvIsPtr = creek.types.typeOf(*state.types, receiver.typeId).kind == creek.types.TypeKind.pointer;
		immutable projAccess = recvIsPtr ? MemberAccessKind.arrow : MemberAccessKind.dot;
		immutable projected = creek.emit_expr.emitProjectUsingPath(state, receiver, outerRecordId, usingPath.steps[0 .. usingPath.stepCount], projAccess, creek.emit_expr.ProjectionTarget.usingReceiver);
		if (!projected.valid) return UfcsOutcome.failed;
		wrapProjectedReceiverForUfcs(state, recvIsPtr, isArrow, projected, effectiveReceiver, effectiveAccess);
	}
	return dispatchResolvedUfcsCall(state, *fnSym, effectiveReceiver, effectiveAccess, callSuffix, receiverExprNode, depth, resultOut);
}

private UfcsOutcome emitQualifiedUfcsCall(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, ecrs.registry.EntityId qualNode, ecrs.registry.EntityId callSuffix, MemberAccessKind isArrow, size_t depth, ref creek.emit_state.EmittedValue resultOut, ecrs.registry.EntityId receiverExprNode) @trusted {
	const qualText = creek.emit_types.extractIdentifierText(state, qualNode);
	if (qualText.length == 0) return UfcsOutcome.failed;
	const builtinLeaf = matchCreekBuiltinLeaf(state, qualText);
	if (builtinLeaf == "length") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) lenArgs;
		scope(exit) fp.dynarray.free(lenArgs);
		collectArgNodes(state, callSuffix, lenArgs, 0);
		if (fp.dynarray.size(lenArgs) != 0) {
			cast(void) creek.emit_state.failEmit(state, "UFCS `creek::length()` takes no arguments");
			return UfcsOutcome.failed;
		}
		resultOut = creek.emit_slice.emitLengthOfEmittedValue(state, receiver);
		return resultOut.valid ? UfcsOutcome.matched : UfcsOutcome.failed;
	}
	if (builtinLeaf == "pointer") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) ptrArgs;
		scope(exit) fp.dynarray.free(ptrArgs);
		collectArgNodes(state, callSuffix, ptrArgs, 0);
		if (fp.dynarray.size(ptrArgs) != 0) {
			cast(void) creek.emit_state.failEmit(state, "UFCS `creek::pointer()` takes no arguments");
			return UfcsOutcome.failed;
		}
		resultOut = creek.emit_slice.emitPointerOfEmittedValue(state, receiver);
		return resultOut.valid ? UfcsOutcome.matched : UfcsOutcome.failed;
	}
	if (builtinLeaf == "field") {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fieldArgs;
		scope(exit) fp.dynarray.free(fieldArgs);
		collectArgNodes(state, callSuffix, fieldArgs, 0);
		if (fp.dynarray.size(fieldArgs) != 1) {
			cast(void) creek.emit_state.failEmit(state, "UFCS `creek::field(f)` expects one field handle argument");
			return UfcsOutcome.failed;
		}
		resultOut = creek.emit_reflect.emitCreekFieldAccess(state, receiver, fieldArgs[0], isArrow);
		return resultOut.valid ? UfcsOutcome.matched : UfcsOutcome.failed;
	}
	auto fnSym = creek.emit_state.lookupSymbol(state, qualText);
	if (state.failed) return UfcsOutcome.failed;
	if (fnSym is null || !isUfcsCallableKind(fnSym.kind)) {
		cast(void) creek.emit_state.failEmit(state, "unknown function in qualified UFCS call");
		return UfcsOutcome.failed;
	}
	creek.emit_state.EmittedValue effectiveReceiver = receiver;
	auto effectiveAccess = isArrow;
	creek.types.TypeId outerRecord = creek.types.invalidType;
	creek.types.PromotedFieldPath usingPath;
	if (findQualifiedUsingProjection(state, receiver.typeId, isArrow == MemberAccessKind.arrow, *fnSym, outerRecord, usingPath)) {
		immutable recvIsPtr = creek.types.typeOf(*state.types, receiver.typeId).kind == creek.types.TypeKind.pointer;
		immutable projAccess = recvIsPtr ? MemberAccessKind.arrow : MemberAccessKind.dot;
		immutable projected = creek.emit_expr.emitProjectUsingPath(state, receiver, outerRecord, usingPath.steps[0 .. usingPath.stepCount], projAccess, creek.emit_expr.ProjectionTarget.usingReceiver);
		if (!projected.valid) return UfcsOutcome.failed;
		wrapProjectedReceiverForUfcs(state, recvIsPtr, isArrow, projected, effectiveReceiver, effectiveAccess);
	}
	return dispatchResolvedUfcsCall(state, *fnSym, effectiveReceiver, effectiveAccess, callSuffix, receiverExprNode, depth, resultOut);
}

private bool findQualifiedUsingProjection(ref const creek.emit_state.EmitState state, creek.types.TypeId receiverType, bool isArrow, ref const creek.emit_state.SymbolEntry fnSym, ref creek.types.TypeId outerRecordOut, ref creek.types.PromotedFieldPath pathOut) {
	outerRecordOut = creek.types.invalidType;
	pathOut = creek.types.PromotedFieldPath.init;
	if (fnSym.ownerNamespace == 0 || fnSym.ownerNamespace >= fp.dynarray.size(state.namespaces)) return false;
	immutable targetRec = state.namespaces[fnSym.ownerNamespace].ownerTypeId;
	if (targetRec == creek.types.invalidType || creek.types.typeOf(*state.types, targetRec).kind != creek.types.TypeKind.record)
		return false;
	creek.types.TypeId recId = receiverType;
	if (isArrow && creek.types.typeOf(*state.types, recId).kind == creek.types.TypeKind.pointer)
		recId = creek.types.typeOf(*state.types, recId).inner;
	if (recId == targetRec || creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.record)
		return false;
	creek.types.TypeId[creek.types.PromotedFieldPath.maxDepth] visited;
	if (!findUsingPathToRecord(*state.types, recId, targetRec, visited[], 0, pathOut)) return false;
	outerRecordOut = recId;
	return pathOut.stepCount > 0;
}

private creek.emit_state.EmittedValue wrapProjectedLvalueAsPtr(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue projected) {
	ubyte quals = 0;
	if (projected.isConst) quals |= cast(ubyte) creek.types.PointerQualifiers.const_;
	if (projected.isVolatile) quals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
	if (projected.isAtomic) quals |= cast(ubyte) creek.types.PointerQualifiers.atomic_;
	immutable ptrType = creek.types.makePointer(*state.types, projected.typeId, cast(creek.types.PointerQualifiers) quals);
	return creek.emit_state.EmittedValue(projected.doirName, ptrType, false, false, true);
}

private void wrapProjectedReceiverForUfcs(ref creek.emit_state.EmitState state, bool origRecvWasPtr, MemberAccessKind origAccess, const creek.emit_state.EmittedValue projected, ref creek.emit_state.EmittedValue effReceiverOut, ref MemberAccessKind effAccessOut) {
	if (origRecvWasPtr) {
		effReceiverOut = wrapProjectedLvalueAsPtr(state, projected);
		effAccessOut = MemberAccessKind.arrow;
	} else {
		effReceiverOut = projected;
		effAccessOut = origAccess;
	}
}

// bounded: `PromotedFieldPath.maxDepth`, finding a unique `using` field chain to target record type `targetRec`
private bool findUsingPathToRecord(ref const creek.types.TypeTable types, creek.types.TypeId recordId, creek.types.TypeId targetRec, creek.types.TypeId[] visited, size_t depth, ref creek.types.PromotedFieldPath pathOut) {
	pathOut = creek.types.PromotedFieldPath.init;
	if (depth >= creek.types.PromotedFieldPath.maxDepth || recordId == creek.types.invalidType) return false;
	foreach (seen; visited[0 .. depth])
		if (seen == recordId) return false;
	visited[depth] = recordId;

	bool foundOne = false;
	const fieldCount = fp.dynarray.size(creek.types.typeOf(types, recordId).fields);
	foreach (fieldPos; 0 .. fieldCount) {
		const field = creek.types.typeOf(types, recordId).fields[fieldPos];
		if (!field.isUsing) continue;
		immutable subRec = creek.types.usingTargetRecord(types, field.fieldType);
		if (subRec == creek.types.invalidType) continue;
		creek.types.PromotedFieldPath subPath;
		bool matched = false;
		if (subRec == targetRec) {
			subPath.leafRecordId = targetRec;
			subPath.status = creek.types.FieldLookupStatus.found;
			matched = true;
		} else {
			matched = findUsingPathToRecord(types, subRec, targetRec, visited, depth + 1, subPath);
			if (subPath.status == creek.types.FieldLookupStatus.ambiguous) {
				pathOut.status = creek.types.FieldLookupStatus.ambiguous;
				return false;
			}
		}
		if (!matched) continue;
		if (foundOne) {
			pathOut = creek.types.PromotedFieldPath.init;
			pathOut.status = creek.types.FieldLookupStatus.ambiguous;
			return false;
		}
		if (subPath.stepCount + 1 > creek.types.PromotedFieldPath.maxDepth) continue;
		pathOut.steps[0] = fieldPos;
		foreach (stepPos; 0 .. subPath.stepCount)
			pathOut.steps[stepPos + 1] = subPath.steps[stepPos];
		pathOut.stepCount = subPath.stepCount + 1;
		pathOut.leafRecordId = targetRec;
		pathOut.status = creek.types.FieldLookupStatus.found;
		foundOne = true;
	}
	return foundOne;
}

private UfcsOutcome dispatchResolvedUfcsCall(ref creek.emit_state.EmitState state, ref creek.emit_state.SymbolEntry fnSym, const creek.emit_state.EmittedValue effectiveReceiver, MemberAccessKind effectiveAccess, ecrs.registry.EntityId callSuffix, ecrs.registry.EntityId receiverExprNode, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (fnSym.isDeprecated && state.warnings.wDeprecated) {
		fp.string.String depMsg;
		scope(exit) fp.string.free(depMsg);
		cast(void) fp.string.append(depMsg, "use of deprecated declaration `", fp.string.slice(fnSym.name), "` [-Wdeprecated-declarations]");
		creek.emit_state.emitWarning(state, fp.string.slice(depMsg));
	}
	if (fnSym.kind == creek.emit_state.SymbolKind.overloadSet) {
		resultOut = creek.emit_overload.emitUfcsOverloadSetCall(state, fnSym.overloadSetIndex, effectiveReceiver, effectiveAccess, callSuffix, depth + 1, receiverExprNode);
		return resultOut.valid ? UfcsOutcome.matched : UfcsOutcome.failed;
	}
	if (fnSym.kind != creek.emit_state.SymbolKind.templateFunction && !creek.emit_state.materializeExternSymbol(state, fnSym))
		return UfcsOutcome.failed;
	immutable fnTypeId = fnSym.typeId;
	if (creek.types.typeOf(*state.types, fnTypeId).kind != creek.types.TypeKind.function_) return UfcsOutcome.notApplicable;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extraNodes;
	scope(exit) fp.dynarray.free(extraNodes);
	collectArgNodes(state, callSuffix, extraNodes, 0);

	if (fnSym.isCxxVirtual) {
		immutable virtAccess = effectiveAccess == MemberAccessKind.arrow ? creek.emit_cxx.VirtualAccessKind.arrow : creek.emit_cxx.VirtualAccessKind.dot;
		immutable vOut = creek.emit_cxx.tryEmitVirtualMethodCall(state, fnSym, effectiveReceiver, virtAccess, fp.dynarray.slice(extraNodes), depth + 1, resultOut);
		if (vOut == creek.emit_cxx.VirtualDispatchOutcome.failed) return UfcsOutcome.failed;
		if (vOut == creek.emit_cxx.VirtualDispatchOutcome.matched) {
			creek.emit_cxx.recordRaiiDestructorCall(state, fnSym, receiverExprNode);
			if (!resultOut.isLvalue) creek.emit_cxx.warnUnnamedRaiiTemporary(state, resultOut.typeId);
			return UfcsOutcome.matched;
		}
	}
	creek.emit_state.EmittedValue firstArg;
	if (!prepareUfcsReceiverArg(state, effectiveReceiver, fnTypeId, effectiveAccess, firstArg))
		return UfcsOutcome.failed;
	if (fnSym.kind == creek.emit_state.SymbolKind.templateFunction) {
		resultOut = creek.emit_comptime.emitTemplateFunctionCall(state, fnSym, &firstArg, fp.dynarray.slice(extraNodes), depth + 1);
		if (resultOut.valid) {
			resultOut = creek.emit_cxx.applyCxxRefReturn(state, resultOut);
			if (!resultOut.isLvalue) creek.emit_cxx.warnUnnamedRaiiTemporary(state, resultOut.typeId);
		}
		return resultOut.valid ? UfcsOutcome.matched : UfcsOutcome.failed;
	}
	immutable calleeId = doir.core.strings.intern(*state.strings, fp.string.slice(fnSym.doirName));
	resultOut = creek.types.isParameterizedFunction(*state.types, fnTypeId)
		? emitParameterizedUfcsCall(state, calleeId, fnTypeId, firstArg, fp.dynarray.slice(extraNodes), depth + 1, fnSym.defaultSetIndex)
		: emitPlainUfcsCall(state, calleeId, fnTypeId, fnSym.cxxSpecialKind, firstArg, fp.dynarray.slice(extraNodes), depth + 1, fnSym.defaultSetIndex);
	if (resultOut.valid) {
		if (fnSym.isNoreturn)
			state.blockTerminated = true;
		creek.emit_cxx.recordRaiiDestructorCall(state, fnSym, receiverExprNode);
		resultOut = creek.emit_cxx.applyCxxRefReturn(state, resultOut);
		resultOut.isNodiscard = !resultOut.isVoid && (fnSym.isNodiscard || creek.types.typeOf(*state.types, resultOut.typeId).isNodiscard);
		if (!resultOut.isLvalue) creek.emit_cxx.warnUnnamedRaiiTemporary(state, resultOut.typeId);
	}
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
	immutable qualNode = creek.emit_types.findDirectChild(state, memberSuffix, state.grammar.rules.qualifiedMemberName);
	if (qualNode != ecrs.registry.invalidEntity) {
		const qualText = creek.emit_types.extractIdentifierText(state, qualNode);
		const builtinLeaf = matchCreekBuiltinLeaf(state, qualText);
		if (builtinLeaf == "length")
			return creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		if (builtinLeaf == "pointer")
			return creek.emit_slice.inferPointerOfType(state, receiverType);
		if (builtinLeaf == "field") {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fieldArgs;
			scope(exit) fp.dynarray.free(fieldArgs);
			collectArgNodes(state, callSuffix, fieldArgs, 0);
			return fp.dynarray.size(fieldArgs) == 1 ? creek.emit_reflect.inferCreekFieldType(state, fieldArgs[0]) : creek.types.invalidType;
		}
		const fnSym = creek.emit_state.lookupSymbol(state, qualText);
		if (fnSym is null || !isUfcsCallableKind(fnSym.kind)) return creek.types.invalidType;
		creek.types.TypeId outerRec = creek.types.invalidType;
		creek.types.PromotedFieldPath usingPath;
		immutable hasUsing = findQualifiedUsingProjection(state, receiverType, accessKind == MemberAccessKind.arrow, *fnSym, outerRec, usingPath);
		immutable recvIsPtr = creek.types.typeOf(*state.types, receiverType).kind == creek.types.TypeKind.pointer;
		immutable effRec = hasUsing
			? (recvIsPtr ? creek.types.makePointer(*state.types, usingPath.leafRecordId, creek.types.typeOf(*state.types, receiverType).pointerQuals) : usingPath.leafRecordId)
			: receiverType;
		immutable projectedPtr = hasUsing && recvIsPtr;
		immutable effAcc = projectedPtr ? MemberAccessKind.arrow : accessKind;
		return inferResolvedUfcsReturn(state, *fnSym, effRec, effAcc, callSuffix, depth);
	}
	fp.string.String opMemberOwned;
	scope(exit) fp.string.free(opMemberOwned);
	const(char)[] memberName;
	immutable opFnNode = creek.emit_types.findDirectChild(state, memberSuffix, state.grammar.rules.operatorFunctionId);
	if (opFnNode != ecrs.registry.invalidEntity) {
		if (!creek.emit_operator.extractOperatorFunctionIdName(state, opFnNode, opMemberOwned))
			return creek.types.invalidType;
		memberName = fp.string.slice(opMemberOwned);
	} else {
		immutable identNode = creek.emit_types.findMemberIdent(state, memberSuffix);
		memberName = creek.emit_types.extractIdentifierText(state, identNode);
	}
	if (memberName.length == 0 || receiverHasDirectField(state, receiverType, accessKind == MemberAccessKind.arrow, memberName))
		return creek.types.invalidType;
	creek.types.PromotedFieldPath usingPath;
	creek.types.TypeId outerRecordId = creek.types.invalidType;
	const fnSym = resolveUfcsFunctionWithUsing(state, receiverType, memberName, accessKind == MemberAccessKind.arrow, outerRecordId, usingPath);
	if (fnSym is null) return creek.types.invalidType;
	immutable recvIsPtr = creek.types.typeOf(*state.types, receiverType).kind == creek.types.TypeKind.pointer;
	immutable effectiveReceiverType = usingPath.stepCount > 0
		? (recvIsPtr ? creek.types.makePointer(*state.types, usingPath.leafRecordId, creek.types.typeOf(*state.types, receiverType).pointerQuals) : usingPath.leafRecordId)
		: receiverType;
	immutable projectedPtr = usingPath.stepCount > 0 && recvIsPtr;
	immutable effectiveAccess = projectedPtr ? MemberAccessKind.arrow : accessKind;
	return inferResolvedUfcsReturn(state, *fnSym, effectiveReceiverType, effectiveAccess, callSuffix, depth);
}

private creek.types.TypeId inferResolvedUfcsReturn(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry fnSym, creek.types.TypeId effectiveReceiverType, MemberAccessKind effectiveAccess, ecrs.registry.EntityId callSuffix, size_t depth) @trusted {
	if (fnSym.kind == creek.emit_state.SymbolKind.overloadSet)
		return creek.emit_overload.inferOverloadSetCallType(state, fnSym.overloadSetIndex, &effectiveReceiverType, effectiveAccess, callSuffix, depth + 1);
	if (creek.types.typeOf(*state.types, fnSym.typeId).kind != creek.types.TypeKind.function_)
		return creek.types.invalidType;
	if (fnSym.kind == creek.emit_state.SymbolKind.templateFunction)
		return creek.emit_comptime.inferTemplateFunctionCallType(state, fnSym, &effectiveReceiverType, callSuffix, depth + 1, effectiveAccess);
	if (!creek.types.isParameterizedFunction(*state.types, fnSym.typeId))
		return creek.emit_cxx.unwrapCxxRefReturnType(*state.types, creek.types.typeOf(*state.types, fnSym.typeId).inner);
	return creek.emit_cxx.unwrapCxxRefReturnType(*state.types, inferParameterizedUfcsReturn(state, fnSym.typeId, effectiveReceiverType, callSuffix, depth + 1, fnSym.defaultSetIndex));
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
	bool rooted = false;
	if (fp.string.startsWith(pathText, "::")) {
		cursor = 0;
		pos = 2;
		rooted = true;
	}
	bool isFirst = true;
	while (pos < pathText.length) {
		immutable end = findNextTopLevelColon(pathText, pos);
		const segment = pathText[pos .. end];
		if (segment.length == 0) {
			cast(void) creek.emit_state.failEmit(state, "empty segment in `namespace` path");
			return fp.pointer.notFound;
		}
		immutable existing = resolveNamespaceSegment(state, cursor, segment, isFirst, rooted);
		if (existing != fp.pointer.notFound && (state.namespaces[existing].ownerTypeId != creek.types.invalidType || state.namespaces[existing].parentIndex == cursor))
			cursor = existing;
		else
			cursor = getOrCreateNamespace(state, cursor, segment);
		if (cursor == fp.pointer.notFound) return fp.pointer.notFound;
		isFirst = false;
		pos = end < pathText.length ? end + 2 : pathText.length;
	}
	return cursor;
}

private bool buildNamespacePaths(ref const creek.emit_state.EmitState state, size_t parentIdx, const(char)[] segment, ref fp.string.String doirSeg, ref creek.emit_state.NamespaceEntry created) {
	if (parentIdx == 0 && state.isCreekModule && fp.string.size(state.modulePrefix) > 0) {
		const modPrefixed = fp.string.joined(fp.string.slice(state.modulePrefix), "_", fp.string.slice(doirSeg));
		if (modPrefixed.isNull) return false;
		fp.string.free(doirSeg);
		doirSeg = cast(fp.string.String) modPrefixed.get;
	} else if (parentIdx != 0 && fp.string.size(state.namespaces[parentIdx].doirPath) == 0) {
		const flatPrefixed = fp.string.joined(fp.string.slice(state.namespaces[parentIdx].name), "_", fp.string.slice(doirSeg));
		if (flatPrefixed.isNull) return false;
		fp.string.free(doirSeg);
		doirSeg = cast(fp.string.String) flatPrefixed.get;
	}
	const fullOpt = parentIdx == 0
		? fp.string.clone(segment)
		: fp.string.joined(fp.string.slice(state.namespaces[parentIdx].fullPath), "::", segment);
	const parentDoir = parentIdx == 0 ? cast(const(char)[]) null : fp.string.slice(state.namespaces[parentIdx].doirPath);
	const doirOpt = parentDoir.length > 0
		? fp.string.joined(parentDoir, ".", fp.string.slice(doirSeg))
		: fp.string.clone(fp.string.slice(doirSeg));
	if (fullOpt.isNull || doirOpt.isNull) {
		if (!fullOpt.isNull) { auto owned = cast(fp.string.String) fullOpt.get; fp.string.free(owned); }
		if (!doirOpt.isNull) { auto owned = cast(fp.string.String) doirOpt.get; fp.string.free(owned); }
		return false;
	}
	created.fullPath = cast(fp.string.String) fullOpt.get;
	created.doirPath = cast(fp.string.String) doirOpt.get;
	return true;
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
	if (!buildNamespacePaths(state, parentIdx, segment, doirSeg, created)) {
		fp.string.free(created.name);
		return fp.pointer.notFound;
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

private size_t findNextTopLevelColon(const(char)[] pathText, size_t start) @safe {
	size_t cursor = start;
	size_t parenDepth = 0;
	while (cursor < pathText.length) {
		if (pathText[cursor] == '(') ++parenDepth;
		else if (pathText[cursor] == ')' && parenDepth > 0) --parenDepth;
		else if (parenDepth == 0 && cursor + 1 < pathText.length && pathText[cursor] == ':' && pathText[cursor + 1] == ':')
			return cursor;
		++cursor;
	}
	return pathText.length;
}

private size_t resolveTypeSegmentNamespace(ref creek.emit_state.EmitState state, size_t cursor, const(char)[] segment, bool isFirst, bool rooted) @trusted {
	if (fp.string.contains(segment, "(")) {
		creek.types.TypeId resolvedType = creek.types.invalidType;
		if (!isFirst && cursor < fp.dynarray.size(state.namespaces)) {
			const parentPath = fp.string.slice(state.namespaces[cursor].fullPath);
			if (parentPath.length > 0 && !fp.string.contains(parentPath, "(")) {
				fp.string.String qualBuf;
				scope(exit) fp.string.free(qualBuf);
				if (fp.string.concatenate(qualBuf, "::") && fp.string.concatenate(qualBuf, parentPath)
					&& fp.string.concatenate(qualBuf, "::") && fp.string.concatenate(qualBuf, segment))
				{
					resolvedType = parseStandaloneTypeText(state, fp.string.slice(qualBuf));
				}
			}
		}
		if (resolvedType == creek.types.invalidType) {
			immutable savedNs = state.currentNamespace;
			if (!isFirst) state.currentNamespace = cursor;
			else if (rooted) state.currentNamespace = 0;
			scope(exit) state.currentNamespace = savedNs;
			resolvedType = parseStandaloneTypeText(state, segment);
		}
		if (resolvedType == creek.types.invalidType) return fp.pointer.notFound;
		immutable tns = creek.emit_state.lookupTypeNamespace(state, resolvedType);
		return tns != 0 ? tns : fp.pointer.notFound;
	}
	creek.types.TypeId targetType = creek.types.invalidType;
	if (isFirst) {
		if (rooted) {
			targetType = findTypedefInRootFrame(state, segment);
			if (targetType == creek.types.invalidType) targetType = findTagInRootFrame(state, segment);
		} else {
			targetType = creek.emit_state.lookupTypedef(state, segment);
			if (targetType == creek.types.invalidType) targetType = creek.emit_state.lookupTag(state, segment);
		}
	} else {
		targetType = findTypedefInNamespace(state, cursor, segment);
		if (targetType == creek.types.invalidType) targetType = findTagInNamespace(state, cursor, segment);
	}
	if (targetType == creek.types.invalidType) return fp.pointer.notFound;
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, targetType);
	return typeNs != 0 ? typeNs : fp.pointer.notFound;
}

private size_t resolveNamespaceSegment(ref creek.emit_state.EmitState state, size_t cursor, const(char)[] segment, bool isFirst, bool rooted) {
	if (segment.length == 0) return fp.pointer.notFound;
	if (isFirst && segment == "creek" && !state.stdlibLoaded)
		cast(void) creek.emit_slice.ensureCreekStdlibLoaded(state);
	if (fp.string.contains(segment, "("))
		return resolveTypeSegmentNamespace(state, cursor, segment, isFirst, rooted);
	immutable direct = isFirst
		? (rooted ? findChildNamespace(state, 0, segment) : resolveFirstNamespaceSegment(state, segment))
		: findChildNamespace(state, cursor, segment);
	if (direct != fp.pointer.notFound) return direct;
	return resolveTypeSegmentNamespace(state, cursor, segment, isFirst, rooted);
}

private size_t resolveNamespacePath(ref creek.emit_state.EmitState state, const(char)[] pathText) {
	if (pathText.length == 0) return fp.pointer.notFound;
	bool rooted = false;
	size_t pos = 0;
	if (fp.string.startsWith(pathText, "::")) {
		rooted = true;
		pos = 2;
	}
	immutable firstEnd = findNextTopLevelColon(pathText, pos);
	const firstSeg = pathText[pos .. firstEnd];
	if (firstSeg.length == 0) return fp.pointer.notFound;

	size_t cursor = resolveNamespaceSegment(state, 0, firstSeg, true, rooted);
	if (cursor == fp.pointer.notFound) return fp.pointer.notFound;

	pos = firstEnd < pathText.length ? firstEnd + 2 : pathText.length;
	while (pos < pathText.length) {
		immutable end = findNextTopLevelColon(pathText, pos);
		const segment = pathText[pos .. end];
		cursor = resolveNamespaceSegment(state, cursor, segment, false, false);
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
	immutable firstEnd = findNextTopLevelColon(pathText, pos);
	const firstSeg = pathText[pos .. firstEnd];
	if (firstSeg.length == 0) return fp.pointer.notFound;

	size_t cursor = resolveNamespaceSegment(state, 0, firstSeg, true, rooted);
	if (cursor == fp.pointer.notFound) return fp.pointer.notFound;

	pos = firstEnd < pathText.length ? firstEnd + 2 : pathText.length;
	while (pos < pathText.length) {
		immutable end = findNextTopLevelColon(pathText, pos);
		const segment = pathText[pos .. end];
		if (state.namespaces[cursor].isDoirPassthrough)
			cursor = getOrCreatePassthroughChild(state, cursor, segment);
		else
			cursor = resolveNamespaceSegment(state, cursor, segment, false, false);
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
	size_t parenDepth = 0;
	for (size_t index = 0; index < pathText.length; ++index) {
		if (pathText[index] == '(') ++parenDepth;
		else if (pathText[index] == ')' && parenDepth > 0) --parenDepth;
		else if (parenDepth == 0 && index + 1 < pathText.length && pathText[index] == ':' && pathText[index + 1] == ':') {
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
	if (creek.emit_state.isNamespaceDeclScope(state)) {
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

private bool registerUsingBinding(ref creek.emit_state.EmitState state, const(char)[] leafName, size_t targetNs) {
	const copy = fp.string.clone(leafName);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory registering `using` binding");
	auto entry = creek.emit_state.UsingBinding(cast(fp.string.String) copy.get, targetNs);
	if (creek.emit_state.isNamespaceDeclScope(state)) {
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
	if (nsIdx < fp.dynarray.size(state.namespaces)
		&& isBuiltinCreekLeaf(fp.string.slice(state.namespaces[nsIdx].fullPath), name))
		return true;
	return findSymbolInNamespace(state, nsIdx, name) !is null
		|| findTypedefInNamespace(state, nsIdx, name) != creek.types.invalidType
		|| findTagInNamespace(state, nsIdx, name) != creek.types.invalidType;
}

private creek.emit_state.SymbolEntry* findSymbolInRootFrame(ref creek.emit_state.EmitState state, const(char)[] name) {
	if (fp.dynarray.size(state.scopes) == 0) return null;
	auto rootFrame = &state.scopes[0];
	immutable foundIndex = creek.emit_state.findNamedEntryIndex(fp.dynarray.slice(rootFrame.symbols), rootFrame.symbolIndex, name);
	return foundIndex != fp.pointer.notFound ? &rootFrame.symbols[foundIndex] : null;
}

private creek.types.TypeId findTypedefInRootFrame(ref const creek.emit_state.EmitState state, const(char)[] name) {
	if (fp.dynarray.size(state.scopes) == 0) return creek.types.invalidType;
	const rootFrame = &fp.dynarray.slice(state.scopes)[0];
	immutable foundIndex = creek.emit_state.findNamedEntryIndex(fp.dynarray.slice(rootFrame.typedefs), rootFrame.typedefIndex, name);
	return foundIndex != fp.pointer.notFound ? rootFrame.typedefs[foundIndex].typeId : creek.types.invalidType;
}

private creek.types.TypeId findTagInRootFrame(ref const creek.emit_state.EmitState state, const(char)[] name) {
	if (fp.dynarray.size(state.scopes) == 0) return creek.types.invalidType;
	const rootFrame = &fp.dynarray.slice(state.scopes)[0];
	immutable foundIndex = creek.emit_state.findNamedEntryIndex(fp.dynarray.slice(rootFrame.tags), rootFrame.tagIndex, name);
	return foundIndex != fp.pointer.notFound ? rootFrame.tags[foundIndex].typeId : creek.types.invalidType;
}

private creek.emit_state.SymbolEntry* findSymbolInNamespaceDirect(ref creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	if (nsIdx == 0) return findSymbolInRootFrame(state, name);
	if (nsIdx >= fp.dynarray.size(state.namespaces)) return null;
	auto nsPtr = &state.namespaces[nsIdx];
	immutable foundIndex = creek.emit_state.findNamedEntryIndex(fp.dynarray.slice(nsPtr.symbols), nsPtr.symbolIndex, name);
	return foundIndex != fp.pointer.notFound ? &nsPtr.symbols[foundIndex] : null;
}

private creek.types.TypeId findTypedefInNamespaceDirect(ref const creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	if (nsIdx == 0) return findTypedefInRootFrame(state, name);
	if (nsIdx >= fp.dynarray.size(state.namespaces)) return creek.types.invalidType;
	const nsPtr = &fp.dynarray.slice(state.namespaces)[nsIdx];
	immutable foundIndex = creek.emit_state.findNamedEntryIndex(fp.dynarray.slice(nsPtr.typedefs), nsPtr.typedefIndex, name);
	return foundIndex != fp.pointer.notFound ? nsPtr.typedefs[foundIndex].typeId : creek.types.invalidType;
}

private creek.types.TypeId findTagInNamespaceDirect(ref const creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	if (nsIdx == 0) return findTagInRootFrame(state, name);
	if (nsIdx >= fp.dynarray.size(state.namespaces)) return creek.types.invalidType;
	const nsPtr = &fp.dynarray.slice(state.namespaces)[nsIdx];
	immutable foundIndex = creek.emit_state.findNamedEntryIndex(fp.dynarray.slice(nsPtr.tags), nsPtr.tagIndex, name);
	return foundIndex != fp.pointer.notFound ? nsPtr.tags[foundIndex].typeId : creek.types.invalidType;
}

// bounded: `PromotedFieldPath.maxDepth`, walking `using` record fields to resolve promoted symbols
private creek.emit_state.SymbolEntry* findSymbolViaUsingFields(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, const(char)[] name, bool callablesOnly, creek.types.TypeId[] visited, size_t depth, ref creek.types.PromotedFieldPath pathOut) {
	pathOut = creek.types.PromotedFieldPath.init;
	if (depth >= creek.types.PromotedFieldPath.maxDepth || recordId == creek.types.invalidType) return null;
	foreach (seen; visited[0 .. depth])
		if (seen == recordId) return null;
	visited[depth] = recordId;

	creek.emit_state.SymbolEntry* found = null;
	const fieldCount = fp.dynarray.size(creek.types.typeOf(*state.types, recordId).fields);
	foreach (fieldPos; 0 .. fieldCount) {
		const field = creek.types.typeOf(*state.types, recordId).fields[fieldPos];
		if (!field.isUsing) continue;
		immutable subRecord = creek.types.usingTargetRecord(*state.types, field.fieldType);
		if (subRecord == creek.types.invalidType) continue;
		immutable subNs = creek.emit_state.lookupTypeNamespace(state, subRecord);
		creek.emit_state.SymbolEntry* candidate = null;
		creek.types.PromotedFieldPath subPath;
		if (subNs != 0) {
			auto directSym = findSymbolInNamespaceDirect(state, subNs, name);
			if (directSym !is null && (!callablesOnly || isUfcsCallableKind(directSym.kind))) {
				candidate = directSym;
				subPath.leafRecordId = subRecord;
				subPath.status = creek.types.FieldLookupStatus.found;
			}
		}
		if (candidate is null) {
			candidate = findSymbolViaUsingFields(state, subRecord, name, callablesOnly, visited, depth + 1, subPath);
			if (subPath.status == creek.types.FieldLookupStatus.ambiguous) {
				pathOut.status = creek.types.FieldLookupStatus.ambiguous;
				return null;
			}
		}
		if (candidate is null) continue;
		if (found !is null) {
			pathOut.status = creek.types.FieldLookupStatus.ambiguous;
			return null;
		}
		if (subPath.stepCount + 1 > creek.types.PromotedFieldPath.maxDepth) continue;
		pathOut.steps[0] = fieldPos;
		foreach (stepPos; 0 .. subPath.stepCount)
			pathOut.steps[stepPos + 1] = subPath.steps[stepPos];
		pathOut.stepCount = subPath.stepCount + 1;
		pathOut.leafRecordId = subPath.leafRecordId;
		pathOut.status = creek.types.FieldLookupStatus.found;
		found = candidate;
	}
	return found;
}

private struct UsingTypeLookup {
	creek.types.TypeId typeId = creek.types.invalidType;
	bool ambiguous = false;
}

// bounded: `PromotedFieldPath.maxDepth`, walking `using` record fields to resolve promoted typedefs or tags
private UsingTypeLookup findTypeViaUsingFields(ref const creek.emit_state.EmitState state, creek.types.TypeId recordId, const(char)[] name, bool searchTags, creek.types.TypeId[] visited, size_t depth) {
	UsingTypeLookup result;
	if (depth >= creek.types.PromotedFieldPath.maxDepth || recordId == creek.types.invalidType) return result;
	foreach (seen; visited[0 .. depth])
		if (seen == recordId) return result;
	visited[depth] = recordId;

	foreach (ref field; fp.dynarray.slice(creek.types.typeOf(*state.types, recordId).fields)) {
		if (!field.isUsing) continue;
		immutable subRecord = creek.types.usingTargetRecord(*state.types, field.fieldType);
		if (subRecord == creek.types.invalidType) continue;
		immutable subNs = creek.emit_state.lookupTypeNamespace(state, subRecord);
		creek.types.TypeId candidate = creek.types.invalidType;
		if (subNs != 0)
			candidate = searchTags ? findTagInNamespaceDirect(state, subNs, name) : findTypedefInNamespaceDirect(state, subNs, name);
		if (candidate == creek.types.invalidType) {
			immutable sub = findTypeViaUsingFields(state, subRecord, name, searchTags, visited, depth + 1);
			if (sub.ambiguous) { result.typeId = creek.types.invalidType; result.ambiguous = true; return result; }
			candidate = sub.typeId;
		}
		if (candidate == creek.types.invalidType) continue;
		if (result.typeId != creek.types.invalidType && result.typeId != candidate) {
			result.typeId = creek.types.invalidType;
			result.ambiguous = true;
			return result;
		}
		result.typeId = candidate;
	}
	return result;
}

private creek.emit_state.SymbolEntry* findSymbolInNamespace(ref creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	if (auto direct = findSymbolInNamespaceDirect(state, nsIdx, name)) return direct;
	if (nsIdx == 0 || nsIdx >= fp.dynarray.size(state.namespaces)) return null;
	immutable ownerType = state.namespaces[nsIdx].ownerTypeId;
	if (ownerType == creek.types.invalidType || creek.types.typeOf(*state.types, ownerType).kind != creek.types.TypeKind.record)
		return null;
	creek.types.TypeId[creek.types.PromotedFieldPath.maxDepth] visited;
	creek.types.PromotedFieldPath usingPath;
	auto promoted = findSymbolViaUsingFields(state, ownerType, name, false, visited[], 0, usingPath);
	if (usingPath.status == creek.types.FieldLookupStatus.ambiguous) {
		cast(void) creek.emit_state.failEmit(state, "ambiguous type-namespace symbol lookup across sibling `using` fields (CK-UsingField)");
		return null;
	}
	return promoted;
}

private creek.types.TypeId findTypedefInNamespace(ref const creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	immutable direct = findTypedefInNamespaceDirect(state, nsIdx, name);
	if (direct != creek.types.invalidType) return direct;
	if (nsIdx == 0 || nsIdx >= fp.dynarray.size(state.namespaces)) return creek.types.invalidType;
	immutable ownerType = fp.dynarray.slice(state.namespaces)[nsIdx].ownerTypeId;
	if (ownerType == creek.types.invalidType || creek.types.typeOf(*state.types, ownerType).kind != creek.types.TypeKind.record)
		return creek.types.invalidType;
	creek.types.TypeId[creek.types.PromotedFieldPath.maxDepth] visited;
	return findTypeViaUsingFields(state, ownerType, name, false, visited[], 0).typeId;
}

private creek.types.TypeId findTagInNamespace(ref const creek.emit_state.EmitState state, size_t nsIdx, const(char)[] name) {
	immutable direct = findTagInNamespaceDirect(state, nsIdx, name);
	if (direct != creek.types.invalidType) return direct;
	if (nsIdx == 0 || nsIdx >= fp.dynarray.size(state.namespaces)) return creek.types.invalidType;
	immutable ownerType = fp.dynarray.slice(state.namespaces)[nsIdx].ownerTypeId;
	if (ownerType == creek.types.invalidType || creek.types.typeOf(*state.types, ownerType).kind != creek.types.TypeKind.record)
		return creek.types.invalidType;
	creek.types.TypeId[creek.types.PromotedFieldPath.maxDepth] visited;
	return findTypeViaUsingFields(state, ownerType, name, true, visited[], 0).typeId;
}

// --- internal helpers: attribute parsing -------------------------------------

private void parseAttrSpecifierText(ref const creek.emit_state.EmitState state, const(char)[] raw, ref DeclAttrInfo info) {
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
		parseOneAttributeItem(state, trimAttrWhitespace(inner[cursor .. itemEnd]), info);
		cursor = itemEnd < inner.length ? itemEnd + 1 : inner.length;
	}
}

private void parseOneAttributeItem(ref const creek.emit_state.EmitState state, const(char)[] item, ref DeclAttrInfo info) {
	if (item.length == 0) return;
	size_t openParen = fp.pointer.notFound;
	foreach (index, byteChar; item) {
		if (byteChar == '(') { openParen = index; break; }
	}
	const rawName = trimAttrWhitespace(openParen == fp.pointer.notFound ? item : item[0 .. openParen]);
	fp.string.String normLeaf;
	scope(exit) fp.string.free(normLeaf);
	const isBuiltin = creek.emit_cxx.normalizeBuiltinCreekAttr(state, rawName, normLeaf);
	const attrLeaf = isBuiltin ? fp.string.slice(normLeaf) : "";
	const(char)[] argText;
	if (openParen != fp.pointer.notFound && item[$ - 1] == ')')
		argText = trimAttrWhitespace(item[openParen + 1 .. $ - 1]);

	if (attrLeaf == "cxx::class") {
		info.isCxxClass = true;
	} else if (attrLeaf == "cxx::static_method") {
		info.isStaticMethod = true;
	} else if (attrLeaf == "unmangled") {
		info.isUnmangled = true;
	} else if (attrLeaf == "lvalue") {
		info.isLvalueReturn = true;
	} else if (attrLeaf == "comptime_only") {
		info.isComptimeOnly = true;
	} else if (attrLeaf == "cxx::method" && argText.length > 0) {
		fp.string.free(info.methodTypeName);
		const copy = fp.string.clone(argText);
		if (!copy.isNull) {
			info.methodTypeName = cast(fp.string.String) copy.get;
			info.hasMethod = true;
		}
	} else if (attrLeaf == "link_name" && argText.length >= 2 && argText[0] == '"' && argText[$ - 1] == '"') {
		fp.string.free(info.linkName);
		const copy = fp.string.clone(argText[1 .. $ - 1]);
		if (!copy.isNull) {
			info.linkName = cast(fp.string.String) copy.get;
			info.hasLinkName = true;
		}
	} else if ((attrLeaf == "export_specialization" || attrLeaf == "instantiate") && argText.length > 0) {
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

private enum ItaniumSubKind : ubyte {
	namespacePrefix,
	canonicalType,
	cvPointee,
	templatePrefix,
}

private enum MangleTemplateFlag : ubyte {
	plain,
	template_,
}

private enum MangleUpdateMode : ubyte {
	readonly,
	record,
}

private struct ItaniumSubEntry {
	ItaniumSubKind kind = ItaniumSubKind.namespacePrefix;
	ulong primaryKey = 0;
	ulong secondaryKey = 0;
}

private struct MangleTracker {
	fp.dynarray.DynamicArray!ItaniumSubEntry itaniumSubs;
	fp.dynarray.DynamicArray!(const(char)[]) msvcNames;
	fp.dynarray.DynamicArray!(creek.types.TypeId) msvcTypes;
}

private struct MangleEmitFlags {
	bool recordItanium = true;
	bool recordMsvcNames = true;
	bool recordMsvcTypes = false;
}

private struct MangleFnSpec {
	const(char)[] fnName;
	creek.types.TypeId fnType = creek.types.invalidType;
	doir.core.strings.StringId nsEnc = doir.core.strings.unnamed;
	creek.types.TypeId methodRecord = creek.types.invalidType;
	creek.types.PointerQualifiers selfQuals = creek.types.PointerQualifiers.none;
	doir.core.strings.StringId emptyStr = doir.core.strings.unnamed;
	const(char)[][] tpNames;
	const(creek.types.TypeId)[] tpBindings;
	doir.core.strings.StringId tmplArgsEnc = doir.core.strings.unnamed;
	MangleTemplateFlag templateFlag = MangleTemplateFlag.plain;
	MangleMemberKind memberKind = MangleMemberKind.free_;
	creek.types.RefKind selfRefKind = creek.types.RefKind.pointer;
	bool isVirtual = false;
}

private void freeMangleTracker(ref MangleTracker tracker) {
	fp.dynarray.free(tracker.itaniumSubs);
	fp.dynarray.free(tracker.msvcNames);
	fp.dynarray.free(tracker.msvcTypes);
}

private bool emitLiteralSymbolRename(ref creek.emit_state.EmitState state, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, const(char)[] symbolText, ecrs.registry.EntityId* symNameEntityOut = null) @trusted {
	immutable symConst = creek.emit_state.freshName(state, "_c_sym_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable symLit = doir.core.strings.intern(*state.strings, symbolText);
	if (doir.core.builders.pushConstant(state.rootBlock, symConst, cstrType, doir.core.components.ast.bytesConstant(symLit)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting custom symbol name");
	immutable doir.core.strings.StringId[2] renameArgs = [targetDoirRef, symConst];
	immutable callEnt = doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, targetDoirType, doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name"), renameArgs[]);
	if (symNameEntityOut !is null) *symNameEntityOut = callEnt;
	return callEnt != ecrs.registry.invalidEntity;
}

private bool applyRetypedWeakComdatName(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, doir.core.strings.StringId rawBpName) @trusted {
	immutable cstrName = creek.emit_state.freshName(state, "_cm_cstr_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable doir.core.strings.StringId[1] retypeArgs = [rawBpName];
	if (doir.core.builders.pushCall(block, cstrName, cstrType, doir.core.strings.intern(*state.strings, "compiler.retype_string"), retypeArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory retyping mangled lambda symbol");
	immutable doir.core.strings.StringId[2] renameArgs = [targetDoirRef, cstrName];
	immutable doir.core.strings.StringId[1] weakArgs = [targetDoirRef];
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	if (doir.core.builders.pushCall(block, doir.core.strings.unnamed, targetDoirType, doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name"), renameArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(block, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_weak"), weakArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(block, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_section_group"), renameArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory applying vague linkage to lambda symbol");
	return true;
}

private doir.core.strings.StringId emitEnclosingFunctionMangle(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId emptyStr) @trusted {
	const enc = &state.enclosingFn;
	auto memberKind = MangleMemberKind.free_;
	creek.types.TypeId methodRec = enc.methodRecord;
	creek.types.PointerQualifiers selfQuals = enc.selfQuals;
	DeclAttrInfo emptyAttrs;
	classifyTypeMemberMangling(state, enc.ownerNamespace, enc.fnType, emptyAttrs, methodRec, selfQuals, memberKind);
	immutable effectiveNs = methodRec != creek.types.invalidType
		? creek.types.typeOf(*state.types, methodRec).ownerNamespace
		: enc.ownerNamespace;
	immutable nsEnc = emitNamespaceEncoding(state, block, effectiveNs, emptyStr);
	if (nsEnc == doir.core.strings.refused) return doir.core.strings.refused;
	MangleTracker tracker;
	scope(exit) freeMangleTracker(tracker);
	const fnName = fp.string.slice(enc.cName);
	seedItaniumScopeSubs(state, effectiveNs, methodRec, MangleTemplateFlag.plain, tracker);
	seedMsvcScopeNames(state, fnName, methodRec, effectiveNs, MangleTemplateFlag.plain, tracker);
	const fnInfo = creek.types.typeOf(*state.types, enc.fnType);
	immutable retFlags = MangleEmitFlags(false, true, false);
	immutable rawRetEnc = emitMangleType(state, block, fnInfo.inner, null, null, tracker, retFlags, 0);
	if (rawRetEnc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable udtFlag = emitU64Const(state, block, isUdtOrEnum(*state.types, fnInfo.inner) ? 1UL : 0UL);
	immutable doir.core.strings.StringId[2] retArgs = [rawRetEnc, udtFlag];
	immutable retEnc = emitMangleCall(state, block, "machine.cxx_mangle.encode_return", retArgs[]);
	if (retEnc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable paramFlags = MangleEmitFlags(true, true, true);
	doir.core.strings.StringId paramsAcc = emptyStr;
	bool skippedSelf = false;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		if (memberKind == MangleMemberKind.nonStaticMethod && !skippedSelf) { skippedSelf = true; continue; }
		paramsAcc = appendMangledParam(state, block, paramsAcc, fnInfo.parameters[index], emptyStr, null, null, tracker, paramFlags, 0);
		if (paramsAcc == doir.core.strings.refused) return doir.core.strings.refused;
	}
	const clsText = methodRec != creek.types.invalidType ? fp.string.slice(creek.types.typeOf(*state.types, methodRec).tagName) : "";
	immutable clsStr = emitBpConst(state, block, clsText);
	immutable clsLen = emitU64Const(state, block, cast(ulong) clsText.length);
	immutable fnStr = emitBpConst(state, block, fnName);
	immutable fnLen = emitU64Const(state, block, cast(ulong) fnName.length);
	immutable qualBits = emitU64Const(state, block, mangleQualBits(selfQuals));
	immutable ulong memberCode = memberKind == MangleMemberKind.nonStaticMethod ? 1UL : (memberKind == MangleMemberKind.staticMethod ? 2UL : 0UL);
	immutable isMember = emitU64Const(state, block, memberCode);
	immutable isVariadic = emitU64Const(state, block, fnInfo.variadic == creek.types.VariadicKind.variadic ? 1UL : 0UL);
	immutable doir.core.strings.StringId[11] fnArgs = [nsEnc, clsStr, clsLen, fnStr, fnLen, emptyStr, retEnc, paramsAcc, qualBits, isMember, isVariadic];
	return emitMangleCall(state, block, "machine.cxx_mangle.mangle_enclosing_function", fnArgs[]);
}

private bool applyRetypedSymbolName(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId targetDoirRef, doir.core.strings.StringId targetDoirType, doir.core.strings.StringId rawBpName, ecrs.registry.EntityId* symNameEntityOut = null) @trusted {
	immutable cstrName = creek.emit_state.freshName(state, "_cm_cstr_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable doir.core.strings.StringId[1] retypeArgs = [rawBpName];
	if (doir.core.builders.pushCall(block, cstrName, cstrType, doir.core.strings.intern(*state.strings, "compiler.retype_string"), retypeArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory retyping mangled symbol string");
	immutable doir.core.strings.StringId[2] renameArgs = [targetDoirRef, cstrName];
	immutable callEnt = doir.core.builders.pushCall(block, doir.core.strings.unnamed, targetDoirType, doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name"), renameArgs[]);
	if (callEnt == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory applying mangled symbol name");
	if (symNameEntityOut !is null) *symNameEntityOut = callEnt;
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

private doir.core.strings.StringId emitNamespaceEncoding(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, size_t namespaceIndex, doir.core.strings.StringId emptyStr) @trusted {
	if (namespaceIndex == 0 || namespaceIndex >= fp.dynarray.size(state.namespaces)) return emptyStr;
	fp.dynarray.DynamicArray!size_t chain;
	scope(exit) fp.dynarray.free(chain);
	collectNamespaceChain(state, namespaceIndex, chain);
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

private void collectNamespaceChain(ref const creek.emit_state.EmitState state, size_t namespaceIndex, ref fp.dynarray.DynamicArray!size_t chain) {
	size_t cursor = namespaceIndex;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		if (!fp.dynarray.pushBack(chain, cursor)) return;
		cursor = state.namespaces[cursor].parentIndex;
	}
}

// bounded: `32`, structural type equivalence for C++ ABI substitution matching
private bool sameMangleType(ref const creek.types.TypeTable types, creek.types.TypeId first, creek.types.TypeId second, size_t depth = 0) {
	if (first == second) return true;
	if (first == creek.types.invalidType || second == creek.types.invalidType || depth >= 32) return false;
	const firstInfo = creek.types.typeOf(types, first);
	const secondInfo = creek.types.typeOf(types, second);
	if (firstInfo.kind != secondInfo.kind) return false;
	if (firstInfo.kind == creek.types.TypeKind.typeParam)
		return fp.string.slice(firstInfo.tagName) == fp.string.slice(secondInfo.tagName);
	if (firstInfo.kind == creek.types.TypeKind.pointer)
		return mangleQualBits(firstInfo.pointerQuals) == mangleQualBits(secondInfo.pointerQuals)
			&& firstInfo.refKind == secondInfo.refKind
			&& sameMangleType(types, firstInfo.inner, secondInfo.inner, depth + 1);
	if (firstInfo.kind == creek.types.TypeKind.function_) {
		if (firstInfo.variadic != secondInfo.variadic || !sameMangleType(types, firstInfo.inner, secondInfo.inner, depth + 1))
			return false;
		immutable count = fp.dynarray.size(firstInfo.parameters);
		if (count != fp.dynarray.size(secondInfo.parameters)) return false;
		foreach (index; 0 .. count)
			if (!sameMangleType(types, firstInfo.parameters[index], secondInfo.parameters[index], depth + 1))
				return false;
		return true;
	}
	return false;
}

private size_t findItaniumNamespace(ref const creek.emit_state.EmitState state, ref const MangleTracker tracker, size_t namespaceIndex) {
	immutable ownerType = namespaceIndex < fp.dynarray.size(state.namespaces)
		? state.namespaces[namespaceIndex].ownerTypeId
		: creek.types.invalidType;
	foreach (index, entry; fp.dynarray.slice(tracker.itaniumSubs)) {
		if (entry.kind == ItaniumSubKind.namespacePrefix && entry.primaryKey == cast(ulong) namespaceIndex)
			return index;
		if (ownerType != creek.types.invalidType && entry.kind == ItaniumSubKind.canonicalType
			&& sameMangleType(*state.types, cast(creek.types.TypeId) entry.primaryKey, ownerType))
			return index;
	}
	return fp.pointer.notFound;
}

private size_t findItaniumType(ref const creek.types.TypeTable types, ref const MangleTracker tracker, creek.types.TypeId typeId) {
	immutable typeNs = typeId != creek.types.invalidType ? creek.types.typeOf(types, typeId).typeNamespace : 0;
	foreach (index, entry; fp.dynarray.slice(tracker.itaniumSubs)) {
		if (entry.kind == ItaniumSubKind.canonicalType && sameMangleType(types, cast(creek.types.TypeId) entry.primaryKey, typeId))
			return index;
		if (typeNs != 0 && entry.kind == ItaniumSubKind.namespacePrefix && entry.primaryKey == cast(ulong) typeNs)
			return index;
	}
	return fp.pointer.notFound;
}

private void seedItaniumScopeSubs(ref const creek.emit_state.EmitState state, size_t ownerNs, creek.types.TypeId methodRecord, MangleTemplateFlag templateFlag, ref MangleTracker tracker) {
	if (ownerNs != 0 || methodRecord != creek.types.invalidType) {
		fp.dynarray.DynamicArray!size_t chain;
		scope(exit) fp.dynarray.free(chain);
		collectNamespaceChain(state, ownerNs, chain);
		for (size_t index = fp.dynarray.size(chain); index > 0; --index)
			cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.namespacePrefix, cast(ulong) chain[index - 1]));
		if (methodRecord != creek.types.invalidType) {
			if (creek.types.typeOf(*state.types, methodRecord).hasCxxTemplateProvenance)
				cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.templatePrefix, 0));
			cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) methodRecord));
		}
	}
	if (templateFlag == MangleTemplateFlag.template_)
		cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.templatePrefix, 0));
}

private void pushMsvcName(ref MangleTracker tracker, const(char)[] name) {
	if (name.length == 0 || fp.dynarray.size(tracker.msvcNames) >= 10) return;
	foreach (existing; fp.dynarray.slice(tracker.msvcNames))
		if (existing == name) return;
	cast(void) fp.dynarray.pushBack(tracker.msvcNames, name);
}

private void seedMsvcScopeNames(ref const creek.emit_state.EmitState state, const(char)[] symbolName, creek.types.TypeId methodRecord, size_t ownerNs, MangleTemplateFlag templateFlag, ref MangleTracker tracker) {
	if (templateFlag == MangleTemplateFlag.plain && !fp.string.startsWith(symbolName, "operator"))
		pushMsvcName(tracker, symbolName);
	if (methodRecord != creek.types.invalidType) {
		const recInfo = &creek.types.typeOf(*state.types, methodRecord);
		if (!recInfo.hasCxxTemplateProvenance)
			pushMsvcName(tracker, fp.string.slice(recInfo.tagName));
	}
	size_t cursor = ownerNs;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		pushMsvcName(tracker, fp.string.slice(state.namespaces[cursor].name));
		cursor = state.namespaces[cursor].parentIndex;
	}
}

private fp.string.String buildMsvcTagSegments(ref const creek.emit_state.EmitState state, const(char)[] tagText, size_t ownerNs, ref MangleTracker tracker, MangleUpdateMode updateMode) {
	fp.string.String encoded;
	appendMsvcNameSegment(encoded, tagText, tracker, updateMode);
	size_t cursor = ownerNs;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		appendMsvcNameSegment(encoded, fp.string.slice(state.namespaces[cursor].name), tracker, updateMode);
		cursor = state.namespaces[cursor].parentIndex;
	}
	return encoded;
}

private void appendMsvcNameSegment(ref fp.string.String encoded, const(char)[] segment, ref MangleTracker tracker, MangleUpdateMode updateMode) {
	foreach (index, existing; fp.dynarray.slice(tracker.msvcNames)) {
		if (existing == segment && index < 10) {
			char[1] digitBuf = [cast(char) ('0' + index)];
			cast(void) fp.string.concatenate(encoded, digitBuf[]);
			return;
		}
	}
	if (updateMode == MangleUpdateMode.record)
		pushMsvcName(tracker, segment);
	cast(void) fp.string.concatenate(encoded, segment);
	cast(void) fp.string.concatenate(encoded, "@");
}

private bool isMsvcTypeBackrefEligible(ref const creek.types.TypeTable types, creek.types.TypeId concreteType) {
	const info = creek.types.typeOf(types, concreteType);
	if (info.isEnumTag) return true;
	switch (info.kind) {
		case creek.types.TypeKind.pointer, creek.types.TypeKind.record, creek.types.TypeKind.bool_,
			creek.types.TypeKind.llong, creek.types.TypeKind.ullong, creek.types.TypeKind.int128,
			creek.types.TypeKind.uint128:
			return true;
		default:
			return false;
	}
}

private size_t findMsvcType(ref const creek.types.TypeTable types, ref const MangleTracker tracker, creek.types.TypeId concreteType) {
	foreach (index, seen; fp.dynarray.slice(tracker.msvcTypes)) {
		if (sameMangleType(types, seen, concreteType)) return index;
	}
	return fp.pointer.notFound;
}

private void recordMsvcType(ref const creek.types.TypeTable types, ref MangleTracker tracker, creek.types.TypeId concreteType) {
	if (fp.dynarray.size(tracker.msvcTypes) >= 10 || !isMsvcTypeBackrefEligible(types, concreteType)) return;
	if (findMsvcType(types, tracker, concreteType) != fp.pointer.notFound) return;
	cast(void) fp.dynarray.pushBack(tracker.msvcTypes, concreteType);
}

private bool isUdtOrEnum(ref const creek.types.TypeTable types, creek.types.TypeId concreteType) {
	const info = creek.types.typeOf(types, concreteType);
	return info.kind == creek.types.TypeKind.record || info.isEnumTag;
}

private bool isCreekOnlyOperatorName(const(char)[] name) @safe {
	return name == "operator." || name == "operator.=" || name == "operator[]=" || name == "operatorfor" || name == "operatornext";
}

private struct OpMangleCodeEntry {
	string symbol;
	ulong unaryCode;
	ulong binaryCode;
}

private immutable OpMangleCodeEntry[38] opMangleCodeTable = [
	OpMangleCodeEntry("+", 0UL, 8UL), OpMangleCodeEntry("-", 1UL, 9UL), OpMangleCodeEntry("~", 2UL, 2UL),
	OpMangleCodeEntry("!", 3UL, 3UL), OpMangleCodeEntry("*", 4UL, 10UL), OpMangleCodeEntry("&", 5UL, 14UL),
	OpMangleCodeEntry("++", 6UL, 6UL), OpMangleCodeEntry("--", 7UL, 7UL), OpMangleCodeEntry("/", 11UL, 11UL),
	OpMangleCodeEntry("%", 12UL, 12UL), OpMangleCodeEntry("^", 13UL, 13UL), OpMangleCodeEntry("|", 15UL, 15UL),
	OpMangleCodeEntry("<<", 16UL, 16UL), OpMangleCodeEntry(">>", 17UL, 17UL), OpMangleCodeEntry("=", 18UL, 18UL),
	OpMangleCodeEntry("+=", 19UL, 19UL), OpMangleCodeEntry("-=", 20UL, 20UL), OpMangleCodeEntry("*=", 21UL, 21UL),
	OpMangleCodeEntry("/=", 22UL, 22UL), OpMangleCodeEntry("%=", 23UL, 23UL), OpMangleCodeEntry("^=", 24UL, 24UL),
	OpMangleCodeEntry("&=", 25UL, 25UL), OpMangleCodeEntry("|=", 26UL, 26UL), OpMangleCodeEntry("<<=", 27UL, 27UL),
	OpMangleCodeEntry(">>=", 28UL, 28UL), OpMangleCodeEntry("==", 29UL, 29UL), OpMangleCodeEntry("!=", 30UL, 30UL),
	OpMangleCodeEntry("<", 31UL, 31UL), OpMangleCodeEntry(">", 32UL, 32UL), OpMangleCodeEntry("<=", 33UL, 33UL),
	OpMangleCodeEntry(">=", 34UL, 34UL), OpMangleCodeEntry("<=>", 35UL, 35UL), OpMangleCodeEntry("&&", 36UL, 36UL),
	OpMangleCodeEntry("||", 37UL, 37UL), OpMangleCodeEntry(",", 38UL, 38UL), OpMangleCodeEntry("->", 39UL, 39UL),
	OpMangleCodeEntry("()", 40UL, 40UL), OpMangleCodeEntry("[]", 41UL, 41UL),
];

private ulong resolveCxxOperatorMangleCode(ref const creek.types.TypeTable types, const(char)[] name, creek.types.TypeId fnType) {
	if (!fp.string.startsWith(name, "operator") || name.length <= 8) return ulong.max;
	const opToken = name[8 .. $];
	if (opToken == "@conv") return 42UL;
	size_t runtimeParams = 0;
	if (fnType != creek.types.invalidType && creek.types.typeOf(types, fnType).kind == creek.types.TypeKind.function_) {
		const fnInfo = &creek.types.typeOf(types, fnType);
		foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
			immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
			if (stage == creek.types.ParamStage.runtime_) ++runtimeParams;
		}
	}
	immutable isUnary = runtimeParams <= 1;
	foreach (entry; opMangleCodeTable)
		if (entry.symbol == opToken) return isUnary ? entry.unaryCode : entry.binaryCode;
	return ulong.max;
}

private doir.core.strings.StringId emitMangledFunctionName(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, MangleFnSpec spec, ref MangleTracker tracker) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, spec.fnType);
	immutable opCode = resolveCxxOperatorMangleCode(*state.types, spec.fnName, spec.fnType);
	immutable recordRetItanium = spec.templateFlag == MangleTemplateFlag.template_ || opCode == 42UL;
	immutable retFlags = MangleEmitFlags(recordRetItanium, true, false);
	immutable rawRetEnc = emitMangleType(state, block, fnInfo.inner, spec.tpNames, spec.tpBindings, tracker, retFlags, 0);
	if (rawRetEnc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable concreteRet = creek.types.substituteTypeParam(*state.types, fnInfo.inner, spec.tpNames, spec.tpBindings);
	immutable udtFlag = emitU64Const(state, block, isUdtOrEnum(*state.types, concreteRet) ? 1UL : 0UL);
	immutable doir.core.strings.StringId[2] retArgs = [rawRetEnc, udtFlag];
	immutable retEnc = emitMangleCall(state, block, "machine.cxx_mangle.encode_return", retArgs[]);
	if (retEnc == doir.core.strings.refused) return doir.core.strings.refused;

	immutable paramFlags = MangleEmitFlags(true, true, true);
	doir.core.strings.StringId paramsAcc = spec.emptyStr;
	bool skippedMethodSelf = false;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		if (spec.memberKind == MangleMemberKind.nonStaticMethod && !skippedMethodSelf) {
			skippedMethodSelf = true;
			continue;
		}
		paramsAcc = appendMangledParam(state, block, paramsAcc, fnInfo.parameters[index], spec.emptyStr, spec.tpNames, spec.tpBindings, tracker, paramFlags, 0);
		if (paramsAcc == doir.core.strings.refused) return doir.core.strings.refused;
	}

	doir.core.strings.StringId clsStr = spec.emptyStr;
	doir.core.strings.StringId clsLen = emitU64Const(state, block, 0UL);
	if (spec.methodRecord != creek.types.invalidType) {
		const recInfo = &creek.types.typeOf(*state.types, spec.methodRecord);
		if (recInfo.hasCxxTemplateProvenance) {
			MangleTracker clsTracker;
			scope(exit) freeMangleTracker(clsTracker);
			clsStr = emitRecordClsStem(state, block, spec.methodRecord, clsTracker);
			if (clsStr == doir.core.strings.refused) return doir.core.strings.refused;
		} else {
			const clsText = fp.string.slice(recInfo.tagName);
			clsStr = emitBpConst(state, block, clsText);
			clsLen = emitU64Const(state, block, cast(ulong) clsText.length);
		}
	}
	immutable tmplStr = spec.tmplArgsEnc != doir.core.strings.unnamed ? spec.tmplArgsEnc : spec.emptyStr;
	immutable qualBits = emitU64Const(state, block, mangleMethodQualBits(spec.selfQuals, spec.selfRefKind, spec.isVirtual));
	immutable ulong memberCode = spec.memberKind == MangleMemberKind.nonStaticMethod ? 1UL
		: (spec.memberKind == MangleMemberKind.staticMethod ? 2UL : 0UL);
	immutable isMember = emitU64Const(state, block, memberCode);
	immutable isVariadic = emitU64Const(state, block, fnInfo.variadic == creek.types.VariadicKind.variadic ? 1UL : 0UL);
	if (opCode != ulong.max) {
		immutable opCodeConst = emitU64Const(state, block, opCode);
		immutable doir.core.strings.StringId[10] opArgs = [spec.nsEnc, clsStr, clsLen, opCodeConst, tmplStr, retEnc, paramsAcc, qualBits, isMember, isVariadic];
		return emitMangleCall(state, block, "machine.cxx_mangle.mangle_operator", opArgs[]);
	}
	immutable fnStr = emitBpConst(state, block, spec.fnName);
	immutable fnLen = emitU64Const(state, block, cast(ulong) spec.fnName.length);
	immutable doir.core.strings.StringId[11] fnArgs = [spec.nsEnc, clsStr, clsLen, fnStr, fnLen, tmplStr, retEnc, paramsAcc, qualBits, isMember, isVariadic];
	return emitMangleCall(state, block, "machine.cxx_mangle.mangle_function", fnArgs[]);
}

// bounded: `32`, appending one mangled parameter with independent Itanium and MSVC substitution checks
private doir.core.strings.StringId appendMangledParam(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId paramsAcc, creek.types.TypeId paramType, doir.core.strings.StringId emptyStr, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref MangleTracker tracker, MangleEmitFlags flags, size_t depth) @trusted {
	if (depth >= 32) return doir.core.strings.refused;
	immutable concreteParam = creek.types.substituteTypeParam(*state.types, paramType, tpNames, tpBindings);
	immutable itHit = flags.recordItanium ? findItaniumType(*state.types, tracker, paramType) : fp.pointer.notFound;
	immutable msHit = flags.recordMsvcTypes ? findMsvcType(*state.types, tracker, concreteParam) : fp.pointer.notFound;
	immutable isItRepeat = itHit != fp.pointer.notFound;
	immutable isMsRepeat = msHit != fp.pointer.notFound && msHit < 10;

	doir.core.strings.StringId encoded = emptyStr;
	if (!isItRepeat || !isMsRepeat) {
		immutable childFlags = MangleEmitFlags(flags.recordItanium && !isItRepeat, flags.recordMsvcNames && !isMsRepeat, flags.recordMsvcTypes && !isMsRepeat);
		encoded = emitMangleType(state, block, paramType, tpNames, tpBindings, tracker, childFlags, depth + 1);
		if (encoded == doir.core.strings.refused) return doir.core.strings.refused;
		if (flags.recordMsvcTypes && !isMsRepeat)
			recordMsvcType(*state.types, tracker, concreteParam);
	}
	immutable itSubConst = emitU64Const(state, block, isItRepeat ? cast(ulong) itHit : 0UL);
	immutable itRepConst = emitU64Const(state, block, isItRepeat ? 1UL : 0UL);
	immutable msSubConst = emitU64Const(state, block, isMsRepeat ? cast(ulong) msHit : 0UL);
	immutable msRepConst = emitU64Const(state, block, isMsRepeat ? 1UL : 0UL);
	immutable doir.core.strings.StringId[6] appArgs = [paramsAcc, encoded, itSubConst, itRepConst, msSubConst, msRepConst];
	return emitMangleCall(state, block, "machine.cxx_mangle.param_append", appArgs[]);
}

// bounded: `32`, recursively encoding C/C++ types via `machine.cxx_mangle.*`
private doir.core.strings.StringId emitMangleType(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId typeId, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref MangleTracker tracker, MangleEmitFlags flags, size_t depth) @trusted {
	if (typeId == creek.types.invalidType || depth >= 32) return doir.core.strings.refused;
	const info = creek.types.typeOf(*state.types, typeId);
	if (info.kind == creek.types.TypeKind.typeParam)
		return emitMangleTypeParam(state, block, typeId, tpNames, tpBindings, tracker, flags, depth);
	if (info.kind == creek.types.TypeKind.pointer)
		return emitManglePointer(state, block, typeId, tpNames, tpBindings, tracker, flags, depth);
	if (info.kind == creek.types.TypeKind.slice)
		return emitMangleSlice(state, block, typeId, tpNames, tpBindings, tracker, flags, depth);
	if (info.kind == creek.types.TypeKind.record || info.isEnumTag)
		return emitMangleTag(state, block, typeId, tracker, flags);
	immutable primConst = emitU64Const(state, block, manglePrimCode(info.kind));
	immutable doir.core.strings.StringId[1] primArgs = [primConst];
	return emitMangleCall(state, block, "machine.cxx_mangle.encode_prim", primArgs[]);
}

// bounded: `32`, encoding a template type parameter `T` (`T_` / `S<k>_` on Itanium, concrete type on MSVC)
private doir.core.strings.StringId emitMangleTypeParam(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId typeId, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref MangleTracker tracker, MangleEmitFlags flags, size_t depth) @trusted {
	const info = creek.types.typeOf(*state.types, typeId);
	const tpName = fp.string.slice(info.tagName);
	size_t tpIndex = 0;
	creek.types.TypeId concrete = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	foreach (index; 0 .. tpNames.length) {
		if (tpNames[index] == tpName) { tpIndex = index; concrete = tpBindings[index]; break; }
	}
	immutable itHit = flags.recordItanium ? findItaniumType(*state.types, tracker, typeId) : fp.pointer.notFound;
	immutable concFlags = MangleEmitFlags(false, flags.recordMsvcNames, false);
	immutable concEnc = emitMangleType(state, block, concrete, null, null, tracker, concFlags, depth + 1);
	if (concEnc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable idxConst = emitU64Const(state, block, cast(ulong) tpIndex);
	immutable doir.core.strings.StringId[2] tpArgs = [idxConst, concEnc];
	immutable rawTp = emitMangleCall(state, block, "machine.cxx_mangle.encode_tparam", tpArgs[]);
	if (rawTp == doir.core.strings.refused) return doir.core.strings.refused;
	if (itHit != fp.pointer.notFound)
		return emitItaniumSubWrap(state, block, rawTp, itHit);
	if (flags.recordItanium)
		cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) typeId));
	return rawTp;
}

// bounded: `32`, encoding a data pointer or function pointer type
private doir.core.strings.StringId emitManglePointer(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId typeId, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref MangleTracker tracker, MangleEmitFlags flags, size_t depth) @trusted {
	const info = creek.types.typeOf(*state.types, typeId);
	immutable outerItHit = flags.recordItanium ? findItaniumType(*state.types, tracker, typeId) : fp.pointer.notFound;
	if (creek.types.typeOf(*state.types, info.inner).kind == creek.types.TypeKind.function_)
		return emitMangleFnPtr(state, block, typeId, info.inner, tpNames, tpBindings, tracker, flags, outerItHit, depth);
	immutable innerFlags = MangleEmitFlags(flags.recordItanium && outerItHit == fp.pointer.notFound, flags.recordMsvcNames, false);
	immutable innerEnc = emitMangleType(state, block, info.inner, tpNames, tpBindings, tracker, innerFlags, depth + 1);
	if (innerEnc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable qualBits = mangleQualBits(info.pointerQuals);
	immutable qConst = emitU64Const(state, block, qualBits);
	immutable refConst = emitU64Const(state, block, cast(ulong) info.refKind);
	immutable doir.core.strings.StringId[3] ptrArgs = [innerEnc, qConst, refConst];
	immutable rawPtr = emitMangleCall(state, block, "machine.cxx_mangle.encode_ref_ptr", ptrArgs[]);
	if (rawPtr == doir.core.strings.refused) return doir.core.strings.refused;
	if (outerItHit != fp.pointer.notFound)
		return emitItaniumSubWrap(state, block, rawPtr, outerItHit);
	if (flags.recordItanium) {
		if (qualBits != 0)
			cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.cvPointee, cast(ulong) info.inner, qualBits));
		cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) typeId));
	}
	return rawPtr;
}

// bounded: `32`, encoding a function pointer `R (*)(Args...)` (`PF...E` on Itanium, `P6A...@Z` on MSVC)
private doir.core.strings.StringId emitMangleFnPtr(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId ptrTypeId, creek.types.TypeId fnTypeId, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref MangleTracker tracker, MangleEmitFlags flags, size_t outerItHit, size_t depth) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	immutable fnItHit = (flags.recordItanium && outerItHit == fp.pointer.notFound) ? findItaniumType(*state.types, tracker, fnTypeId) : fp.pointer.notFound;
	immutable recordInnerIt = flags.recordItanium && outerItHit == fp.pointer.notFound && fnItHit == fp.pointer.notFound;
	immutable retFlags = MangleEmitFlags(recordInnerIt, flags.recordMsvcNames, false);
	immutable rawRet = emitMangleType(state, block, fnInfo.inner, tpNames, tpBindings, tracker, retFlags, depth + 1);
	if (rawRet == doir.core.strings.refused) return doir.core.strings.refused;
	immutable concreteRet = creek.types.substituteTypeParam(*state.types, fnInfo.inner, tpNames, tpBindings);
	immutable udtFlag = emitU64Const(state, block, isUdtOrEnum(*state.types, concreteRet) ? 1UL : 0UL);
	immutable doir.core.strings.StringId[2] retArgs = [rawRet, udtFlag];
	immutable retEnc = emitMangleCall(state, block, "machine.cxx_mangle.encode_return", retArgs[]);
	if (retEnc == doir.core.strings.refused) return doir.core.strings.refused;

	immutable emptyStr = emitBpConst(state, block, "");
	immutable paramFlags = MangleEmitFlags(recordInnerIt, flags.recordMsvcNames, flags.recordMsvcTypes);
	doir.core.strings.StringId paramsAcc = emptyStr;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		paramsAcc = appendMangledParam(state, block, paramsAcc, fnInfo.parameters[index], emptyStr, tpNames, tpBindings, tracker, paramFlags, depth + 1);
		if (paramsAcc == doir.core.strings.refused) return doir.core.strings.refused;
	}

	immutable isVar = emitU64Const(state, block, fnInfo.variadic == creek.types.VariadicKind.variadic ? 1UL : 0UL);
	immutable fnHitIdx = emitU64Const(state, block, fnItHit != fp.pointer.notFound ? cast(ulong) fnItHit : 0UL);
	immutable fnHitFlag = emitU64Const(state, block, fnItHit != fp.pointer.notFound ? 1UL : 0UL);
	immutable doir.core.strings.StringId[5] fpArgs = [retEnc, paramsAcc, isVar, fnHitIdx, fnHitFlag];
	immutable rawFnPtr = emitMangleCall(state, block, "machine.cxx_mangle.encode_fn_ptr", fpArgs[]);
	if (rawFnPtr == doir.core.strings.refused) return doir.core.strings.refused;
	if (outerItHit != fp.pointer.notFound)
		return emitItaniumSubWrap(state, block, rawFnPtr, outerItHit);
	if (flags.recordItanium) {
		if (fnItHit == fp.pointer.notFound)
			cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) fnTypeId));
		cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) ptrTypeId));
	}
	return rawFnPtr;
}

private doir.core.strings.StringId emitMangleTag(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId typeId, ref MangleTracker tracker, MangleEmitFlags flags) @trusted {
	const info = &creek.types.typeOf(*state.types, typeId);
	if (info.specialRecord == creek.types.SpecialRecordKind.functionRef)
		return emitMangleFunctionRef(state, block, typeId, tracker, flags);
	if (info.hasCxxTemplateProvenance)
		return emitMangleTemplateTag(state, block, typeId, tracker, flags);
	const tagText = fp.string.slice(info.tagName);
	immutable itHit = flags.recordItanium ? findItaniumType(*state.types, tracker, typeId) : fp.pointer.notFound;
	immutable recordIt = flags.recordItanium && itHit == fp.pointer.notFound;

	fp.dynarray.DynamicArray!size_t chain;
	scope(exit) fp.dynarray.free(chain);
	collectNamespaceChain(state, info.ownerNamespace, chain);

	size_t prefixSubIdx = 0;
	bool hasPrefixSub = false;
	size_t unmatchedFrom = fp.dynarray.size(chain);
	for (size_t index = 0; index < fp.dynarray.size(chain); ++index) {
		immutable found = findItaniumNamespace(state, tracker, chain[index]);
		if (found != fp.pointer.notFound) {
			prefixSubIdx = found;
			hasPrefixSub = true;
			unmatchedFrom = index;
			break;
		}
	}

	doir.core.strings.StringId remNsEnc = emitBpConst(state, block, "");
	for (size_t index = unmatchedFrom; index > 0; --index) {
		immutable nsId = chain[index - 1];
		const segText = fp.string.slice(state.namespaces[nsId].name);
		immutable segStr = emitBpConst(state, block, segText);
		immutable segLen = emitU64Const(state, block, cast(ulong) segText.length);
		immutable doir.core.strings.StringId[3] joinArgs = [remNsEnc, segStr, segLen];
		remNsEnc = emitMangleCall(state, block, "machine.cxx_mangle.ns_join", joinArgs[]);
		if (remNsEnc == doir.core.strings.refused) return doir.core.strings.refused;
		if (recordIt)
			cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.namespacePrefix, cast(ulong) nsId));
	}

	auto msSegs = buildMsvcTagSegments(state, tagText, info.ownerNamespace, tracker, flags.recordMsvcNames ? MangleUpdateMode.record : MangleUpdateMode.readonly);
	scope(exit) fp.string.free(msSegs);
	immutable preIdxConst = emitU64Const(state, block, cast(ulong) prefixSubIdx);
	immutable hasPreConst = emitU64Const(state, block, hasPrefixSub ? 1UL : 0UL);
	immutable tagStr = emitBpConst(state, block, tagText);
	immutable tagLen = emitU64Const(state, block, cast(ulong) tagText.length);
	immutable msSegsConst = emitBpConst(state, block, fp.string.slice(msSegs));
	immutable ulong tagKindVal = info.isEnumTag ? 2UL : (info.isCxxClass ? 1UL : 0UL);
	immutable kindConst = emitU64Const(state, block, tagKindVal);
	immutable doir.core.strings.StringId[7] tagArgs = [preIdxConst, hasPreConst, remNsEnc, tagStr, tagLen, msSegsConst, kindConst];
	immutable rawTag = emitMangleCall(state, block, "machine.cxx_mangle.encode_tag", tagArgs[]);
	if (rawTag == doir.core.strings.refused) return doir.core.strings.refused;
	if (itHit != fp.pointer.notFound)
		return emitItaniumSubWrap(state, block, rawTag, itHit);
	if (recordIt)
		cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) typeId));
	return rawTag;
}

private doir.core.strings.StringId emitItaniumSubWrap(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, doir.core.strings.StringId normalEnc, size_t subIndex) @trusted {
	immutable subConst = emitU64Const(state, block, cast(ulong) subIndex);
	immutable oneConst = emitU64Const(state, block, 1UL);
	immutable doir.core.strings.StringId[3] subArgs = [normalEnc, subConst, oneConst];
	return emitMangleCall(state, block, "machine.cxx_mangle.encode_it_sub", subArgs[]);
}

private ulong mangleQualBits(creek.types.PointerQualifiers quals) @safe {
	ulong bits = 0;
	if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0) bits |= 1UL;
	if ((cast(ubyte) quals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0) bits |= 2UL;
	return bits;
}

private ulong mangleMethodQualBits(creek.types.PointerQualifiers quals, creek.types.RefKind refKind, bool isVirtual) @safe {
	ulong bits = mangleQualBits(quals);
	if (refKind == creek.types.RefKind.lvalueRef) bits |= 4UL;
	else if (refKind == creek.types.RefKind.rvalueRef) bits |= 8UL;
	if (isVirtual) bits |= 16UL;
	return bits;
}

private size_t effectiveRecordNamespace(ref const creek.types.TypeTable types, creek.types.TypeId recordId) {
	const rec = &creek.types.typeOf(types, recordId);
	return rec.hasCxxTemplateProvenance ? rec.cxxTemplateOwnerNs : rec.ownerNamespace;
}

private creek.types.RefKind extractMethodSelfRefKind(ref const creek.types.TypeTable types, creek.types.TypeId fnType, creek.types.TypeId methodRecord) {
	if (fnType == creek.types.invalidType || methodRecord == creek.types.invalidType)
		return creek.types.RefKind.pointer;
	const fnInfo = &creek.types.typeOf(types, fnType);
	if (fnInfo.kind != creek.types.TypeKind.function_) return creek.types.RefKind.pointer;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		const paramInfo = &creek.types.typeOf(types, fnInfo.parameters[index]);
		if (paramInfo.kind == creek.types.TypeKind.pointer && paramInfo.inner == methodRecord)
			return paramInfo.refKind;
		break;
	}
	return creek.types.RefKind.pointer;
}

private doir.core.strings.StringId emitMangledVariableName(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, const(char)[] cName, creek.types.TypeId entityType, size_t ownerNs, size_t effectiveNs, doir.core.strings.StringId nsEnc, MangleVarMutability varMut, ref MangleTracker tracker) @trusted {
	seedMsvcScopeNames(state, cName, creek.types.invalidType, effectiveNs, MangleTemplateFlag.plain, tracker);
	immutable varNameStr = emitBpConst(state, block, cName);
	immutable varLen = emitU64Const(state, block, cast(ulong) cName.length);
	immutable varFlags = MangleEmitFlags(false, true, false);
	immutable varTypeEnc = emitMangleType(state, block, entityType, null, null, tracker, varFlags, 0);
	if (varTypeEnc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable isClassMemberVar = ownerNs != 0 && ownerNs < fp.dynarray.size(state.namespaces)
		&& state.namespaces[ownerNs].ownerTypeId != creek.types.invalidType
		&& creek.types.typeOf(*state.types, state.namespaces[ownerNs].ownerTypeId).kind == creek.types.TypeKind.record;
	if (isClassMemberVar) {
		immutable constFlag = emitU64Const(state, block, varMut == MangleVarMutability.const_ ? 1UL : 0UL);
		immutable doir.core.strings.StringId[5] memVarArgs = [nsEnc, varNameStr, varLen, varTypeEnc, constFlag];
		return emitMangleCall(state, block, "machine.cxx_mangle.mangle_static_member_variable", memVarArgs[]);
	}
	immutable doir.core.strings.StringId[4] varArgs = [nsEnc, varNameStr, varLen, varTypeEnc];
	return emitMangleCall(state, block, "machine.cxx_mangle.mangle_variable", varArgs[]);
}

private doir.core.strings.StringId emitRecordTemplateArgsEnc(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId recordId, ref MangleTracker tracker, MangleEmitFlags flags) @trusted {
	const rec = &creek.types.typeOf(*state.types, recordId);
	doir.core.strings.StringId acc = emitBpConst(state, block, "");
	foreach (argItem; fp.dynarray.slice(rec.cxxTemplateArgs)) {
		doir.core.strings.StringId part = doir.core.strings.refused;
		if (argItem.kind == creek.types.CxxTemplateArgKind.type_) {
			part = emitMangleType(state, block, argItem.typeId, null, null, tracker, flags, 0);
		} else {
			immutable pKind = argItem.typeId != creek.types.invalidType ? creek.types.typeOf(*state.types, argItem.typeId).kind : creek.types.TypeKind.int_;
			immutable isNeg = !argItem.isUnsigned && argItem.signedValue < 0;
			immutable ulong mag = isNeg ? (0UL - cast(ulong) argItem.signedValue) : cast(ulong) argItem.signedValue;
			immutable doir.core.strings.StringId[3] intArgs = [
				emitU64Const(state, block, manglePrimCode(pKind)),
				emitU64Const(state, block, isNeg ? 1UL : 0UL),
				emitU64Const(state, block, mag),
			];
			part = emitMangleCall(state, block, "machine.cxx_mangle.encode_tmpl_int", intArgs[]);
		}
		if (part == doir.core.strings.refused) return doir.core.strings.refused;
		acc = emitConcatStrings(state, block, acc, part);
		if (acc == doir.core.strings.refused) return doir.core.strings.refused;
	}
	return acc;
}

private doir.core.strings.StringId emitRecordClsStem(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId recordId, ref MangleTracker tracker) @trusted {
	const rec = &creek.types.typeOf(*state.types, recordId);
	if (rec.hasCxxTemplateProvenance) {
		const stem = fp.string.slice(rec.cxxTemplateName);
		immutable tmplEnc = emitRecordTemplateArgsEnc(state, block, recordId, tracker, MangleEmitFlags(true, true, false));
		if (tmplEnc == doir.core.strings.refused) return doir.core.strings.refused;
		immutable doir.core.strings.StringId[3] clsArgs = [emitBpConst(state, block, stem), emitU64Const(state, block, cast(ulong) stem.length), tmplEnc];
		return emitMangleCall(state, block, "machine.cxx_mangle.encode_template_cls", clsArgs[]);
	}
	const tag = fp.string.slice(rec.tagName);
	immutable doir.core.strings.StringId[2] plainArgs = [emitBpConst(state, block, tag), emitU64Const(state, block, cast(ulong) tag.length)];
	return emitMangleCall(state, block, "machine.cxx_mangle.encode_cls_stem", plainArgs[]);
}

private doir.core.strings.StringId emitMangleTemplateTag(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId typeId, ref MangleTracker tracker, MangleEmitFlags flags) @trusted {
	const info = &creek.types.typeOf(*state.types, typeId);
	const stem = fp.string.slice(info.cxxTemplateName);
	immutable itHit = flags.recordItanium ? findItaniumType(*state.types, tracker, typeId) : fp.pointer.notFound;
	immutable recordIt = flags.recordItanium && itHit == fp.pointer.notFound;

	fp.dynarray.DynamicArray!size_t chain;
	scope(exit) fp.dynarray.free(chain);
	collectNamespaceChain(state, info.cxxTemplateOwnerNs, chain);
	size_t prefixSubIndex = 0;
	bool hasPrefixSub = false;
	size_t unmatchedFrom = fp.dynarray.size(chain);
	for (size_t index = 0; index < fp.dynarray.size(chain); ++index) {
		immutable found = findItaniumNamespace(state, tracker, chain[index]);
		if (found != fp.pointer.notFound) { prefixSubIndex = found; hasPrefixSub = true; unmatchedFrom = index; break; }
	}
	doir.core.strings.StringId remNsEnc = emitBpConst(state, block, "");
	for (size_t index = unmatchedFrom; index > 0; --index) {
		immutable nsId = chain[index - 1];
		const segText = fp.string.slice(state.namespaces[nsId].name);
		immutable doir.core.strings.StringId[3] joinArgs = [remNsEnc, emitBpConst(state, block, segText), emitU64Const(state, block, cast(ulong) segText.length)];
		remNsEnc = emitMangleCall(state, block, "machine.cxx_mangle.ns_join", joinArgs[]);
		if (remNsEnc == doir.core.strings.refused) return doir.core.strings.refused;
		if (recordIt) cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.namespacePrefix, cast(ulong) nsId));
	}
	if (recordIt) cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.templatePrefix, 0));
	immutable tmplArgsEnc = emitRecordTemplateArgsEnc(state, block, typeId, tracker, MangleEmitFlags(recordIt, flags.recordMsvcNames, false));
	if (tmplArgsEnc == doir.core.strings.refused) return doir.core.strings.refused;

	fp.string.String msNsSegs;
	scope(exit) fp.string.free(msNsSegs);
	size_t msCursor = info.cxxTemplateOwnerNs;
	while (msCursor != 0 && msCursor < fp.dynarray.size(state.namespaces)) {
		appendMsvcNameSegment(msNsSegs, fp.string.slice(state.namespaces[msCursor].name), tracker, flags.recordMsvcNames ? MangleUpdateMode.record : MangleUpdateMode.readonly);
		msCursor = state.namespaces[msCursor].parentIndex;
	}
	immutable ulong tagKindVal = info.isCxxClass ? 1UL : 0UL;
	immutable doir.core.strings.StringId[8] tagArgs = [
		emitU64Const(state, block, cast(ulong) prefixSubIndex),
		emitU64Const(state, block, hasPrefixSub ? 1UL : 0UL),
		remNsEnc, emitBpConst(state, block, stem), emitU64Const(state, block, cast(ulong) stem.length),
		tmplArgsEnc, emitBpConst(state, block, fp.string.slice(msNsSegs)), emitU64Const(state, block, tagKindVal),
	];
	immutable rawTag = emitMangleCall(state, block, "machine.cxx_mangle.encode_template_tag", tagArgs[]);
	if (rawTag == doir.core.strings.refused) return doir.core.strings.refused;
	if (itHit != fp.pointer.notFound) return emitItaniumSubWrap(state, block, rawTag, itHit);
	if (recordIt) cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) typeId));
	return rawTag;
}

private size_t findTopLevelCreekNamespace(ref const creek.emit_state.EmitState state) {
	foreach (nsIdx, ref ns; fp.dynarray.slice(state.namespaces)) {
		if (nsIdx != 0 && ns.parentIndex == 0 && fp.string.slice(ns.name) == "creek")
			return nsIdx;
	}
	return fp.pointer.notFound;
}

private struct CreekNsPrefixResult {
	doir.core.strings.StringId remNsEnc = doir.core.strings.refused;
	size_t prefixSubIdx = 0;
	bool hasPrefixSub = false;
}

private CreekNsPrefixResult emitCreekNsPrefix(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, ref MangleTracker tracker, bool recordIt) @trusted {
	immutable creekNs = findTopLevelCreekNamespace(state);
	if (creekNs != fp.pointer.notFound) {
		immutable found = findItaniumNamespace(state, tracker, creekNs);
		if (found != fp.pointer.notFound)
			return CreekNsPrefixResult(emitBpConst(state, block, ""), found, true);
	}
	immutable doir.core.strings.StringId[3] joinArgs = [
		emitBpConst(state, block, ""),
		emitBpConst(state, block, "creek"),
		emitU64Const(state, block, 5UL),
	];
	immutable remNs = emitMangleCall(state, block, "machine.cxx_mangle.ns_join", joinArgs[]);
	if (remNs != doir.core.strings.refused && recordIt && creekNs != fp.pointer.notFound)
		cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.namespacePrefix, cast(ulong) creekNs));
	return CreekNsPrefixResult(remNs, 0, false);
}

// bounded: `32`, encoding `T[]` / `const T[]` canonically as `creek::Slice<T>` (`N5creek5SliceI<T>EE`)
private doir.core.strings.StringId emitMangleSlice(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId typeId, const(char)[][] tpNames, const(creek.types.TypeId)[] tpBindings, ref MangleTracker tracker, MangleEmitFlags flags, size_t depth) @trusted {
	const info = creek.types.typeOf(*state.types, typeId);
	immutable itHit = flags.recordItanium ? findItaniumType(*state.types, tracker, typeId) : fp.pointer.notFound;
	immutable recordIt = flags.recordItanium && itHit == fp.pointer.notFound;
	immutable nsPrefix = emitCreekNsPrefix(state, block, tracker, recordIt);
	if (nsPrefix.remNsEnc == doir.core.strings.refused) return doir.core.strings.refused;
	if (recordIt) cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.templatePrefix, 0));

	immutable elemFlags = MangleEmitFlags(recordIt, flags.recordMsvcNames, false);
	immutable rawElem = emitMangleType(state, block, info.inner, tpNames, tpBindings, tracker, elemFlags, depth + 1);
	if (rawElem == doir.core.strings.refused) return doir.core.strings.refused;
	immutable elemEnc = info.arrayConstElements
		? emitConcatStrings(state, block, emitBpConst(state, block, "K"), rawElem)
		: rawElem;
	if (elemEnc == doir.core.strings.refused) return doir.core.strings.refused;

	immutable doir.core.strings.StringId[8] tagArgs = [
		emitU64Const(state, block, cast(ulong) nsPrefix.prefixSubIdx),
		emitU64Const(state, block, nsPrefix.hasPrefixSub ? 1UL : 0UL),
		nsPrefix.remNsEnc, emitBpConst(state, block, "Slice"), emitU64Const(state, block, 5UL),
		elemEnc, emitBpConst(state, block, ""), emitU64Const(state, block, 0UL),
	];
	immutable rawTag = emitMangleCall(state, block, "machine.cxx_mangle.encode_template_tag", tagArgs[]);
	if (rawTag == doir.core.strings.refused) return doir.core.strings.refused;
	if (itHit != fp.pointer.notFound) return emitItaniumSubWrap(state, block, rawTag, itHit);
	if (recordIt) cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) typeId));
	return rawTag;
}

// bounded: `32`, encoding `creek::FunctionReference(R(Args...) [mutable])` canonically (`N5creek17FunctionReferenceIF...EEE`)
private doir.core.strings.StringId emitMangleFunctionRef(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId typeId, ref MangleTracker tracker, MangleEmitFlags flags) @trusted {
	const info = creek.types.typeOf(*state.types, typeId);
	immutable itHit = flags.recordItanium ? findItaniumType(*state.types, tracker, typeId) : fp.pointer.notFound;
	immutable recordIt = flags.recordItanium && itHit == fp.pointer.notFound;
	immutable nsPrefix = emitCreekNsPrefix(state, block, tracker, recordIt);
	if (nsPrefix.remNsEnc == doir.core.strings.refused) return doir.core.strings.refused;
	if (recordIt) cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.templatePrefix, 0));

	const fnInfo = creek.types.typeOf(*state.types, info.fnRefSignature);
	immutable sigFlags = MangleEmitFlags(recordIt, flags.recordMsvcNames, false);
	immutable rawRet = emitMangleType(state, block, fnInfo.inner, null, null, tracker, sigFlags, 1);
	if (rawRet == doir.core.strings.refused) return doir.core.strings.refused;
	immutable doir.core.strings.StringId[2] retArgs = [rawRet, emitU64Const(state, block, isUdtOrEnum(*state.types, fnInfo.inner) ? 1UL : 0UL)];
	immutable retEnc = emitMangleCall(state, block, "machine.cxx_mangle.encode_return", retArgs[]);
	if (retEnc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable emptyStr = emitBpConst(state, block, "");
	doir.core.strings.StringId paramsAcc = emptyStr;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		paramsAcc = appendMangledParam(state, block, paramsAcc, fnInfo.parameters[index], emptyStr, null, null, tracker, sigFlags, 1);
		if (paramsAcc == doir.core.strings.refused) return doir.core.strings.refused;
	}
	immutable doir.core.strings.StringId[3] fnArgs = [retEnc, paramsAcc, emitU64Const(state, block, fnInfo.variadic == creek.types.VariadicKind.variadic ? 1UL : 0UL)];
	doir.core.strings.StringId tmplArgsEnc = emitMangleCall(state, block, "machine.cxx_mangle.encode_fn_type", fnArgs[]);
	if (tmplArgsEnc == doir.core.strings.refused) return doir.core.strings.refused;
	if (info.fnRefMutable) {
		immutable doir.core.strings.StringId[3] mutNttp = [emitU64Const(state, block, 1UL), emitU64Const(state, block, 0UL), emitU64Const(state, block, 1UL)];
		immutable mutEnc = emitMangleCall(state, block, "machine.cxx_mangle.encode_tmpl_int", mutNttp[]);
		if (mutEnc == doir.core.strings.refused) return doir.core.strings.refused;
		tmplArgsEnc = emitConcatStrings(state, block, tmplArgsEnc, mutEnc);
		if (tmplArgsEnc == doir.core.strings.refused) return doir.core.strings.refused;
	}

	immutable doir.core.strings.StringId[8] tagArgs = [
		emitU64Const(state, block, cast(ulong) nsPrefix.prefixSubIdx),
		emitU64Const(state, block, nsPrefix.hasPrefixSub ? 1UL : 0UL),
		nsPrefix.remNsEnc, emitBpConst(state, block, "FunctionReference"), emitU64Const(state, block, 17UL),
		tmplArgsEnc, emitBpConst(state, block, ""), emitU64Const(state, block, 0UL),
	];
	immutable rawTag = emitMangleCall(state, block, "machine.cxx_mangle.encode_template_tag", tagArgs[]);
	if (rawTag == doir.core.strings.refused) return doir.core.strings.refused;
	if (itHit != fp.pointer.notFound) return emitItaniumSubWrap(state, block, rawTag, itHit);
	if (recordIt) cast(void) fp.dynarray.pushBack(tracker.itaniumSubs, ItaniumSubEntry(ItaniumSubKind.canonicalType, cast(ulong) typeId));
	return rawTag;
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
		case creek.types.TypeKind.float16_: return 15;
		case creek.types.TypeKind.float_: return 15;
		case creek.types.TypeKind.double_: return 16;
		case creek.types.TypeKind.ldouble: return 17;
		case creek.types.TypeKind.nullptrT: return 0;
		default: return 7;
	}
}


// --- internal helpers: specialization exports (`std.functions.bind_arguments`)

private bool bindSpecializationParam(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder block, creek.types.TypeId paramType, const(char)[] tpName, const(char)[] argText, ref fp.dynarray.DynamicArray!(const(char)[]) tpNames, ref fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) bindArgs, ref doir.core.strings.StringId tmplAcc, ref MangleTracker tracker) @trusted {
	if (creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_) {
		immutable concreteType = parseStandaloneTypeText(state, argText);
		if (concreteType == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "invalid type in `[[creek::export_specialization(...)]]`");
		if (!fp.dynarray.pushBack(tpNames, tpName) || !fp.dynarray.pushBack(tpBindings, concreteType)) return false;
		immutable doirT = creek.types.ensureDoirType(*state.types, concreteType, state.typesBlock, *state.strings);
		if (doirT == doir.core.strings.refused || !fp.dynarray.pushBack(bindArgs, doirT)) return false;
		immutable argFlags = MangleEmitFlags(true, true, false);
		immutable encT = emitMangleType(state, block, concreteType, null, null, tracker, argFlags, 0);
		tmplAcc = emitConcatStrings(state, block, tmplAcc, encT);
		return tmplAcc != doir.core.strings.refused;
	}
	immutable parsedInt = parseSignedIntText(argText);
	if (!parsedInt.ok)
		return creek.emit_state.failEmit(state, "non-integer comptime argument in `[[creek::export_specialization(...)]]`");
	immutable pKind = creek.types.typeOf(*state.types, paramType).kind;
	immutable ctTypeId = creek.types.ensureDoirType(*state.types, paramType, state.typesBlock, *state.strings);
	if (ctTypeId == doir.core.strings.refused) return false;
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

private bool needsSpecializationWrapper(ref const creek.types.TypeTable types, creek.types.TypeId fnType) {
	const fnInfo = creek.types.typeOf(types, fnType);
	if (creek.types.containsTypeParam(types, fnInfo.inner) && creek.types.typeOf(types, fnInfo.inner).kind != creek.types.TypeKind.typeParam)
		return true;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		immutable paramType = fnInfo.parameters[index];
		if (creek.types.containsTypeParam(types, paramType) && creek.types.typeOf(types, paramType).kind != creek.types.TypeKind.typeParam)
			return true;
	}
	return false;
}

private bool emitSpecializationWrapper(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder rootBlock, doir.core.strings.StringId specName, doir.core.strings.StringId concreteFnDoir, creek.types.TypeId concreteFnType, doir.core.strings.StringId fnDoirRef, const(doir.core.strings.StringId)[] boundComptimeArgs) @trusted {
	auto wrapperBlock = doir.core.builders.pushBlock(rootBlock, specName, concreteFnDoir);
	if (wrapperBlock.block == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, wrapperBlock.block, doir.core.components.ast.Flags.Export))
		return creek.emit_state.failEmit(state, "out of memory emitting specialization wrapper function");
	const concreteInfo = creek.types.typeOf(*state.types, concreteFnType);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	foreach (ctArg; boundComptimeArgs)
		if (!fp.dynarray.pushBack(callArgs, ctArg)) return false;
	foreach (index; 0 .. fp.dynarray.size(concreteInfo.parameters)) {
		fp.string.String paramName;
		scope(exit) fp.string.free(paramName);
		if (!fp.string.concatenate(paramName, "_p") || !fp.string.numbers.appendUnsigned(paramName, index))
			return false;
		if (!fp.dynarray.pushBack(callArgs, doir.core.strings.intern(*state.strings, fp.string.slice(paramName))))
			return false;
	}
	immutable isVoid = creek.types.typeOf(*state.types, concreteInfo.inner).kind == creek.types.TypeKind.void_;
	immutable deducedId = doir.core.strings.intern(*state.strings, "_");
	immutable returnCallee = doir.core.strings.intern(*state.strings, "std.return");
	if (isVoid) {
		immutable voidId = doir.core.strings.intern(*state.strings, "void");
		immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
		if (doir.core.builders.pushCall(wrapperBlock, doir.core.strings.unnamed, voidId, fnDoirRef, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(wrapperBlock, doir.core.strings.unnamed, deducedId, returnCallee, nothingArgs[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory emitting void specialization wrapper body");
		return true;
	}
	immutable retDoir = creek.types.ensureDoirType(*state.types, concreteInfo.inner, state.typesBlock, *state.strings);
	immutable resName = creek.emit_state.freshName(state, "_spec_r_");
	immutable doir.core.strings.StringId[1] retArgs = [resName];
	if (retDoir == doir.core.strings.refused
		|| doir.core.builders.pushCall(wrapperBlock, resName, retDoir, fnDoirRef, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(wrapperBlock, doir.core.strings.unnamed, deducedId, returnCallee, retArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting specialization wrapper body");
	return true;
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
	immutable effectiveNs = methodRecord != creek.types.invalidType
		? creek.types.typeOf(*state.types, methodRecord).ownerNamespace
		: ownerNs;
	immutable emptyStr = emitBpConst(state, block, "");
	immutable nsEnc = emitNamespaceEncoding(state, block, effectiveNs, emptyStr);
	MangleTracker tracker;
	scope(exit) freeMangleTracker(tracker);
	seedItaniumScopeSubs(state, effectiveNs, methodRecord, MangleTemplateFlag.template_, tracker);
	pushMsvcName(tracker, cName);

	doir.core.strings.StringId tmplAcc = emptyStr;
	size_t argCursor = 0;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.runtime_) break;
		if (argCursor >= fp.dynarray.size(rawArgs))
			return creek.emit_state.failEmit(state, "too few arguments in `[[creek::export_specialization(...)]]`");
		const tpName = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
		if (!bindSpecializationParam(state, block, fnInfo.parameters[index], tpName, rawArgs[argCursor++], tpNames, tpBindings, bindArgs, tmplAcc, tracker))
			return false;
	}

	immutable concreteFnType = buildConcreteSpecializedFnType(state, fnType, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
	immutable concreteFnDoir = creek.types.ensureDoirType(*state.types, concreteFnType, state.typesBlock, *state.strings);
	if (concreteFnDoir == doir.core.strings.refused) return false;
	immutable specName = creek.emit_state.freshName(state, "_c_spec_");
	if (needsSpecializationWrapper(*state.types, fnType)) {
		const boundSlice = fp.dynarray.slice(bindArgs);
		if (!emitSpecializationWrapper(state, block, specName, concreteFnDoir, concreteFnType, fnDoirRef, boundSlice[1 .. $]))
			return false;
	} else {
		immutable specEnt = doir.core.builders.pushCall(block, specName, concreteFnDoir, doir.core.strings.intern(*state.strings, "std.functions.bind_arguments"), fp.dynarray.slice(bindArgs));
		if (specEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, specEnt, doir.core.components.ast.Flags.Export))
			return creek.emit_state.failEmit(state, "out of memory emitting `std.functions.bind_arguments` specialization");
	}

	fp.dynarray.clear(tracker.msvcNames);
	fp.dynarray.clear(tracker.msvcTypes);
	seedMsvcScopeNames(state, cName, methodRecord, effectiveNs, MangleTemplateFlag.template_, tracker);
	auto memberKind = MangleMemberKind.free_;
	DeclAttrInfo emptyAttrs;
	classifyTypeMemberMangling(state, ownerNs, fnType, emptyAttrs, methodRecord, selfQuals, memberKind);
	auto spec = MangleFnSpec(cName, fnType, nsEnc, methodRecord, selfQuals, emptyStr, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), tmplAcc, MangleTemplateFlag.template_, memberKind);
	immutable mangled = emitMangledFunctionName(state, block, spec, tracker);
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

private bool receiverHasDirectField(ref const creek.emit_state.EmitState state, creek.types.TypeId receiverType, bool isArrow, const(char)[] fieldName) {
	creek.types.TypeId recId = receiverType;
	if (isArrow) {
		if (creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.pointer) return false;
		recId = creek.types.typeOf(*state.types, recId).inner;
	}
	if (creek.types.typeOf(*state.types, recId).kind != creek.types.TypeKind.record) return false;
	return creek.types.findField(*state.types, recId, fieldName) != fp.pointer.notFound;
}

private bool isUfcsCallableKind(creek.emit_state.SymbolKind kind) @safe {
	return kind == creek.emit_state.SymbolKind.functionDecl
		|| kind == creek.emit_state.SymbolKind.templateFunction
		|| kind == creek.emit_state.SymbolKind.overloadSet;
}

private bool hasLeadingExportKeyword(const(char)[] raw) @safe {
	size_t pos = 0;
	while (pos < raw.length) {
		while (pos < raw.length && (raw[pos] == ' ' || raw[pos] == '\t' || raw[pos] == '\n' || raw[pos] == '\r'))
			++pos;
		if (pos + 1 < raw.length && raw[pos] == '[' && raw[pos + 1] == '[') {
			size_t depth = 0;
			while (pos + 1 < raw.length) {
				if (raw[pos] == '[' && raw[pos + 1] == '[') { ++depth; pos += 2; continue; }
				if (raw[pos] == ']' && raw[pos + 1] == ']') {
					pos += 2;
					if (depth > 0) --depth;
					if (depth == 0) break;
					continue;
				}
				++pos;
			}
			continue;
		}
		break;
	}
	const rest = pos < raw.length ? raw[pos .. $] : "";
	if (fp.string.startsWith(rest, "export") && (rest.length == 6 || !isExportIdentCont(rest[6]))) return true;
	if (fp.string.startsWith(rest, "_Export") && (rest.length == 7 || !isExportIdentCont(rest[7]))) return true;
	return false;
}

private bool isExportIdentCont(char character) @safe {
	return (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z')
		|| (character >= '0' && character <= '9') || character == '_';
}

private bool symbolIsCxxMethodOf(ref const creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry sym, creek.types.TypeId recordId) {
	if (sym.methodRecordType == recordId) return true;
	if (sym.kind == creek.emit_state.SymbolKind.overloadSet && sym.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
		foreach (ref member; fp.dynarray.slice(state.overloadSets[sym.overloadSetIndex].members))
			if (member.methodRecordType == recordId) return true;
	}
	return false;
}

private creek.emit_state.SymbolEntry* findDeclaredCxxMethod(ref creek.emit_state.EmitState state, creek.types.TypeId recId, const(char)[] funcName) {
	immutable ownerNs = creek.types.typeOf(*state.types, recId).ownerNamespace;
	creek.emit_state.SymbolEntry* candidate = ownerNs != 0
		? findSymbolInNamespaceDirect(state, ownerNs, funcName)
		: null;
	if (candidate is null && ownerNs == 0 && fp.dynarray.size(state.scopes) > 0) {
		foreach (ref sym; fp.dynarray.slice(state.scopes[0].symbols)) {
			if (fp.string.slice(sym.name) == funcName) { candidate = &sym; break; }
		}
	}
	if (candidate !is null && isUfcsCallableKind(candidate.kind) && symbolIsCxxMethodOf(state, *candidate, recId))
		return candidate;
	return null;
}

private creek.emit_state.SymbolEntry* resolveUfcsFunctionWithUsing(ref creek.emit_state.EmitState state, creek.types.TypeId receiverType, const(char)[] funcName, bool isArrow, ref creek.types.TypeId outerRecordOut, ref creek.types.PromotedFieldPath usingPathOut) {
	outerRecordOut = creek.types.invalidType;
	usingPathOut = creek.types.PromotedFieldPath.init;
	creek.types.TypeId recId = receiverType;
	immutable recvKind = creek.types.typeOf(*state.types, recId).kind;
	if (isArrow && (recvKind == creek.types.TypeKind.pointer || recvKind == creek.types.TypeKind.array))
		recId = creek.types.typeOf(*state.types, recId).inner;
	// Tier 1 (`CK-UFCS`): own function inside `typeof(receiver)`'s type-namespace or `[[creek::cxx::method(T)]]`.
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, recId);
	if (typeNs != 0) {
		auto inType = findSymbolInNamespaceDirect(state, typeNs, funcName);
		if (inType !is null && isUfcsCallableKind(inType.kind))
			return inType;
	}
	if (creek.types.typeOf(*state.types, recId).kind == creek.types.TypeKind.record) {
		if (auto cxxMethod = findDeclaredCxxMethod(state, recId, funcName))
			return cxxMethod;
		// Tier 2 (`CK-UsingField`): promoted `using` value data fields, then promoted `using` type-namespace methods.
		immutable fieldPath = creek.types.resolvePromotedField(*state.types, recId, funcName);
		if (fieldPath.status == creek.types.FieldLookupStatus.ambiguous) {
			cast(void) creek.emit_state.failEmit(state, "ambiguous member access across sibling `using` fields (CK-UsingField)");
			return null;
		}
		if (fieldPath.status == creek.types.FieldLookupStatus.found)
			return null;
		creek.types.TypeId[creek.types.PromotedFieldPath.maxDepth] visited;
		auto promotedFn = findSymbolViaUsingFields(state, recId, funcName, true, visited[], 0, usingPathOut);
		if (usingPathOut.status == creek.types.FieldLookupStatus.ambiguous) {
			cast(void) creek.emit_state.failEmit(state, "ambiguous method call across sibling `using` fields (CK-UsingField)");
			return null;
		}
		if (promotedFn !is null) {
			outerRecordOut = recId;
			return promotedFn;
		}
	}
	// Tier 3 (`CK-UFCS`): lexical scope (current namespace, enclosing namespaces, `using ns::fn`, file scope).
	if (auto lexSym = creek.emit_state.lookupSymbol(state, funcName)) {
		if (isUfcsCallableKind(lexSym.kind)) return lexSym;
	}
	// Tier 4 (`CK-UFCS`): `creek::` standard library namespace.
	immutable creekNs = findChildNamespace(state, 0, "creek");
	if (creekNs != fp.pointer.notFound) {
		auto stdSym = findSymbolInNamespaceDirect(state, creekNs, funcName);
		if (stdSym !is null && isUfcsCallableKind(stdSym.kind))
			return stdSym;
	}
	return null;
}

private bool prepareArrowValueUfcsReceiver(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, creek.types.TypeId firstParam, ref creek.emit_state.EmittedValue argOut) {
	const paramInfo = &creek.types.typeOf(*state.types, firstParam);
	if (paramInfo.kind != creek.types.TypeKind.pointer)
		return creek.emit_state.failEmit(state, "read-only UFCS call on value requires `.` instead of `->`");
	immutable paramWantsConst = (cast(ubyte) paramInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	if (paramWantsConst)
		return creek.emit_state.failEmit(state, "read-only UFCS call on value requires `.` instead of `->`");
	if (receiver.isLvalue) {
		if (paramInfo.refKind == creek.types.RefKind.rvalueRef)
			return creek.emit_state.failEmit(state, "cannot invoke `[[creek::cxx::rvalue_reference]]`-qualified method on an lvalue; use `creek::move`");
		if (receiver.isConst)
			return creek.emit_state.failEmit(state, "cannot invoke mutating `->` method on `const` object");
		ubyte quals = 0;
		if (receiver.isVolatile) quals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
		if (receiver.isAtomic) quals |= cast(ubyte) creek.types.PointerQualifiers.atomic_;
		immutable ptrType = creek.types.makePointer(*state.types, receiver.typeId, cast(creek.types.PointerQualifiers) quals, paramInfo.refKind);
		argOut = creek.emit_state.EmittedValue(receiver.doirName, ptrType, false, false, true);
		argOut.paramPointerSlot = receiver.paramPointeeSlot;
		return true;
	}
	if (paramInfo.refKind != creek.types.RefKind.rvalueRef)
		return creek.emit_state.failEmit(state, "cannot invoke mutating `->` method on rvalue temporary");
	immutable valDoir = creek.emit_state.emitTypeName(state, receiver.typeId);
	immutable ptrType = creek.types.makePointer(*state.types, receiver.typeId, paramInfo.pointerQuals, paramInfo.refKind);
	immutable ptrDoir = creek.emit_state.emitTypeName(state, ptrType);
	immutable slot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", valDoir);
	if (slot == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slot, receiver.doirName) == doir.core.strings.refused)
		return false;
	argOut = creek.emit_state.EmittedValue(slot, ptrType, false, false, true);
	return true;
}

private bool prepareArrowUfcsReceiver(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, creek.types.TypeId firstParam, ref creek.emit_state.EmittedValue argOut) {
	immutable recvRawKind = creek.types.typeOf(*state.types, receiver.typeId).kind;
	if (recvRawKind != creek.types.TypeKind.pointer && recvRawKind != creek.types.TypeKind.array)
		return prepareArrowValueUfcsReceiver(state, receiver, firstParam, argOut);
	argOut = creek.emit_expr.toRvalue(state, receiver);
	if (!argOut.valid) return false;
	const paramInfo = &creek.types.typeOf(*state.types, firstParam);
	const recvInfo = &creek.types.typeOf(*state.types, argOut.typeId);
	if (recvInfo.kind != creek.types.TypeKind.pointer)
		return creek.emit_state.failEmit(state, "`->` UFCS call requires a pointer receiver");
	if (paramInfo.kind == creek.types.TypeKind.pointer) {
		if (paramInfo.refKind == creek.types.RefKind.rvalueRef && recvInfo.refKind != creek.types.RefKind.rvalueRef)
			return creek.emit_state.failEmit(state, "cannot invoke `[[creek::cxx::rvalue_reference]]`-qualified method on a non-rvalue pointer; use `creek::move`");
		if (paramInfo.refKind == creek.types.RefKind.lvalueRef && recvInfo.refKind == creek.types.RefKind.rvalueRef
			&& (cast(ubyte) paramInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) == 0)
			return creek.emit_state.failEmit(state, "cannot invoke mutable `[[creek::cxx::reference]]`-qualified method on an rvalue");
		return true;
	}
	if (paramInfo.kind != creek.types.TypeKind.typeParam) {
		immutable pointeeType = recvInfo.inner;
		immutable pointeeDoir = creek.emit_state.emitTypeName(state, pointeeType);
		immutable isVol = (cast(ubyte) recvInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
		immutable loaded = creek.emit_state.emitUnaryCall(state, pointeeDoir, isVol ? "std.pointers.load_volatile" : "std.pointers.load", argOut.doirName);
		if (loaded == doir.core.strings.refused) return false;
		argOut = creek.emit_state.EmittedValue(loaded, pointeeType, false, false, true);
	}
	return true;
}

/// Prepares the lowered first-parameter receiver argument for a `.` or `->` UFCS call.
package bool prepareUfcsReceiverArg(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, creek.types.TypeId fnTypeId, MemberAccessKind accessKind, ref creek.emit_state.EmittedValue argOut) {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	creek.types.TypeId firstParam = creek.types.invalidType;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.runtime_) { firstParam = fnInfo.parameters[index]; break; }
	}
	if (firstParam == creek.types.invalidType)
		return creek.emit_state.failEmit(state, "UFCS target function takes no runtime parameters");
	if (accessKind == MemberAccessKind.arrow)
		return prepareArrowUfcsReceiver(state, receiver, firstParam, argOut);
	immutable paramKind = creek.types.typeOf(*state.types, firstParam).kind;
	immutable wantsPtr = paramKind == creek.types.TypeKind.pointer;
	immutable recvIsPtr = creek.types.typeOf(*state.types, receiver.typeId).kind == creek.types.TypeKind.pointer;
	if (recvIsPtr && !wantsPtr && paramKind != creek.types.TypeKind.typeParam)
		return creek.emit_state.failEmit(state, "cannot auto-dereference pointer receiver with `.`; use `->`");
	immutable wantsPtrToPtr = wantsPtr && recvIsPtr
		&& creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, firstParam).inner).kind == creek.types.TypeKind.pointer;
	if ((wantsPtr && !recvIsPtr) || wantsPtrToPtr) {
		const paramInfo = &creek.types.typeOf(*state.types, firstParam);
		immutable paramWantsConst = (cast(ubyte) paramInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (!paramWantsConst)
			return creek.emit_state.failEmit(state, "mutating UFCS call on value requires `->` (write `obj->method(...)`)");
		if (receiver.isLvalue) {
			if (paramInfo.refKind == creek.types.RefKind.rvalueRef)
				return creek.emit_state.failEmit(state, "cannot invoke `[[creek::cxx::rvalue_reference]]`-qualified method on an lvalue; use `creek::move`");
			ubyte quals = cast(ubyte) creek.types.PointerQualifiers.const_;
			if (receiver.isVolatile) quals |= cast(ubyte) creek.types.PointerQualifiers.volatile_;
			if (receiver.isAtomic) quals |= cast(ubyte) creek.types.PointerQualifiers.atomic_;
			immutable ptrType = creek.types.makePointer(*state.types, receiver.typeId, cast(creek.types.PointerQualifiers) quals, paramInfo.refKind);
			argOut = creek.emit_state.EmittedValue(receiver.doirName, ptrType, false, false, true);
			argOut.paramPointerSlot = receiver.paramPointeeSlot;
			return true;
		}
		immutable valDoir = creek.emit_state.emitTypeName(state, receiver.typeId);
		immutable ptrType = creek.types.makePointer(*state.types, receiver.typeId, creek.types.PointerQualifiers.const_, paramInfo.refKind);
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

private creek.emit_state.EmittedValue emitPlainUfcsCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeId, creek.types.TypeId fnTypeId, creek.types.CxxSpecialKind specialKind, const creek.emit_state.EmittedValue firstArg, const(ecrs.registry.EntityId)[] extraNodes, size_t depth, uint defaultSetIndex = 0) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	immutable fixedCount = fp.dynarray.size(fnInfo.parameters);
	immutable isVariadic = fnInfo.variadic == creek.types.VariadicKind.variadic;
	immutable totalProvided = extraNodes.length + 1;
	immutable minArgs = creek.emit_state.minRequiredParams(state, fnTypeId, defaultSetIndex);
	if (totalProvided < minArgs || (!isVariadic && totalProvided > fixedCount)) {
		cast(void) creek.emit_state.failEmit(state, "wrong number of arguments in member/UFCS function call");
		return creek.emit_state.EmittedValue.init;
	}
	immutable dtorMark = fp.dynarray.size(state.pendingCallDtors);
	scope(exit) {
		if (fp.dynarray.size(state.pendingCallDtors) > dtorMark)
			cast(void) fp.dynarray.removeLast(state.pendingCallDtors, fp.dynarray.size(state.pendingCallDtors) - dtorMark);
	}
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);

	immutable firstTarget = fixedCount > 0 ? fnInfo.parameters[0] : firstArg.typeId;
	immutable firstConv = creek.emit_lambda.convertArgPreservingFnRef(state, firstArg, firstTarget, ecrs.registry.invalidEntity, creek.emit_lambda.ArgConvertContext.callArg);
	if (firstConv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, firstConv))
		return creek.emit_state.EmittedValue.init;

	foreach (index, argNode; extraNodes) {
		immutable paramPos = index + 1;
		immutable bracedArg = creek.emit_init.findTargetBracedNode(state, argNode);
		if (bracedArg != ecrs.registry.invalidEntity && paramPos >= fixedCount) {
			cast(void) creek.emit_state.failEmit(state, "target-typed braced initializer cannot be passed to a variadic parameter");
			return creek.emit_state.EmittedValue.init;
		}
		immutable savedArgExpected = state.expectedTargetType;
		state.expectedTargetType = paramPos < fixedCount ? fnInfo.parameters[paramPos] : creek.types.invalidType;
		immutable rawArg = bracedArg != ecrs.registry.invalidEntity
			? creek.emit_init.emitTargetBracedValue(state, fnInfo.parameters[paramPos], bracedArg, depth + 1)
			: creek.emit_expr.emitExpression(state, argNode, depth);
		state.expectedTargetType = savedArgExpected;
		if (!rawArg.valid) return creek.emit_state.EmittedValue.init;
		immutable conv = paramPos < fixedCount
			? creek.emit_lambda.convertArgPreservingFnRef(state, rawArg, fnInfo.parameters[paramPos], argNode, creek.emit_lambda.ArgConvertContext.callArg)
			: creek.emit_lambda.convertVariadicCallArg(state, rawArg, fnInfo.variadic);
		if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv))
			return creek.emit_state.EmittedValue.init;
	}
	if (totalProvided < fixedCount
		&& !creek.emit_expr.emitOmittedDefaultArgs(state, fnTypeId, defaultSetIndex, totalProvided, fixedCount, callArgs, depth))
		return creek.emit_state.EmittedValue.init;

	immutable retType = fnInfo.inner;
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ufcs_");
	immutable retDoir = creek.emit_cxx.callDoirReturnType(state, fnTypeId, specialKind);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	if (!creek.emit_cxx.flushPendingNonTrivialDtors(state, dtorMark))
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, retType, false, isVoid, true);
}

private bool appendUfcsComptimeArg(ref creek.emit_state.EmitState state, ref const creek.types.CType fnInfo, size_t index, creek.types.TypeId paramType, const(creek.types.ParamDefaultInfo)[] defSet, const(ecrs.registry.EntityId)[] extraNodes, ref size_t extraCursor, ref fp.dynarray.DynamicArray!(const(char)[]) tpNames, ref fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs, size_t depth) @trusted {
	ecrs.registry.EntityId argNode = ecrs.registry.invalidEntity;
	immutable savedCtRoot = state.cstRoot;
	scope(exit) state.cstRoot = savedCtRoot;
	if (extraCursor < extraNodes.length) {
		argNode = extraNodes[extraCursor++];
	} else if (index < defSet.length && defSet[index].hasDefault) {
		argNode = defSet[index].initNode;
		if (defSet[index].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[index].cstRoot;
	} else {
		return false;
	}
	if (creek.types.typeOf(*state.types, paramType).kind == creek.types.TypeKind.type_) {
		immutable concrete = creek.emit_comptime.resolveTypeExpression(state, argNode, depth + 1);
		if (concrete == creek.types.invalidType) return false;
		const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
		cast(void) fp.dynarray.pushBack(tpNames, name);
		cast(void) fp.dynarray.pushBack(tpBindings, concrete);
		return fp.dynarray.pushBack(callArgs, creek.emit_state.emitTypeName(state, concrete));
	}
	auto folded = creek.emit_types.evaluateComptimeOrFold(state, argNode, paramType, depth + 1);
	scope(exit) creek.emit_types.freeConstantValue(folded);
	if (folded.kind != creek.emit_types.ConstantKind.integer) return false;
	immutable ctType = creek.types.ensureDoirType(*state.types, paramType, state.typesBlock, *state.strings);
	if (ctType == doir.core.strings.refused) return false;
	immutable cid = creek.emit_state.freshName(state, "_uct_");
	if (doir.core.builders.pushConstant(state.activeBlock, cid, ctType, doir.core.components.ast.integerConstant(cast(ulong) folded.signedValue)) == ecrs.registry.invalidEntity)
		return false;
	return fp.dynarray.pushBack(callArgs, cid);
}

private bool fillDeducedUfcsLeadingTypes(ref creek.emit_state.EmitState state, size_t leadTypes, const(creek.types.TypeId)[] tpBindings, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs) {
	foreach (i; 0 .. leadTypes) {
		if (i >= tpBindings.length || tpBindings[i] == creek.types.invalidType)
			return creek.emit_state.failEmit(state, "cannot deduce `constexpr type` parameter in UFCS call");
		immutable doirTypeName = creek.emit_state.emitTypeName(state, tpBindings[i]);
		if (doirTypeName == doir.core.strings.refused) return false;
		callArgs[i] = doirTypeName;
	}
	return true;
}

private creek.emit_state.EmittedValue emitParameterizedUfcsCall(ref creek.emit_state.EmitState state, doir.core.strings.StringId calleeId, creek.types.TypeId fnTypeId, const creek.emit_state.EmittedValue firstArg, const(ecrs.registry.EntityId)[] extraNodes, size_t depth, uint defaultSetIndex = 0) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	const defSet = creek.emit_state.getParamDefaultSet(state, defaultSetIndex);
	immutable leadTypes = creek.emit_comptime.countLeadingComptimeTypeParams(*state.types, fnTypeId);
	immutable deduceLeading = leadTypes > 0 && creek.emit_comptime.shouldDeduceLeadingTypeParams(state, fnTypeId, 1 + extraNodes.length, extraNodes.length > 0 ? extraNodes[0] : ecrs.registry.invalidEntity, defaultSetIndex);
	immutable explicitBoundCount = deduceLeading ? 0 : leadTypes;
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
		if (stage == creek.types.ParamStage.deducedType || (deduceLeading && index < leadTypes)) {
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			cast(void) fp.dynarray.pushBack(tpNames, name);
			cast(void) fp.dynarray.pushBack(tpBindings, creek.types.invalidType);
			if (deduceLeading && index < leadTypes && !fp.dynarray.pushBack(callArgs, doir.core.strings.unnamed))
				return creek.emit_state.EmittedValue.init;
		} else if (stage == creek.types.ParamStage.comptime_) {
			if (!appendUfcsComptimeArg(state, fnInfo, index, paramType, defSet, extraNodes, extraCursor, tpNames, tpBindings, callArgs, depth))
				return creek.emit_state.EmittedValue.init;
		} else if (!usedFirst) {
			usedFirst = true;
			if (creek.types.containsTypeParam(*state.types, paramType)
				&& !creek.emit_comptime.matchPatternType(*state.types, paramType, firstArg.typeId, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0, explicitBoundCount))
				return creek.emit_state.EmittedValue.init;
			immutable targetT = creek.types.substituteTypeParam(*state.types, paramType, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
			immutable conv = creek.emit_state.emitConvertValue(state, firstArg, targetT);
			if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv)) return creek.emit_state.EmittedValue.init;
		} else {
			ecrs.registry.EntityId argNode = ecrs.registry.invalidEntity;
			immutable savedArgRoot = state.cstRoot;
			scope(exit) state.cstRoot = savedArgRoot;
			if (extraCursor < extraNodes.length) {
				argNode = extraNodes[extraCursor++];
			} else if (index < defSet.length && defSet[index].hasDefault) {
				argNode = defSet[index].initNode;
				if (defSet[index].cstRoot != ecrs.registry.invalidEntity) state.cstRoot = defSet[index].cstRoot;
			} else {
				return creek.emit_state.EmittedValue.init;
			}
			immutable evaluated = creek.emit_expr.emitRvalue(state, argNode, depth + 1);
			if (!evaluated.valid) return creek.emit_state.EmittedValue.init;
			if (creek.types.containsTypeParam(*state.types, paramType)
				&& !creek.emit_comptime.matchPatternType(*state.types, paramType, evaluated.typeId, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0, explicitBoundCount))
				return creek.emit_state.EmittedValue.init;
			immutable targetT = creek.types.substituteTypeParam(*state.types, paramType, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
			immutable conv = creek.emit_state.emitConvertValue(state, evaluated, targetT);
			if (conv == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, conv)) return creek.emit_state.EmittedValue.init;
		}
	}
	if (deduceLeading && !fillDeducedUfcsLeadingTypes(state, leadTypes, fp.dynarray.slice(tpBindings), callArgs))
		return creek.emit_state.EmittedValue.init;
	immutable retType = creek.types.substituteTypeParam(*state.types, fnInfo.inner, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_ufcs_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, calleeId, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return creek.emit_state.EmittedValue.init;
	return creek.emit_state.EmittedValue(resName, retType, false, isVoid, true);
}

private creek.types.TypeId inferParameterizedUfcsReturn(ref creek.emit_state.EmitState state, creek.types.TypeId fnTypeId, creek.types.TypeId receiverType, ecrs.registry.EntityId callSuffix, size_t depth, uint defaultSetIndex = 0) @trusted {
	const fnInfo = creek.types.typeOf(*state.types, fnTypeId);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extraNodes;
	scope(exit) fp.dynarray.free(extraNodes);
	collectArgNodes(state, callSuffix, extraNodes, 0);
	immutable leadTypes = creek.emit_comptime.countLeadingComptimeTypeParams(*state.types, fnTypeId);
	const extraSlice = fp.dynarray.slice(extraNodes);
	immutable deduceLeading = leadTypes > 0 && creek.emit_comptime.shouldDeduceLeadingTypeParams(state, fnTypeId, 1 + extraSlice.length, extraSlice.length > 0 ? extraSlice[0] : ecrs.registry.invalidEntity, defaultSetIndex);
	immutable explicitBoundCount = deduceLeading ? 0 : leadTypes;
	fp.dynarray.DynamicArray!(const(char)[]) tpNames;
	scope(exit) fp.dynarray.free(tpNames);
	fp.dynarray.DynamicArray!(creek.types.TypeId) tpBindings;
	scope(exit) fp.dynarray.free(tpBindings);

	creek.types.TypeId effRecv = receiverType;
	if (creek.types.typeOf(*state.types, receiverType).kind != creek.types.TypeKind.pointer)
		effRecv = creek.types.makePointer(*state.types, receiverType);
	bool usedFirst = false;
	size_t extraCursor = 0;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType || (deduceLeading && index < leadTypes)) {
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			cast(void) fp.dynarray.pushBack(tpNames, name);
			cast(void) fp.dynarray.pushBack(tpBindings, creek.types.invalidType);
		} else if (stage == creek.types.ParamStage.comptime_ && creek.types.typeOf(*state.types, fnInfo.parameters[index]).kind == creek.types.TypeKind.type_) {
			if (extraCursor >= extraSlice.length) break;
			immutable concrete = creek.emit_comptime.resolveTypeExpression(state, extraSlice[extraCursor++], depth + 1);
			const name = index < fp.dynarray.size(fnInfo.paramNames) ? fp.string.slice(fnInfo.paramNames[index]) : "";
			cast(void) fp.dynarray.pushBack(tpNames, name);
			cast(void) fp.dynarray.pushBack(tpBindings, concrete);
		} else if (stage == creek.types.ParamStage.comptime_) {
			if (extraCursor < extraSlice.length) ++extraCursor;
		} else if (!usedFirst) {
			usedFirst = true;
			immutable argT = creek.types.typeOf(*state.types, fnInfo.parameters[index]).kind == creek.types.TypeKind.pointer ? effRecv : receiverType;
			cast(void) creek.emit_comptime.matchPatternType(*state.types, fnInfo.parameters[index], argT, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0, explicitBoundCount);
		} else if (extraCursor < extraSlice.length) {
			immutable argT = creek.emit_types.decayType(*state.types, creek.emit_types.inferExpressionType(state, extraSlice[extraCursor++], depth + 1));
			cast(void) creek.emit_comptime.matchPatternType(*state.types, fnInfo.parameters[index], argT, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings), 0, explicitBoundCount);
		}
	}
	return creek.types.substituteTypeParam(*state.types, fnInfo.inner, fp.dynarray.slice(tpNames), fp.dynarray.slice(tpBindings));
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
		"namespace math::inner { int sub(int a, int b) { return a - b; } }\n" ~
		"namespace m = math::inner;\n" ~
		"using m::sub;\n" ~
		"constexpr type IntAlias = int;\n";
	auto parsed = creek.syntax.grammar.parseInto(grammar, store, source);
	assert(parsed.ok, "namespace snippet parses");
	state.cstRoot = parsed.root;
	assert(creek.emit_stmt.emitTranslationUnit(state, parsed.root), "namespace snippet emits");
	assert(creek.emit_state.lookupSymbol(state, "math::inner::sub") !is null, "qualified lookup finds sub");
	assert(creek.emit_state.lookupSymbol(state, "m::sub") !is null, "alias lookup finds sub");
	assert(creek.emit_state.lookupSymbol(state, "sub") !is null, "using lookup finds sub");
	assert(creek.emit_state.lookupTypedef(state, "IntAlias") == creek.types.builtinType(types, creek.types.TypeKind.int_), "constexpr type Alias = Type binds typedef");
}
