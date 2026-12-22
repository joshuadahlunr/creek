/// ECRS components for Creek source files, macro-expansion provenance, and promoted header modules (`PP-Origin`, `PP-Headers`, `PP-MacroPromote`).
/// Every loaded source file, preprocessed byte-range origin, exported header macro table, and promoted header DOIR module link lives as plain-data components inside the shared `ecrs.context.Context`.
module creek.components.source;

static import creek.driver;
static import doir.core.components.source;
static import doir.core.locations;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Maximum macro-expansion parent chain depth followed when resolving a diagnostic origin.
public alias maxOriginChainDepth = doir.core.components.source.maxOriginChainDepth;

/// Origin kind for a loaded Creek or C23 source file entity.
enum SourceOriginKind : ubyte {
	diskFile, /// File loaded from the local filesystem.
	builtinHeader, /// Embedded compiler-builtin freestanding header (`<stddef.h>`, `<stdarg.h>`, etc.).
	syntheticBuffer, /// In-memory source buffer supplied directly by tests or callers.
}

/// Distinguishes object-like from function-like C preprocessor macros.
enum MacroKind : ubyte {
	objectLike, /// `#define NAME body`
	functionLike, /// `#define NAME(a, b) body`
}

/// Whether a recorded macro entry defines or undefines a macro name.
enum MacroAction : ubyte {
	define, /// Defines or redefines the macro name.
	undefine, /// Undefines the macro name (`#undef`).
}

/// Whether a `MacroDefinition` accepts variadic (`...`) arguments.
enum MacroVariadic : ubyte {
	fixed, /// Fixed arity parameter list.
	variadic, /// Trailing `...` variadic parameter list.
}

/// Whether an external macro queried by a candidate header was defined when checked.
enum MacroPresence : ubyte {
	undefined, /// Macro was not defined when inspected by the header.
	defined, /// Macro was defined with the recorded replacement body when inspected.
}

/// Verbatim source text and path stored on a source-file entity in the shared ECRS store.
struct SourceFileOrigin {
	fp.string.String path; /// Canonical or display path of the source file; owned.
	fp.string.String text; /// Verbatim UTF-8 file text; owned.
	SourceOriginKind kind = SourceOriginKind.diskFile; /// Where the source bytes originated.
}

/// One macro or preprocessing expansion site recorded in the shared ECRS store.
public alias ExpansionSite = doir.core.components.source.ExpansionSite;

/// One half-open byte range `[expandedStart, expandedEnd)` in a preprocessed buffer mapped back to its original file and optional macro call site.
public alias OriginSpan = doir.core.components.source.OriginSpan;

/// Sorted non-overlapping provenance map attached to a preprocessed translation-unit entity.
public alias OriginMap = doir.core.components.source.OriginMap;

/// One C preprocessor macro definition or `#undef` recorded for replay across promoted header modules (`PP-MacroPromote`).
struct MacroDefinition {
	fp.string.String name; /// Macro identifier name; owned.
	fp.string.String body; /// Replacement token text (empty for `#undef`); owned.
	fp.dynarray.DynamicArray!(fp.string.String) parameters; /// Formal parameter names for `functionLike` macros; owned.
	MacroKind kind = MacroKind.objectLike; /// Object-like or function-like macro form.
	MacroVariadic variadic = MacroVariadic.fixed; /// Whether the macro accepts variadic arguments.
	MacroAction action = MacroAction.define; /// Define or undefine action.
	bool fromImportedHeader = false; /// True when replayed from an already-promoted child header module (`PP-MacroPromote`).
}

/// Snapshot of one external macro inspected by a candidate header during opportunistic promotion (`PP-Headers`).
struct QueriedMacro {
	fp.string.String name; /// External macro name queried by the header; owned.
	fp.string.String body; /// Replacement body when `presence == MacroPresence.defined`; owned.
	MacroPresence presence = MacroPresence.undefined; /// Whether the macro was defined when queried.
}

/// Exported macro table attached to a promoted header module entity for `#include` replay (`PP-MacroPromote`).
struct HeaderMacros {
	fp.dynarray.DynamicArray!MacroDefinition entries; /// Net macro definitions and undefines exported by the header.
}

/// One disk header file read transitively while building a promoted header module (`PP-Headers`).
struct HeaderDependency {
	fp.string.String path; /// Canonical disk path of the depended-on header; owned.
	ulong contentHash = 0; /// 64-bit FNV-1a hash of the header bytes when promoted.
}

/// Metadata attached to a promoted header DOIR module entity inside the shared ECRS store (`PP-Headers`).
struct PromotedHeader {
	fp.string.String canonicalPath; /// Resolved canonical header path; owned.
	fp.string.String moduleName; /// Deterministic DOIR namespace name for this header module; owned.
	fp.dynarray.DynamicArray!QueriedMacro queriedExternalMacros; /// External macros queried while building this module.
	fp.dynarray.DynamicArray!HeaderDependency includedDeps; /// Transitive disk header dependencies for cache invalidation.
	ulong queriedMacrosHash = 0; /// FNV-1a fingerprint of `queriedExternalMacros`.
	size_t promotedConstantCount = 0; /// Number of Tier 1-4 macros promoted to DOIR declarations.
	creek.driver.Dialect dialect = creek.driver.Dialect.strictC23; /// Dialect under which this header was promoted.
}

/// Relation linking a promoted header entity to its DOIR module namespace/root block entity (`E-Remap`-safe).
struct HeaderDoirRoot {
	mixin ecrs.relation.Relates!"root";
}

/// Relation attached to a translation-unit entity listing every promoted header module entity it imported (`E-Remap`-safe).
struct ImportedHeaders {
	mixin ecrs.relation.Relates;
}

/// Persistent ECRS component attached to a promoted header's DOIR root entity inside `.bin.doir` caches (`PP-Headers`).
/// Carries the compact encoded header metadata, macro table, type subgraph, and exports natively inside Tier 1 without sidecar files.
struct HeaderCachePayload {
	fp.dynarray.DynamicArray!ubyte data; /// Encoded Creek header payload bytes; owned.

	/// Encodes `self` into `output` for ECRS `.bin.doir` Tier-1 persistence.
	///
	/// Params:
	///   self = Source payload component.
	///   output = Destination byte buffer.
	///
	/// Returns: True on success, or false on allocation refusal.
	///
	/// Examples:
	/// ---
	/// static import fp.dynarray;
	/// HeaderCachePayload payload;
	/// scope(exit) payload.finalize();
	/// assert(fp.dynarray.pushBack(payload.data, cast(ubyte) 42));
	/// fp.dynarray.DynamicArray!ubyte encoded;
	/// scope(exit) fp.dynarray.free(encoded);
	/// assert(HeaderCachePayload.serialize(payload, encoded));
	/// const(ubyte)[] rest = fp.dynarray.slice(encoded);
	/// HeaderCachePayload decoded;
	/// scope(exit) decoded.finalize();
	/// assert(HeaderCachePayload.deserialize(decoded, rest));
	/// assert(rest.length == 0);
	/// assert(fp.dynarray.size(decoded.data) == 1);
	/// assert(decoded.data[0] == 42);
	/// ---
	static bool serialize(const ref HeaderCachePayload self, ref fp.dynarray.DynamicArray!ubyte output) @trusted @nogc nothrow {
		const bytes = fp.dynarray.slice(self.data);
		immutable ulong count = bytes.length;
		if (!fp.dynarray.concatenate(output, (cast(const(ubyte)*) &count)[0 .. count.sizeof])) return false;
		return count == 0 || fp.dynarray.concatenate(output, bytes);
	}

	/// Decodes `self` from `input`, advancing `input` past the consumed bytes.
	///
	/// Params:
	///   self = Empty payload component to populate.
	///   input = Input byte slice advanced past the decoded bytes.
	///
	/// Returns: True on success, or false if `input` is truncated or allocation fails.
	///
	/// Examples:
	/// ---
	/// HeaderCachePayload decoded;
	/// static immutable ubyte[2] bad = [1, 0];
	/// const(ubyte)[] slice = bad[];
	/// assert(!HeaderCachePayload.deserialize(decoded, slice));
	/// ---
	static bool deserialize(ref HeaderCachePayload self, ref const(ubyte)[] input) @trusted @nogc nothrow {
		if (input.length < ulong.sizeof) return false;
		ulong count = 0;
		fp.lifecycle.copy((cast(ubyte*) &count)[0 .. ulong.sizeof], input[0 .. ulong.sizeof]);
		auto rest = input[ulong.sizeof .. $];
		if (rest.length < count) return false;
		if (count > 0 && !fp.dynarray.concatenate(self.data, rest[0 .. cast(size_t) count])) return false;
		input = rest[cast(size_t) count .. $];
		return true;
	}

	/// Releases heap storage owned by this payload component.
	///
	/// Examples:
	/// ---
	/// HeaderCachePayload payload;
	/// payload.finalize();
	/// assert(payload.data.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(data);
	}
}


// --- lifecycle ---------------------------------------------------------------

/// Releases all owned strings inside `origin`, leaving it empty.
///
/// Params:
///   origin = Source file origin component to release.
///
/// Examples:
/// ---
/// SourceFileOrigin origin;
/// free(origin);
/// assert(origin.kind == SourceOriginKind.diskFile);
/// ---
void free(ref SourceFileOrigin origin) {
	fp.string.free(origin.path);
	fp.string.free(origin.text);
	origin = SourceFileOrigin.init;

	assert(origin.kind == SourceOriginKind.diskFile, "freed origin resets to default kind");
}

/// Releases all owned span storage inside `map`, leaving it empty.
///
/// Params:
///   map = Origin map to release.
///
/// Examples:
/// ---
/// OriginMap map;
/// free(map);
/// assert(validateInvariants(map));
/// ---
void free(ref OriginMap map) {
	fp.dynarray.free(map.spans);
	map = OriginMap.init;

	assert(validateInvariants(map), "freed origin map satisfies invariants");
}

/// Releases all owned strings and parameter names inside `definition`, leaving it empty.
///
/// Params:
///   definition = Macro definition to release.
///
/// Examples:
/// ---
/// MacroDefinition definition;
/// free(definition);
/// assert(definition.kind == MacroKind.objectLike);
/// ---
void free(ref MacroDefinition definition) {
	fp.string.free(definition.name);
	fp.string.free(definition.body);
	foreach (ref parameter; fp.dynarray.slice(definition.parameters))
		fp.string.free(parameter);
	fp.dynarray.free(definition.parameters);
	definition = MacroDefinition.init;

	assert(definition.kind == MacroKind.objectLike, "freed macro resets to objectLike");
}

/// Releases owned strings inside `queried`, leaving it empty.
///
/// Params:
///   queried = Queried macro record to release.
///
/// Examples:
/// ---
/// QueriedMacro queried;
/// free(queried);
/// assert(queried.presence == MacroPresence.undefined);
/// ---
void free(ref QueriedMacro queried) {
	fp.string.free(queried.name);
	fp.string.free(queried.body);
	queried = QueriedMacro.init;

	assert(queried.presence == MacroPresence.undefined, "freed queried macro resets presence");
}

/// Releases all macro entries inside `macros`, leaving it empty.
///
/// Params:
///   macros = Header macro table to release.
///
/// Examples:
/// ---
/// HeaderMacros macros;
/// free(macros);
/// assert(validateInvariants(macros));
/// ---
void free(ref HeaderMacros macros) {
	foreach (ref entry; fp.dynarray.slice(macros.entries))
		free(entry);
	fp.dynarray.free(macros.entries);
	macros = HeaderMacros.init;

	assert(validateInvariants(macros), "freed header macros satisfy invariants");
}

/// Releases all owned metadata inside `header`, leaving it empty.
///
/// Params:
///   header = Promoted header metadata to release.
///
/// Examples:
/// ---
/// PromotedHeader header;
/// free(header);
/// assert(header.promotedConstantCount == 0);
/// ---
void free(ref PromotedHeader header) {
	fp.string.free(header.canonicalPath);
	fp.string.free(header.moduleName);
	foreach (ref queried; fp.dynarray.slice(header.queriedExternalMacros))
		free(queried);
	fp.dynarray.free(header.queriedExternalMacros);
	foreach (ref dep; fp.dynarray.slice(header.includedDeps))
		fp.string.free(dep.path);
	fp.dynarray.free(header.includedDeps);
	header = PromotedHeader.init;

	assert(header.promotedConstantCount == 0, "freed promoted header resets counts");
}

/// Releases every owned `creek.components.source` component stored inside `store`.
/// Call this before `ecrs.context.free(store)` so no `fp.string.String` or `DynamicArray` leaks.
///
/// Params:
///   store = Shared ECRS context whose Creek source components should be freed.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// freeAllSourceComponents(store);
/// ---
void freeAllSourceComponents(ref ecrs.context.Context store) @trusted {
	foreach (entity; ecrs.context.entities(store)) {
		if (auto origin = ecrs.context.findForWriting!SourceFileOrigin(store, entity))
			free(*origin);
		if (auto map = ecrs.context.findForWriting!OriginMap(store, entity))
			free(*map);
		if (auto macros = ecrs.context.findForWriting!HeaderMacros(store, entity))
			free(*macros);
		if (auto promoted = ecrs.context.findForWriting!PromotedHeader(store, entity))
			free(*promoted);
	}
}


// --- operations and queries --------------------------------------------------

/// Clones `source` into a fresh `MacroDefinition`; returns an empty `Nullable` on allocation refusal.
///
/// Params:
///   source = Macro definition to deep-copy.
///
/// Returns: Owned clone of `source`, or empty `Nullable` on allocation refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// MacroDefinition original;
/// scope(exit) free(original);
/// original.name = fp.string.clone("EOF").get;
/// original.body = fp.string.clone("(-1)").get;
/// auto copy = cloneMacro(original);
/// assert(!copy.isNull);
/// auto owned = copy.get;
/// scope(exit) free(owned);
/// assert(fp.string.slice(owned.name) == "EOF");
/// ---
std.typecons.Nullable!MacroDefinition cloneMacro(ref const MacroDefinition source) {
	MacroDefinition copy;
	copy.kind = source.kind;
	copy.variadic = source.variadic;
	copy.action = source.action;
	copy.fromImportedHeader = source.fromImportedHeader;
	const nameClone = fp.string.clone(fp.string.slice(source.name));
	if (nameClone.isNull) {
		free(copy);
		return typeof(return).init;
	}
	copy.name = cast(fp.string.String) nameClone.get;
	const bodyClone = fp.string.clone(fp.string.slice(source.body));
	if (bodyClone.isNull) {
		free(copy);
		return typeof(return).init;
	}
	copy.body = cast(fp.string.String) bodyClone.get;
	foreach (ref parameter; fp.dynarray.slice(source.parameters)) {
		const parameterClone = fp.string.clone(fp.string.slice(parameter));
		if (parameterClone.isNull || !fp.dynarray.pushBack(copy.parameters, cast(fp.string.String) parameterClone.get)) {
			if (!parameterClone.isNull) {
				auto leftover = cast(fp.string.String) parameterClone.get;
				fp.string.free(leftover);
			}
			free(copy);
			return typeof(return).init;
		}
	}
	return typeof(return)(copy);
}

/// Registers a new `SourceFileOrigin` entity in `store` copying `path` and `text`.
/// Returns `ecrs.registry.invalidEntity` on allocation refusal, leaving `store` clean.
///
/// Params:
///   store = Shared ECRS context.
///   path = Display or canonical file path.
///   text = Verbatim UTF-8 file text.
///   kind = Origin category of the file.
///
/// Returns: Newly created file entity id, or `ecrs.registry.invalidEntity` on refusal.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) {
/// 	freeAllSourceComponents(store);
/// 	ecrs.context.free(store);
/// }
/// immutable file = registerSourceFile(store, "hello.c", "int main(void) { return 0; }");
/// assert(file != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId registerSourceFile(ref ecrs.context.Context store, const(char)[] path, const(char)[] text, SourceOriginKind kind = SourceOriginKind.diskFile) @trusted {
	SourceFileOrigin origin;
	origin.kind = kind;
	const pathCopy = fp.string.clone(path);
	const textCopy = fp.string.clone(text);
	if (pathCopy.isNull || textCopy.isNull) {
		if (!pathCopy.isNull) {
			auto ownedPath = cast(fp.string.String) pathCopy.get;
			fp.string.free(ownedPath);
		}
		if (!textCopy.isNull) {
			auto ownedText = cast(fp.string.String) textCopy.get;
			fp.string.free(ownedText);
		}
		return ecrs.registry.invalidEntity;
	}
	origin.path = cast(fp.string.String) pathCopy.get;
	origin.text = cast(fp.string.String) textCopy.get;

	immutable entity = ecrs.context.addEntity(store);
	if (entity == ecrs.registry.invalidEntity) {
		free(origin);
		return ecrs.registry.invalidEntity;
	}
	if (!ecrs.context.setComponent!SourceFileOrigin(store, entity, origin)) {
		free(origin);
		cast(void) ecrs.context.removeEntity(store, entity);
		return ecrs.registry.invalidEntity;
	}
	return entity;
}

/// Appends one monotonic `OriginSpan` to `map`, coalescing adjacent contiguous spans from the same source site (`doir.core.locations.appendOriginSpan`).
public alias appendOriginSpan = doir.core.locations.appendOriginSpan;

/// Finds the `OriginSpan` covering `byteOffset` in `map` via binary search (`doir.core.locations.lookupOrigin`).
public alias lookupOrigin = doir.core.locations.lookupOrigin;

/// Computes a deterministic 64-bit FNV-1a fingerprint over `queried`.
///
/// Params:
///   queried = Ordered external macro snapshots queried by a header.
///
/// Returns: 64-bit fingerprint hash (non-zero when `queried` is non-empty).
///
/// Examples:
/// ---
/// QueriedMacro[1] empty;
/// assert(hashQueriedMacros(empty[0 .. 0]) != 0);
/// ---
ulong hashQueriedMacros(const(QueriedMacro)[] queried) {
	ulong hash = 14_695_981_039_346_656_037UL;
	foreach (ref item; queried) {
		hash = mixBytes(hash, fp.string.slice(item.name));
		hash = (hash ^ cast(ubyte) item.presence) * 1_099_511_628_211UL;
		if (item.presence == MacroPresence.defined)
			hash = mixBytes(hash, fp.string.slice(item.body));
	}
	return hash;
}

// wrapper: OriginMap overload of creek.components.source.validateInvariants
/// Checks ordering and non-overlap invariants on `map`.
///
/// Params:
///   map = Origin map to validate.
///
/// Returns: True when every span is non-empty and sorted without overlap.
///
/// Examples:
/// ---
/// OriginMap map;
/// assert(validateInvariants(map));
/// ---
bool validateInvariants(ref const OriginMap map) {
	return doir.core.locations.validateOriginMap(map);
}

/// Checks structural invariants on `macros`.
///
/// Params:
///   macros = Header macro export table to validate.
///
/// Returns: True when every recorded entry has a non-empty macro name.
///
/// Examples:
/// ---
/// HeaderMacros macros;
/// assert(validateInvariants(macros));
/// ---
bool validateInvariants(ref const HeaderMacros macros) {
	foreach (ref entry; fp.dynarray.slice(macros.entries))
		if (fp.string.size(entry.name) == 0) return false;
	return true;
}


// --- helpers -----------------------------------------------------------------

private ulong mixBytes(ulong seed, const(char)[] bytes) {
	ulong hash = seed;
	foreach (character; bytes) {
		hash ^= cast(ubyte) character;
		hash *= 1_099_511_628_211UL;
	}
	hash ^= 0xFF;
	hash *= 1_099_511_628_211UL;
	return hash;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// OriginMap coalesces contiguous spans, separates disjoint spans, and resolves offsets via binary search.
	OriginMap map;
	scope(exit) free(map);
	assert(appendOriginSpan(map, OriginSpan(0, 3, 10, 13, ecrs.registry.EntityId(1))), "first span appended");
	assert(appendOriginSpan(map, OriginSpan(3, 6, 13, 16, ecrs.registry.EntityId(1))), "contiguous span coalesced");
	assert(fp.dynarray.size(map.spans) == 1, "contiguous spans merged into one");
	assert(appendOriginSpan(map, OriginSpan(6, 10, 0, 4, ecrs.registry.EntityId(2))), "disjoint file span appended");
	assert(fp.dynarray.size(map.spans) == 2, "disjoint span kept separate");
	const firstHit = lookupOrigin(map, 4);
	assert(!firstHit.isNull, "offset 4 resolves");
	assert(firstHit.get.fileEntity == ecrs.registry.EntityId(1), "offset 4 maps to file 1");
	const secondHit = lookupOrigin(map, 8);
	assert(!secondHit.isNull, "offset 8 resolves");
	assert(secondHit.get.fileEntity == ecrs.registry.EntityId(2), "offset 8 maps to file 2");
	assert(lookupOrigin(map, 10).isNull, "past-end offset returns empty");
}

@system unittest {
	// Registering source files and cloning macros inside an ECRS store frees cleanly without leaks.
	auto store = ecrs.context.create();
	scope(exit) {
		freeAllSourceComponents(store);
		ecrs.context.free(store);
	}
	immutable file = registerSourceFile(store, "test.c", "int x = 1;", SourceOriginKind.syntheticBuffer);
	assert(file != ecrs.registry.invalidEntity, "source file entity created");
	const origin = ecrs.context.getComponent!SourceFileOrigin(store, file);
	assert(fp.string.slice(origin.path) == "test.c", "stored path matches");
	assert(fp.string.slice(origin.text) == "int x = 1;", "stored text matches");

	MacroDefinition macroDef;
	scope(exit) free(macroDef);
	macroDef.name = fp.string.clone("ADD").get;
	macroDef.body = fp.string.clone("((a)+(b))").get;
	macroDef.kind = MacroKind.functionLike;
	assert(fp.dynarray.pushBack(macroDef.parameters, fp.string.clone("a").get), "param a added");
	assert(fp.dynarray.pushBack(macroDef.parameters, fp.string.clone("b").get), "param b added");
	const cloned = cloneMacro(macroDef);
	assert(!cloned.isNull, "macro cloned");
	auto owned = cast(MacroDefinition) cloned.get;
	scope(exit) free(owned);
	assert(fp.string.slice(owned.name) == "ADD", "cloned name matches");
	assert(fp.dynarray.size(owned.parameters) == 2, "cloned parameters preserved");
}
