/// Pure-ECRS `.bin.doir` on-disk cache (`_creek_headers/*.bin.doir`) for promoted C23/Creek header DOIR modules (`PP-Headers`).
/// Persists Creek header metadata, `HeaderMacros`, canonical `TypeTable` subgraphs, and `HeaderExports` inside a `HeaderCachePayload` ECRS component staged natively by `doir.core.modules`, with `ModuleHeader.sourceHash` and `ModuleHeader.pasted` driving staleness checks (zero sidecars).
module creek.header_codec;

static import creek.components.source;
static import creek.driver;
static import creek.emit_state;
static import creek.preprocess;
static import creek.preprocess_macro;
static import creek.types;
static import doir.core.builders;
static import doir.core.evaluation;
static import doir.core.modifiers;
static import doir.core.modules;
static import doir.core.positions;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.io.directory;
static import fp.io.file;
static import fp.os;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Creek payload schema version embedded inside `HeaderCachePayload.data` within `.bin.doir` Tier 1.
enum uint headerPayloadVersion = 12;
private enum size_t builtinTypeCount = 23;

/// Maximum serialized type-graph entries accepted from a cached header payload.
enum uint maxCachedTypes = 65_536;

/// Deserialized header bundle loaded from a validated `.bin.doir` header cache entry.
/// Release with `scope(exit) free(loaded)` unless ownership of its components is moved into ECRS.
struct LoadedDiskHeader {
	creek.components.source.PromotedHeader meta; /// Promoted header metadata and queried macros; owned.
	creek.components.source.HeaderMacros macros; /// Exported preprocessor macro delta; owned.
	creek.emit_state.HeaderExports exports; /// Re-interned typedefs, tags, symbols, and promoted exports; owned.
	bool ok = false; /// True when the cache entry loaded and passed all staleness checks.
}


// --- lifecycle & hashing -----------------------------------------------------

/// Releases all owned buffers inside `loaded`.
///
/// Params:
///   loaded = Loaded disk header bundle to release.
///
/// Examples:
/// ---
/// LoadedDiskHeader loaded;
/// free(loaded);
/// assert(!loaded.ok);
/// ---
void free(ref LoadedDiskHeader loaded) {
	creek.components.source.free(loaded.meta);
	creek.components.source.free(loaded.macros);
	creek.emit_state.freeHeaderExports(loaded.exports);
	loaded = LoadedDiskHeader.init;
}

/// Computes the deterministic 64-bit FNV-1a hash of `bytes`.
///
/// Params:
///   bytes = Input UTF-8 or binary slice.
///
/// Returns: 64-bit FNV-1a digest.
///
/// Examples:
/// ---
/// assert(hashBytes("stdio.h") == hashBytes("stdio.h"));
/// assert(hashBytes("stdio.h") != hashBytes("stdint.h"));
/// ---
ulong hashBytes(const(char)[] bytes) @safe {
	ulong digest = 14_695_981_039_346_656_037UL;
	foreach (byteChar; bytes) {
		digest ^= cast(ubyte) byteChar;
		digest *= 1_099_511_628_211UL;
	}
	return digest;
}

/// Computes the deterministic `.bin.doir` cache file path under `cacheDir` for `(canonicalPath, dialect)`.
///
/// Params:
///   cacheDir = Directory storing `.bin.doir` cache files (typically `<moduleRoot>/_creek_headers`).
///   canonicalPath = Canonical header path (or `<builtin>/name`).
///   dialect = Active language dialect.
///
/// Returns: Owned cache file path string, or empty on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import fp.string;
/// auto path = diskCacheFilePath("/tmp/cache", "/usr/include/stdio.h", creek.driver.Dialect.strictC23);
/// scope(exit) fp.string.free(path);
/// assert(fp.string.endsWith(fp.string.slice(path), ".bin.doir"));
/// ---
fp.string.String diskCacheFilePath(const(char)[] cacheDir, const(char)[] canonicalPath, creek.driver.Dialect dialect) {
	size_t baseStart = canonicalPath.length;
	while (baseStart > 0 && canonicalPath[baseStart - 1] != '/') --baseStart;
	const base = canonicalPath[baseStart .. $];

	fp.string.String output;
	if (!fp.string.concatenate(output, cacheDir)) return fp.string.String.init;
	if (cacheDir.length > 0 && cacheDir[$ - 1] != '/') {
		if (!fp.string.concatenate(output, "/")) {
			fp.string.free(output);
			return fp.string.String.init;
		}
	}
	foreach (byteChar; base) {
		immutable char mapped = (fp.string.ascii.isLetter(byteChar) || fp.string.ascii.isDigit(byteChar)) ? byteChar : '_';
		immutable char[1] single = [mapped];
		if (!fp.string.concatenate(output, single[])) {
			fp.string.free(output);
			return fp.string.String.init;
		}
	}
	immutable ulong pathDigest = hashBytes(canonicalPath);
	char[16] hexDigits;
	static immutable char[16] hexTable = "0123456789abcdef";
	foreach (offset; 0 .. 16)
		hexDigits[15 - offset] = hexTable[(pathDigest >> (offset * 4)) & 0xFU];
	const suffix = dialect == creek.driver.Dialect.creek ? "_ck.bin.doir" : "_c23.bin.doir";
	if (!fp.string.concatenate(output, "_") || !fp.string.concatenate(output, hexDigits[]) || !fp.string.concatenate(output, suffix)) {
		fp.string.free(output);
		return fp.string.String.init;
	}
	return output;
}


// --- on-disk `.bin.doir` write & staleness-checked read ----------------------

/// Serializes one promoted header as a pure-ECRS `.bin.doir` module under `cacheDir` atomically.
/// Transitive `#include` dependencies live natively in `ModuleHeader.pasted`, and Creek exports live in a `HeaderCachePayload` ECRS component on the root entity.
///
/// Params:
///   cacheDir = Destination cache directory (`<moduleRoot>/_creek_headers`).
///   meta = Promoted header metadata.
///   contentHash = 64-bit FNV-1a hash of the header's raw source bytes.
///   includedDeps = Transitive disk headers read while preprocessing this header.
///   macros = Exported macro delta.
///   exports = Captured typedefs, tags, symbols, and promoted Tier 1–4 exports.
///   types = Session canonical C23 type table.
///
/// Returns: True if the `.bin.doir` cache file was written atomically, or false on I/O or allocation failure.
///
/// Examples:
/// ---
/// creek.components.source.PromotedHeader meta;
/// creek.components.source.HeaderMacros macros;
/// creek.emit_state.HeaderExports exports;
/// creek.types.TypeTable types;
/// assert(!writeDiskHeaderModule("", meta, 0, null, macros, exports, types));
/// ---
bool writeDiskHeaderModule(const(char)[] cacheDir, ref const creek.components.source.PromotedHeader meta, ulong contentHash, const(creek.preprocess.IncludedDep)[] includedDeps, ref const creek.components.source.HeaderMacros macros, ref const creek.emit_state.HeaderExports exports, ref const creek.types.TypeTable types) @trusted {
	if (cacheDir.length == 0 || !ensureDirectoryPath(cacheDir)) return false;
	if (!doir.core.modules.registerPersistentComponent!(creek.components.source.HeaderCachePayload)())
		return false;

	auto finalPath = diskCacheFilePath(cacheDir, fp.string.slice(meta.canonicalPath), meta.dialect);
	if (fp.string.size(finalPath) == 0) return false;
	scope(exit) fp.string.free(finalPath);
	const tmpJoin = fp.string.joined(fp.string.slice(finalPath), ".tmp");
	if (tmpJoin.isNull) return false;
	auto tmpPath = cast(fp.string.String) tmpJoin.get;
	scope(exit) fp.string.free(tmpPath);

	ByteWriter writer;
	if (!serializeHeaderPayload(writer, meta, macros, exports, types)) {
		fp.dynarray.free(writer.bytes);
		return false;
	}

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto root = doir.core.builders.createRoot(store);
	if (root.block == ecrs.registry.invalidEntity) {
		fp.dynarray.free(writer.bytes);
		return false;
	}
	auto payload = creek.components.source.HeaderCachePayload(writer.bytes);
	if (!ecrs.context.setComponent!(creek.components.source.HeaderCachePayload)(store, root.block, payload)) {
		payload.finalize();
		return false;
	}

	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	if (!doir.core.evaluation.addLevel(evaluation, root.block)) return false;
	cast(void) doir.core.modifiers.freeze(evaluation, root.block);

	fp.dynarray.DynamicArray!(doir.core.modules.PastedInput) pasted;
	scope(exit) fp.dynarray.free(pasted);
	foreach (ref dep; includedDeps)
		if (!fp.dynarray.pushBack(pasted, doir.core.modules.PastedInput(fp.string.slice(dep.path), dep.contentHash)))
			return false;

	doir.core.modules.WriteOptions options;
	options.sourcePath = fp.string.slice(meta.canonicalPath);
	options.sourceHash = contentHash;
	options.pasted = fp.dynarray.slice(pasted);
	options.includeAll = true;
	options.eagerBodies = true;
	const written = doir.core.modules.writeModule(evaluation, root.block, options);
	if (written.isNull) return false;
	auto serialized = cast(doir.core.modules.SerializedModule) written.get;
	scope(exit) doir.core.modules.free(serialized);

	const rawSlice = cast(const(char)[]) fp.dynarray.slice(serialized.bytes);
	if (!fp.io.writeFile(fp.string.slice(tmpPath), rawSlice)) return false;
	if (fp.io.file.renameFile(fp.string.slice(tmpPath), fp.string.slice(finalPath)) != fp.os.OsError.none) {
		cast(void) fp.io.file.removeFile(fp.string.slice(tmpPath));
		return false;
	}
	return true;
}

/// Attempts to load and validate a `.bin.doir` header cache entry from `cacheDir`, re-interning its type subgraph into `targetTypes`.
/// Validates `ModuleHeader.sourceHash`, `ModuleHeader.sourcePath`, and every `ModuleHeader.pasted` dependency before touching Tier 1.
///
/// Params:
///   cacheDir = Cache directory (`<moduleRoot>/_creek_headers`).
///   canonicalPath = Canonical header path.
///   rawText = Current raw source text of the header.
///   dialect = Active language dialect.
///   callerMacros = Caller's active macro table for `queriedExternalMacros` validation.
///   targetTypes = Destination canonical C23 type table receiving re-interned composite types.
///   output = Output `LoadedDiskHeader` populated on cache hit.
///
/// Returns: True on validated cache hit (`output.ok == true`), or false on miss or staleness.
///
/// Examples:
/// ---
/// creek.preprocess_macro.MacroTable macros;
/// creek.types.TypeTable types;
/// LoadedDiskHeader loaded;
/// assert(!tryReadDiskHeaderModule("", "/usr/include/stdio.h", "", creek.driver.Dialect.strictC23, macros, types, loaded));
/// ---
bool tryReadDiskHeaderModule(const(char)[] cacheDir, const(char)[] canonicalPath, const(char)[] rawText, creek.driver.Dialect dialect, ref const creek.preprocess_macro.MacroTable callerMacros, ref creek.types.TypeTable targetTypes, ref LoadedDiskHeader output) @trusted {
	free(output);
	if (cacheDir.length == 0) return false;
	if (!doir.core.modules.registerPersistentComponent!(creek.components.source.HeaderCachePayload)())
		return false;

	auto filePath = diskCacheFilePath(cacheDir, canonicalPath, dialect);
	if (fp.string.size(filePath) == 0) return false;
	scope(exit) fp.string.free(filePath);

	const read = fp.io.readFile(fp.string.slice(filePath));
	if (read.isNull) return false;
	auto ownedBytes = cast(fp.string.String) read.get;
	scope(exit) fp.string.free(ownedBytes);
	const rawBytes = cast(const(ubyte)[]) fp.string.slice(ownedBytes);

	const parsedHeader = doir.core.modules.readHeader(rawBytes);
	if (parsedHeader.isNull) return false;
	auto header = cast(doir.core.modules.ModuleHeader) parsedHeader.get;
	scope(exit) doir.core.modules.free(header);

	if (header.sourceHash != hashBytes(rawText) || fp.string.slice(header.sourcePath) != canonicalPath)
		return false;
	if (!validatePastedDeps(fp.dynarray.slice(header.pasted), output.meta.includedDeps)) {
		free(output);
		return false;
	}

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable loadedRoot = doir.core.modules.loadModuleInterface(evaluation, ecrs.registry.invalidEntity, rawBytes, fp.string.slice(filePath), 0, doir.core.modules.TargetCheck.ignore);
	if (loadedRoot == ecrs.registry.invalidEntity) {
		free(output);
		return false;
	}
	const payload = ecrs.context.findComponent!(creek.components.source.HeaderCachePayload)(store, loadedRoot);
	if (payload is null) {
		free(output);
		return false;
	}

	ByteReader reader;
	reader.bytes = fp.dynarray.slice(payload.data);
	if (!deserializeAndValidatePayload(reader, canonicalPath, dialect, callerMacros, targetTypes, output)) {
		free(output);
		return false;
	}
	output.ok = true;
	return true;
}

private bool validatePastedDeps(const(doir.core.modules.PastedDep)[] pasted, ref fp.dynarray.DynamicArray!(creek.components.source.HeaderDependency) output) {
	foreach (ref dep; pasted) {
		const pathSlice = fp.string.slice(dep.path);
		const diskRead = fp.io.readFile(pathSlice);
		if (diskRead.isNull) return false;
		auto diskBytes = cast(fp.string.String) diskRead.get;
		scope(exit) fp.string.free(diskBytes);
		if (hashBytes(fp.string.slice(diskBytes)) != dep.textHash) return false;
		const pathCopy = fp.string.clone(pathSlice);
		if (pathCopy.isNull) return false;
		auto ownedPath = cast(fp.string.String) pathCopy.get;
		if (!fp.dynarray.pushBack(output, creek.components.source.HeaderDependency(ownedPath, dep.textHash))) {
			fp.string.free(ownedPath);
			return false;
		}
	}
	return true;
}


// --- binary codec helpers ----------------------------------------------------

private struct ByteWriter {
	fp.dynarray.DynamicArray!ubyte bytes;
}

private struct ByteReader {
	const(ubyte)[] bytes;
	size_t cursor = 0;
	bool failed = false;
}

private bool writeU32(ref ByteWriter writer, uint datum) {
	foreach (shift; 0 .. 4)
		if (!fp.dynarray.pushBack(writer.bytes, cast(ubyte) ((datum >> (shift * 8)) & 0xFFU))) return false;
	return true;
}

private bool writeU64(ref ByteWriter writer, ulong datum) {
	foreach (shift; 0 .. 8)
		if (!fp.dynarray.pushBack(writer.bytes, cast(ubyte) ((datum >> (shift * 8)) & 0xFFUL))) return false;
	return true;
}

private bool writeDouble(ref ByteWriter writer, double datum) @trusted {
	immutable ulong bits = *cast(const(ulong)*) &datum;
	return writeU64(writer, bits);
}

private bool writeSlice(ref ByteWriter writer, const(char)[] text) {
	if (!writeU32(writer, cast(uint) text.length)) return false;
	foreach (byteChar; text)
		if (!fp.dynarray.pushBack(writer.bytes, cast(ubyte) byteChar)) return false;
	return true;
}

private ubyte readByte(ref ByteReader reader) {
	if (reader.failed || reader.cursor >= reader.bytes.length) {
		reader.failed = true;
		return 0;
	}
	return reader.bytes[reader.cursor++];
}

private uint readU32(ref ByteReader reader) {
	if (reader.failed || reader.cursor + 4 > reader.bytes.length) {
		reader.failed = true;
		return 0;
	}
	uint accumulator = 0;
	foreach (shift; 0 .. 4)
		accumulator |= cast(uint) reader.bytes[reader.cursor++] << (shift * 8);
	return accumulator;
}

private ulong readU64(ref ByteReader reader) {
	if (reader.failed || reader.cursor + 8 > reader.bytes.length) {
		reader.failed = true;
		return 0;
	}
	ulong accumulator = 0;
	foreach (shift; 0 .. 8)
		accumulator |= cast(ulong) reader.bytes[reader.cursor++] << (shift * 8);
	return accumulator;
}

private double readDouble(ref ByteReader reader) @trusted {
	immutable bits = readU64(reader);
	if (reader.failed) return 0.0;
	return *cast(const(double)*) &bits;
}

private bool readString(ref ByteReader reader, ref fp.string.String output) {
	immutable length = readU32(reader);
	if (reader.failed || reader.cursor + length > reader.bytes.length) {
		reader.failed = true;
		return false;
	}
	const text = cast(const(char)[]) reader.bytes[reader.cursor .. reader.cursor + length];
	reader.cursor += length;
	if (length == 0) {
		output = fp.string.String.init;
		return true;
	}
	const copy = fp.string.clone(text);
	if (copy.isNull) return false;
	output = cast(fp.string.String) copy.get;
	return true;
}

private bool ensureDirectoryPath(const(char)[] path) {
	if (path.length == 0) return false;
	fp.string.String prefix;
	scope(exit) fp.string.free(prefix);
	size_t cursor = 0;
	if (path[0] == '/') {
		if (!fp.string.concatenate(prefix, "/")) return false;
		cursor = 1;
	}
	while (cursor < path.length) {
		immutable segStart = cursor;
		while (cursor < path.length && path[cursor] != '/') ++cursor;
		const segment = path[segStart .. cursor];
		if (segment.length > 0) {
			if (fp.string.size(prefix) > 0 && fp.string.slice(prefix)[$ - 1] != '/')
				if (!fp.string.concatenate(prefix, "/")) return false;
			if (!fp.string.concatenate(prefix, segment)) return false;
			immutable createResult = fp.io.directory.createDirectory(fp.string.slice(prefix));
			if (createResult != fp.os.OsError.none && createResult != fp.os.OsError.alreadyExists) return false;
		}
		if (cursor < path.length && path[cursor] == '/') ++cursor;
	}
	return true;
}


// --- payload serialization ---------------------------------------------------

private struct TypeIndexMap {
	fp.dynarray.DynamicArray!(creek.types.TypeId) compactToOriginal;
	fp.dynarray.DynamicArray!uint originalToCompact;
}

private bool serializeHeaderPayload(ref ByteWriter writer, ref const creek.components.source.PromotedHeader meta, ref const creek.components.source.HeaderMacros macros, ref const creek.emit_state.HeaderExports exports, ref const creek.types.TypeTable types) {
	if (!writeU32(writer, headerPayloadVersion)
		|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) meta.dialect)
		|| !writeU64(writer, meta.queriedMacrosHash)
		|| !writeU32(writer, cast(uint) meta.promotedConstantCount)
		|| !writeSlice(writer, fp.string.slice(meta.canonicalPath)))
		return false;

	if (!writeQueriedMacros(writer, fp.dynarray.slice(meta.queriedExternalMacros))) return false;
	if (!writeHeaderMacros(writer, macros)) return false;

	TypeIndexMap typeMap;
	scope(exit) {
		fp.dynarray.free(typeMap.compactToOriginal);
		fp.dynarray.free(typeMap.originalToCompact);
	}
	if (!buildTypeSubgraph(types, exports, typeMap)) return false;
	if (!writeTypeSubgraph(writer, types, typeMap)) return false;
	return writeHeaderExports(writer, exports, typeMap);
}

private bool writeQueriedMacros(ref ByteWriter writer, const(creek.components.source.QueriedMacro)[] queried) {
	if (!writeU32(writer, cast(uint) queried.length)) return false;
	foreach (ref item; queried) {
		if (!writeSlice(writer, fp.string.slice(item.name))
			|| !writeSlice(writer, fp.string.slice(item.body))
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) item.presence))
			return false;
	}
	return true;
}

private bool writeHeaderMacros(ref ByteWriter writer, ref const creek.components.source.HeaderMacros macros) {
	const entries = fp.dynarray.slice(macros.entries);
	if (!writeU32(writer, cast(uint) entries.length)) return false;
	foreach (ref entry; entries) {
		if (!writeSlice(writer, fp.string.slice(entry.name))
			|| !writeSlice(writer, fp.string.slice(entry.body))
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.kind)
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.action)
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.variadic))
			return false;
		const parameters = fp.dynarray.slice(entry.parameters);
		if (!writeU32(writer, cast(uint) parameters.length)) return false;
		foreach (ref parameterName; parameters)
			if (!writeSlice(writer, fp.string.slice(parameterName))) return false;
	}
	return true;
}

private bool buildTypeSubgraph(ref const creek.types.TypeTable types, ref const creek.emit_state.HeaderExports exports, ref TypeIndexMap typeMap) {
	immutable totalTypes = fp.dynarray.size(types.entries);
	foreach (_; 0 .. totalTypes)
		if (!fp.dynarray.pushBack(typeMap.originalToCompact, uint.max)) return false;
	foreach (builtinIndex; 0 .. builtinTypeCount) {
		if (builtinIndex >= totalTypes) break;
		typeMap.originalToCompact[builtinIndex] = cast(uint) builtinIndex;
		if (!fp.dynarray.pushBack(typeMap.compactToOriginal, cast(creek.types.TypeId) builtinIndex)) return false;
	}
	foreach (ref item; fp.dynarray.slice(exports.typedefs))
		if (!markReachableType(types, item.typeId, typeMap, 0)) return false;
	foreach (ref item; fp.dynarray.slice(exports.tags))
		if (!markReachableType(types, item.typeId, typeMap, 0)) return false;
	foreach (ref item; fp.dynarray.slice(exports.symbols)) {
		if (!markReachableType(types, item.typeId, typeMap, 0)) return false;
		if (item.comptimeTypeVal != creek.types.invalidType && !markReachableType(types, item.comptimeTypeVal, typeMap, 0)) return false;
	}
	foreach (ref item; fp.dynarray.slice(exports.promotedExports))
		if (!markReachableType(types, item.typeId, typeMap, 0)) return false;
	foreach (ref nsItem; fp.dynarray.slice(exports.namespaces)) {
		if (nsItem.ownerTypeId != creek.types.invalidType && !markReachableType(types, nsItem.ownerTypeId, typeMap, 0))
			return false;
		foreach (ref item; fp.dynarray.slice(nsItem.typedefs))
			if (!markReachableType(types, item.typeId, typeMap, 0)) return false;
		foreach (ref item; fp.dynarray.slice(nsItem.tags))
			if (!markReachableType(types, item.typeId, typeMap, 0)) return false;
		foreach (ref item; fp.dynarray.slice(nsItem.symbols)) {
			if (!markReachableType(types, item.typeId, typeMap, 0)) return false;
			if (item.comptimeTypeVal != creek.types.invalidType && !markReachableType(types, item.comptimeTypeVal, typeMap, 0)) return false;
		}
	}
	return true;
}

// bounded: `128`, recursive C23 type reachability walk with cycle detection via `originalToCompact`
private bool markReachableType(ref const creek.types.TypeTable types, creek.types.TypeId typeId, ref TypeIndexMap typeMap, size_t depth) {
	if (typeId == creek.types.invalidType || typeId >= fp.dynarray.size(types.entries) || depth >= 128)
		return true;
	if (typeMap.originalToCompact[typeId] != uint.max) return true;
	immutable compactIndex = cast(uint) fp.dynarray.size(typeMap.compactToOriginal);
	typeMap.originalToCompact[typeId] = compactIndex;
	if (!fp.dynarray.pushBack(typeMap.compactToOriginal, typeId)) return false;

	const entry = &creek.types.typeOf(types, typeId);
	if (entry.kind == creek.types.TypeKind.pointer || entry.kind == creek.types.TypeKind.array || entry.kind == creek.types.TypeKind.slice)
		return markReachableType(types, entry.inner, typeMap, depth + 1);
	if (entry.kind == creek.types.TypeKind.function_) {
		if (!markReachableType(types, entry.inner, typeMap, depth + 1)) return false;
		foreach (parameterType; fp.dynarray.slice(entry.parameters))
			if (!markReachableType(types, parameterType, typeMap, depth + 1)) return false;
	} else if (entry.kind == creek.types.TypeKind.record) {
		foreach (ref field; fp.dynarray.slice(entry.fields))
			if (!markReachableType(types, field.fieldType, typeMap, depth + 1)) return false;
		if (entry.isTaggedUnion) {
			if (!markReachableType(types, entry.tagEnumType, typeMap, depth + 1)
				|| !markReachableType(types, entry.payloadUnionType, typeMap, depth + 1))
				return false;
			foreach (ref variant; fp.dynarray.slice(entry.variants))
				if (!markReachableType(types, variant.payloadType, typeMap, depth + 1)) return false;
		}
	}
	return true;
}

private uint mapType(ref const TypeIndexMap typeMap, creek.types.TypeId original) {
	if (original == creek.types.invalidType || original >= fp.dynarray.size(typeMap.originalToCompact))
		return uint.max;
	return typeMap.originalToCompact[original];
}

private bool writeTypeSubgraph(ref ByteWriter writer, ref const creek.types.TypeTable types, ref const TypeIndexMap typeMap) {
	const list = fp.dynarray.slice(typeMap.compactToOriginal);
	if (!writeU32(writer, cast(uint) list.length)) return false;
	foreach (originalId; list) {
		if (!writeOneTypeEntry(writer, creek.types.typeOf(types, originalId), typeMap))
			return false;
	}
	return true;
}

private bool writeOneTypeEntry(ref ByteWriter writer, ref const creek.types.CType entry, ref const TypeIndexMap typeMap) {
	immutable ubyte basicFlags = cast(ubyte) ((entry.recordComplete ? 1 : 0) | (entry.isPacked ? 2 : 0)
		| (entry.arrayConstElements ? 4 : 0) | (entry.isTaggedUnion ? 8 : 0) | (entry.isScopedEnum ? 16 : 0));
	immutable ubyte cxxRecordBits = cast(ubyte) ((entry.isCxxClass ? 1 : 0) | (entry.hasCxxNonTrivial ? 2 : 0)
		| (entry.hasCxxUserCtor ? 4 : 0) | (entry.hasCxxVtable ? 8 : 0));
	if (!fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.kind)
		|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.recordKind)
		|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.variadic)
		|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.pointerQuals)
		|| !fp.dynarray.pushBack(writer.bytes, basicFlags)
		|| !fp.dynarray.pushBack(writer.bytes, cxxRecordBits)
		|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.attrSpec.kind)
		|| !writeU32(writer, entry.attrSpec.targets)
		|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) entry.attrSpec.policy)
		|| !writeU32(writer, mapType(typeMap, entry.inner))
		|| !writeU64(writer, cast(ulong) entry.arraySize)
		|| !writeU64(writer, cast(ulong) entry.recordAlignBytes)
		|| !writeSlice(writer, fp.string.slice(entry.tagName)))
		return false;
	if (!writeTypeFieldList(writer, fp.dynarray.slice(entry.fields), typeMap)) return false;
	const parameters = fp.dynarray.slice(entry.parameters);
	if (!writeU32(writer, cast(uint) parameters.length)) return false;
	foreach (parameterType; parameters)
		if (!writeU32(writer, mapType(typeMap, parameterType))) return false;
	return !entry.isTaggedUnion || writeTaggedUnionSubgraph(writer, entry, typeMap);
}

private bool writeTypeFieldList(ref ByteWriter writer, const(creek.types.FieldEntry)[] fields, ref const TypeIndexMap typeMap) {
	if (!writeU32(writer, cast(uint) fields.length)) return false;
	foreach (ref field; fields) {
		immutable ubyte flags = cast(ubyte) ((field.isBackingStorage ? 1 : 0) | (cast(ubyte) field.mutability << 1)
			| (field.isUsing ? 8 : 0) | (field.isVolatile ? 16 : 0) | (field.isAtomic ? 32 : 0));
		if (!writeSlice(writer, fp.string.slice(field.name))
			|| !writeU32(writer, mapType(typeMap, field.fieldType))
			|| !writeU32(writer, field.backingFieldIndex == fp.pointer.notFound ? uint.max : cast(uint) field.backingFieldIndex)
			|| !writeU64(writer, cast(ulong) field.alignBytes)
			|| !writeU32(writer, field.bitWidth)
			|| !writeU32(writer, field.bitOffset)
			|| !fp.dynarray.pushBack(writer.bytes, flags))
			return false;
	}
	return true;
}

private bool writeTaggedUnionSubgraph(ref ByteWriter writer, ref const creek.types.CType entry, ref const TypeIndexMap typeMap) {
	if (!writeU32(writer, mapType(typeMap, entry.tagEnumType))
		|| !writeU32(writer, mapType(typeMap, entry.payloadUnionType))
		|| !writeU32(writer, cast(uint) fp.dynarray.size(entry.variants)))
		return false;
	foreach (ref variant; fp.dynarray.slice(entry.variants)) {
		immutable ubyte vFlags = cast(ubyte) ((variant.hasPayload ? 1 : 0) | (variant.isTuplePayload ? 2 : 0) | (variant.isVoidPayload ? 4 : 0));
		if (!writeSlice(writer, fp.string.slice(variant.name))
			|| !writeU64(writer, cast(ulong) variant.tagValue)
			|| !writeU32(writer, mapType(typeMap, variant.payloadType))
			|| !fp.dynarray.pushBack(writer.bytes, vFlags))
			return false;
	}
	return true;
}

private bool writeHeaderExports(ref ByteWriter writer, ref const creek.emit_state.HeaderExports exports, ref const TypeIndexMap typeMap) {
	if (!writeTypedefList(writer, fp.dynarray.slice(exports.typedefs), typeMap)) return false;
	if (!writeTagList(writer, fp.dynarray.slice(exports.tags), typeMap)) return false;
	if (!writeSymbolList(writer, fp.dynarray.slice(exports.symbols), typeMap)) return false;
	if (!writePromotedExports(writer, fp.dynarray.slice(exports.promotedExports), typeMap)) return false;
	return writeExportedNamespaces(writer, fp.dynarray.slice(exports.namespaces), typeMap);
}

private bool writeTypedefList(ref ByteWriter writer, const(creek.emit_state.TypedefEntry)[] typedefs, ref const TypeIndexMap typeMap) {
	if (!writeU32(writer, cast(uint) typedefs.length)) return false;
	foreach (ref item; typedefs) {
		if (!writeSlice(writer, fp.string.slice(item.name))
			|| !writeU32(writer, mapType(typeMap, item.typeId))
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) item.qualifiers))
			return false;
	}
	return true;
}

private bool writeTagList(ref ByteWriter writer, const(creek.emit_state.TagEntry)[] tags, ref const TypeIndexMap typeMap) {
	if (!writeU32(writer, cast(uint) tags.length)) return false;
	foreach (ref item; tags) {
		if (!writeSlice(writer, fp.string.slice(item.name)) || !writeU32(writer, mapType(typeMap, item.typeId)))
			return false;
	}
	return true;
}

private bool writeSymbolList(ref ByteWriter writer, const(creek.emit_state.SymbolEntry)[] symbols, ref const TypeIndexMap typeMap) {
	if (!writeU32(writer, cast(uint) symbols.length)) return false;
	foreach (ref sym; symbols) {
		immutable ubyte flags = cast(ubyte) ((sym.isUnsignedConstant ? 1 : 0) | (sym.isStatic ? 2 : 0)
			| (sym.isVolatile ? 4 : 0) | (sym.isAtomic ? 8 : 0) | (sym.isThreadLocal ? 16 : 0)
			| (sym.hasConstexprValue ? 32 : 0) | (sym.isConst ? 64 : 0) | (sym.isNoreturn ? 128 : 0));
		if (!writeSlice(writer, fp.string.slice(sym.name))
			|| !writeSlice(writer, fp.string.slice(sym.linkName))
			|| !writeU32(writer, mapType(typeMap, sym.typeId))
			|| !writeU32(writer, mapType(typeMap, sym.comptimeTypeVal))
			|| !writeU64(writer, cast(ulong) sym.constantValue)
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) sym.kind)
			|| !fp.dynarray.pushBack(writer.bytes, flags)
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) sym.attrSpec.kind)
			|| !writeU32(writer, sym.attrSpec.targets)
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) sym.attrSpec.policy))
			return false;
	}
	return true;
}

private bool writeExportedNamespaces(ref ByteWriter writer, const(creek.emit_state.ExportedNamespace)[] namespaces, ref const TypeIndexMap typeMap) {
	if (!writeU32(writer, cast(uint) namespaces.length)) return false;
	foreach (ref nsItem; namespaces) {
		if (!writeSlice(writer, fp.string.slice(nsItem.fullPath))
			|| !writeU32(writer, mapType(typeMap, nsItem.ownerTypeId))
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) (nsItem.isDoirPassthrough ? 1 : 0))
			|| !writeSlice(writer, fp.string.slice(nsItem.doirPath))
			|| !writeTypedefList(writer, fp.dynarray.slice(nsItem.typedefs), typeMap)
			|| !writeTagList(writer, fp.dynarray.slice(nsItem.tags), typeMap)
			|| !writeSymbolList(writer, fp.dynarray.slice(nsItem.symbols), typeMap))
			return false;
	}
	return true;
}

private bool writePromotedExports(ref ByteWriter writer, const(creek.emit_state.PromotedExport)[] promoted, ref const TypeIndexMap typeMap) {
	if (!writeU32(writer, cast(uint) promoted.length)) return false;
	foreach (ref item; promoted) {
		if (!writeSlice(writer, fp.string.slice(item.name))
			|| !writeSlice(writer, fp.string.slice(item.textValue))
			|| !writeU32(writer, mapType(typeMap, item.typeId))
			|| !writeU64(writer, cast(ulong) item.signedValue)
			|| !writeDouble(writer, item.floatValue)
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) item.kind)
			|| !fp.dynarray.pushBack(writer.bytes, cast(ubyte) (item.isUnsigned ? 1 : 0)))
			return false;
		const parameters = fp.dynarray.slice(item.macroParams);
		if (!writeU32(writer, cast(uint) parameters.length)) return false;
		foreach (ref parameterName; parameters)
			if (!writeSlice(writer, fp.string.slice(parameterName))) return false;
	}
	return true;
}


// --- payload deserialization & validation ------------------------------------

private struct DecodedField {
	fp.string.String name;
	uint fieldTypeCompact = uint.max;
	uint backingFieldIndex = uint.max;
	size_t alignBytes = 0;
	uint bitWidth = 0;
	uint bitOffset = 0;
	bool isBackingStorage = false;
	creek.types.FieldMutability mutability = creek.types.FieldMutability.inherited;
	bool isUsing = false;
	bool isVolatile = false;
	bool isAtomic = false;
}

private struct DecodedVariant {
	fp.string.String name;
	long tagValue = 0;
	uint payloadTypeCompact = uint.max;
	bool hasPayload = false;
	bool isTuplePayload = false;
	bool isVoidPayload = false;
}

private struct DecodedType {
	creek.types.TypeKind kind = creek.types.TypeKind.void_;
	creek.types.RecordKind recordKind = creek.types.RecordKind.struct_;
	creek.types.VariadicKind variadic = creek.types.VariadicKind.fixed;
	creek.types.PointerQualifiers pointerQuals = creek.types.PointerQualifiers.none;
	creek.types.AttrSpecInfo attrSpec;
	bool recordComplete = false;
	bool isPacked = false;
	bool arrayConstElements = false;
	bool isTaggedUnion = false;
	bool isScopedEnum = false;
	bool isCxxClass = false;
	bool hasCxxNonTrivial = false;
	bool hasCxxUserCtor = false;
	bool hasCxxVtable = false;
	uint innerCompact = uint.max;
	uint tagEnumCompact = uint.max;
	uint payloadUnionCompact = uint.max;
	size_t arraySize = 0;
	size_t recordAlignBytes = 0;
	fp.string.String tagName;
	fp.dynarray.DynamicArray!DecodedField fields;
	fp.dynarray.DynamicArray!uint parameters;
	fp.dynarray.DynamicArray!DecodedVariant variants;
}

private void freeDecodedTypes(ref fp.dynarray.DynamicArray!DecodedType decoded) {
	foreach (ref item; fp.dynarray.slice(decoded)) {
		fp.string.free(item.tagName);
		foreach (ref field; fp.dynarray.slice(item.fields))
			fp.string.free(field.name);
		fp.dynarray.free(item.fields);
		fp.dynarray.free(item.parameters);
		foreach (ref variant; fp.dynarray.slice(item.variants))
			fp.string.free(variant.name);
		fp.dynarray.free(item.variants);
	}
	fp.dynarray.free(decoded);
}

private bool deserializeAndValidatePayload(ref ByteReader reader, const(char)[] expectedPath, creek.driver.Dialect expectedDialect, ref const creek.preprocess_macro.MacroTable callerMacros, ref creek.types.TypeTable targetTypes, ref LoadedDiskHeader output) {
	immutable versionFound = readU32(reader);
	immutable dialectByte = readByte(reader);
	immutable queriedHash = readU64(reader);
	immutable promotedCount = readU32(reader);
	if (reader.failed || versionFound != headerPayloadVersion || dialectByte != cast(ubyte) expectedDialect)
		return false;
	if (!readString(reader, output.meta.canonicalPath)) return false;
	if (fp.string.slice(output.meta.canonicalPath) != expectedPath) return false;
	output.meta.dialect = expectedDialect;
	output.meta.queriedMacrosHash = queriedHash;
	output.meta.promotedConstantCount = promotedCount;

	if (!readAndCheckQueriedMacros(reader, callerMacros, output.meta.queriedExternalMacros)) return false;
	if (!readHeaderMacros(reader, output.macros)) return false;

	fp.dynarray.DynamicArray!(creek.types.TypeId) compactToTarget;
	scope(exit) fp.dynarray.free(compactToTarget);
	if (!readAndInternTypes(reader, targetTypes, compactToTarget)) return false;
	return readHeaderExports(reader, fp.dynarray.slice(compactToTarget), output.exports);
}

private bool readAndCheckQueriedMacros(ref ByteReader reader, ref const creek.preprocess_macro.MacroTable callerMacros, ref fp.dynarray.DynamicArray!(creek.components.source.QueriedMacro) output) {
	immutable count = readU32(reader);
	if (reader.failed || count > maxCachedTypes) return false;
	foreach (_; 0 .. count) {
		creek.components.source.QueriedMacro item;
		if (!readString(reader, item.name) || !readString(reader, item.body)) {
			fp.string.free(item.name);
			fp.string.free(item.body);
			return false;
		}
		immutable presenceByte = readByte(reader);
		if (reader.failed) {
			fp.string.free(item.name);
			fp.string.free(item.body);
			return false;
		}
		item.presence = cast(creek.components.source.MacroPresence) presenceByte;
		if (!fp.dynarray.pushBack(output, item)) {
			fp.string.free(item.name);
			fp.string.free(item.body);
			return false;
		}
	}
	return creek.preprocess_macro.matchesQueriedMacros(callerMacros, fp.dynarray.slice(output));
}

private bool readHeaderMacros(ref ByteReader reader, ref creek.components.source.HeaderMacros output) {
	immutable count = readU32(reader);
	if (reader.failed || count > maxCachedTypes) return false;
	foreach (_; 0 .. count) {
		creek.components.source.MacroDefinition entry;
		if (!readString(reader, entry.name) || !readString(reader, entry.body)) {
			creek.components.source.free(entry);
			return false;
		}
		immutable kindByte = readByte(reader);
		immutable actionByte = readByte(reader);
		immutable varByte = readByte(reader);
		immutable paramCount = readU32(reader);
		if (reader.failed) {
			creek.components.source.free(entry);
			return false;
		}
		entry.kind = cast(creek.components.source.MacroKind) kindByte;
		entry.action = cast(creek.components.source.MacroAction) actionByte;
		entry.variadic = cast(creek.components.source.MacroVariadic) varByte;
		foreach (paramIndex; 0 .. paramCount) {
			cast(void) paramIndex;
			fp.string.String paramName;
			if (!readString(reader, paramName) || !fp.dynarray.pushBack(entry.parameters, paramName)) {
				fp.string.free(paramName);
				creek.components.source.free(entry);
				return false;
			}
		}
		if (!fp.dynarray.pushBack(output.entries, entry)) {
			creek.components.source.free(entry);
			return false;
		}
	}
	return true;
}

private bool readAndInternTypes(ref ByteReader reader, ref creek.types.TypeTable targetTypes, ref fp.dynarray.DynamicArray!(creek.types.TypeId) compactToTarget) {
	immutable count = readU32(reader);
	if (reader.failed || count < builtinTypeCount || count > maxCachedTypes) return false;
	fp.dynarray.DynamicArray!DecodedType decoded;
	scope(exit) freeDecodedTypes(decoded);
	foreach (_; 0 .. count) {
		DecodedType item;
		if (!readOneDecodedType(reader, item) || !fp.dynarray.pushBack(decoded, item)) {
			fp.string.free(item.tagName);
			foreach (ref field; fp.dynarray.slice(item.fields)) fp.string.free(field.name);
			fp.dynarray.free(item.fields);
			fp.dynarray.free(item.parameters);
			foreach (ref variant; fp.dynarray.slice(item.variants)) fp.string.free(variant.name);
			fp.dynarray.free(item.variants);
			return false;
		}
	}
	foreach (index; 0 .. count) {
		immutable initial = index < builtinTypeCount ? cast(creek.types.TypeId) index : creek.types.invalidType;
		if (!fp.dynarray.pushBack(compactToTarget, initial)) return false;
	}
	foreach (index; builtinTypeCount .. count) {
		if (decoded[index].kind == creek.types.TypeKind.record) {
			compactToTarget[index] = creek.types.createRecord(targetTypes, decoded[index].recordKind, fp.string.slice(decoded[index].tagName));
			if (compactToTarget[index] == creek.types.invalidType) return false;
		} else if (decoded[index].isScopedEnum) {
			compactToTarget[index] = creek.types.makeScopedEnum(targetTypes, creek.types.builtinType(targetTypes, decoded[index].kind), fp.string.slice(decoded[index].tagName));
			if (compactToTarget[index] == creek.types.invalidType) return false;
		}
	}
	foreach (index; builtinTypeCount .. count)
		if (!resolveDecodedType(decoded, index, targetTypes, compactToTarget, 0)) return false;
	return populateDecodedRecords(decoded, targetTypes, fp.dynarray.slice(compactToTarget));
}

private bool readOneDecodedType(ref ByteReader reader, ref DecodedType item) {
	immutable kindByte = readByte(reader);
	immutable recKindByte = readByte(reader);
	immutable varByte = readByte(reader);
	immutable qualByte = readByte(reader);
	immutable completeByte = readByte(reader);
	immutable cxxRecordBits = readByte(reader);
	immutable attrKindByte = readByte(reader);
	immutable attrTargetsVal = readU32(reader);
	immutable attrPolicyByte = readByte(reader);
	item.innerCompact = readU32(reader);
	immutable arraySizeValue = readU64(reader);
	immutable alignBytes = readU64(reader);
	if (reader.failed || !readString(reader, item.tagName)) return false;
	immutable fieldCount = readU32(reader);
	if (reader.failed) return false;
	item.kind = cast(creek.types.TypeKind) kindByte;
	item.recordKind = cast(creek.types.RecordKind) recKindByte;
	item.variadic = cast(creek.types.VariadicKind) varByte;
	item.pointerQuals = cast(creek.types.PointerQualifiers) qualByte;
	item.recordComplete = (completeByte & 1) != 0;
	item.isPacked = (completeByte & 2) != 0;
	item.arrayConstElements = (completeByte & 4) != 0;
	item.isTaggedUnion = (completeByte & 8) != 0;
	item.isScopedEnum = (completeByte & 16) != 0;
	item.isCxxClass = (cxxRecordBits & 1) != 0;
	item.hasCxxNonTrivial = (cxxRecordBits & 2) != 0;
	item.hasCxxUserCtor = (cxxRecordBits & 4) != 0;
	item.hasCxxVtable = (cxxRecordBits & 8) != 0;
	item.attrSpec = creek.types.AttrSpecInfo(cast(creek.types.AttrDeclKind) attrKindByte, attrTargetsVal, cast(creek.types.AttrPolicy) attrPolicyByte);
	item.arraySize = cast(size_t) arraySizeValue;
	item.recordAlignBytes = cast(size_t) alignBytes;
	foreach (_; 0 .. fieldCount) {
		DecodedField field;
		if (!readString(reader, field.name)) return false;
		field.fieldTypeCompact = readU32(reader);
		field.backingFieldIndex = readU32(reader);
		field.alignBytes = cast(size_t) readU64(reader);
		field.bitWidth = readU32(reader);
		field.bitOffset = readU32(reader);
		immutable backingByte = readByte(reader);
		if (reader.failed) {
			fp.string.free(field.name);
			return false;
		}
		field.isBackingStorage = (backingByte & 1) != 0;
		field.mutability = cast(creek.types.FieldMutability) ((backingByte >> 1) & 3);
		field.isUsing = (backingByte & 8) != 0;
		field.isVolatile = (backingByte & 16) != 0;
		field.isAtomic = (backingByte & 32) != 0;
		if (!fp.dynarray.pushBack(item.fields, field)) {
			fp.string.free(field.name);
			return false;
		}
	}
	immutable paramCount = readU32(reader);
	if (reader.failed) return false;
	foreach (_; 0 .. paramCount) {
		immutable paramCompact = readU32(reader);
		if (reader.failed || !fp.dynarray.pushBack(item.parameters, paramCompact))
			return false;
	}
	if (item.isTaggedUnion)
		return readDecodedVariants(reader, item);
	return true;
}

private bool readDecodedVariants(ref ByteReader reader, ref DecodedType item) {
	item.tagEnumCompact = readU32(reader);
	item.payloadUnionCompact = readU32(reader);
	immutable variantCount = readU32(reader);
	if (reader.failed || variantCount > maxCachedTypes) return false;
	foreach (_; 0 .. variantCount) {
		DecodedVariant variant;
		if (!readString(reader, variant.name)) return false;
		variant.tagValue = cast(long) readU64(reader);
		variant.payloadTypeCompact = readU32(reader);
		immutable vFlags = readByte(reader);
		if (reader.failed) {
			fp.string.free(variant.name);
			return false;
		}
		variant.hasPayload = (vFlags & 1) != 0;
		variant.isTuplePayload = (vFlags & 2) != 0;
		variant.isVoidPayload = (vFlags & 4) != 0;
		if (!fp.dynarray.pushBack(item.variants, variant)) {
			fp.string.free(variant.name);
			return false;
		}
	}
	return true;
}

// bounded: `128`, resolving composite pointer/array/function types after record shells exist
private bool resolveDecodedType(ref const fp.dynarray.DynamicArray!DecodedType decoded, size_t index, ref creek.types.TypeTable targetTypes, ref fp.dynarray.DynamicArray!(creek.types.TypeId) compactToTarget, size_t depth) {
	if (index >= fp.dynarray.size(decoded) || depth >= 128) return false;
	if (compactToTarget[index] != creek.types.invalidType) return true;
	const item = &fp.dynarray.slice(decoded)[index];
	if (item.kind == creek.types.TypeKind.pointer) {
		if (!resolveDecodedType(decoded, item.innerCompact, targetTypes, compactToTarget, depth + 1)) return false;
		compactToTarget[index] = creek.types.makePointer(targetTypes, compactToTarget[item.innerCompact], item.pointerQuals);
		return compactToTarget[index] != creek.types.invalidType;
	}
	if (item.kind == creek.types.TypeKind.array) {
		if (!resolveDecodedType(decoded, item.innerCompact, targetTypes, compactToTarget, depth + 1)) return false;
		immutable elemMut = item.arrayConstElements ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
		compactToTarget[index] = creek.types.makeArray(targetTypes, compactToTarget[item.innerCompact], item.arraySize, elemMut);
		return compactToTarget[index] != creek.types.invalidType;
	}
	if (item.kind == creek.types.TypeKind.slice) {
		if (!resolveDecodedType(decoded, item.innerCompact, targetTypes, compactToTarget, depth + 1)) return false;
		immutable elemMut = item.arrayConstElements ? creek.types.ArrayElementMutability.constant_ : creek.types.ArrayElementMutability.mutable_;
		compactToTarget[index] = creek.types.makeSlice(targetTypes, compactToTarget[item.innerCompact], elemMut);
		return compactToTarget[index] != creek.types.invalidType;
	}
	if (item.kind == creek.types.TypeKind.function_) {
		if (!resolveDecodedType(decoded, item.innerCompact, targetTypes, compactToTarget, depth + 1)) return false;
		fp.dynarray.DynamicArray!(creek.types.TypeId) paramTypes;
		scope(exit) fp.dynarray.free(paramTypes);
		foreach (paramCompact; fp.dynarray.slice(item.parameters)) {
			if (!resolveDecodedType(decoded, paramCompact, targetTypes, compactToTarget, depth + 1)) return false;
			if (!fp.dynarray.pushBack(paramTypes, compactToTarget[paramCompact])) return false;
		}
		compactToTarget[index] = creek.types.makeFunction(targetTypes, compactToTarget[item.innerCompact], fp.dynarray.slice(paramTypes), item.variadic);
		return compactToTarget[index] != creek.types.invalidType;
	}
	return false;
}

private bool populateDecodedRecords(ref const fp.dynarray.DynamicArray!DecodedType decoded, ref creek.types.TypeTable targetTypes, const(creek.types.TypeId)[] compactToTarget) {
	foreach (index; builtinTypeCount .. fp.dynarray.size(decoded)) {
		const item = &fp.dynarray.slice(decoded)[index];
		if (item.kind != creek.types.TypeKind.record) continue;
		immutable recordId = compactToTarget[index];
		foreach (ref field; fp.dynarray.slice(item.fields)) {
			if (field.fieldTypeCompact >= compactToTarget.length) return false;
			immutable fieldType = compactToTarget[field.fieldTypeCompact];
			immutable ubyte fQualBits = cast(ubyte) ((field.isVolatile ? cast(ubyte) creek.types.PointerQualifiers.volatile_ : 0)
				| (field.isAtomic ? cast(ubyte) creek.types.PointerQualifiers.atomic_ : 0));
			immutable fQuals = cast(creek.types.PointerQualifiers) fQualBits;
			if (field.isBackingStorage) {
				if (creek.types.addBitfieldStorage(targetTypes, recordId, fieldType) == fp.pointer.notFound) return false;
			} else if (field.bitWidth > 0) {
				if (!creek.types.addBitfieldMember(targetTypes, recordId, fp.string.slice(field.name), fieldType, cast(size_t) field.backingFieldIndex, field.bitOffset, field.bitWidth, field.mutability, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, fQuals))
					return false;
			} else {
				immutable promo = field.isUsing ? creek.types.FieldPromotion.usingField : creek.types.FieldPromotion.plain;
				if (!creek.types.addRecordField(targetTypes, recordId, fp.string.slice(field.name), fieldType, field.mutability, promo, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, fQuals, field.alignBytes))
					return false;
			}
		}
		if (item.recordAlignBytes > 0)
			creek.types.raiseRecordAlignment(targetTypes, recordId, item.recordAlignBytes);
		if (item.isPacked)
			creek.types.markRecordPacked(targetTypes, recordId);
		if (item.isCxxClass)
			creek.types.markCxxClass(targetTypes, recordId);
		if (item.hasCxxNonTrivial)
			creek.types.markRecordCxxSpecial(targetTypes, recordId, creek.types.CxxSpecialKind.none);
		if (item.hasCxxUserCtor)
			creek.types.markRecordCxxSpecial(targetTypes, recordId, creek.types.CxxSpecialKind.constructor);
		if (item.hasCxxVtable)
			creek.types.markRecordCxxVtable(targetTypes, recordId);
		if (item.attrSpec.kind != creek.types.AttrDeclKind.none)
			creek.types.setTypeAttrSpec(targetTypes, recordId, item.attrSpec);
		if (item.isTaggedUnion) {
			immutable tagEnumId = item.tagEnumCompact < compactToTarget.length ? compactToTarget[item.tagEnumCompact] : creek.types.builtinType(targetTypes, creek.types.TypeKind.int_);
			creek.types.markTaggedUnion(targetTypes, recordId, tagEnumId);
			if (item.payloadUnionCompact < compactToTarget.length)
				creek.types.setTaggedUnionPayloadUnion(targetTypes, recordId, compactToTarget[item.payloadUnionCompact]);
			foreach (ref variant; fp.dynarray.slice(item.variants)) {
				immutable hasValidPay = variant.hasPayload && variant.payloadTypeCompact < compactToTarget.length;
				immutable payId = hasValidPay ? compactToTarget[variant.payloadTypeCompact] : creek.types.invalidType;
				immutable shape = variant.isVoidPayload
					? creek.types.VariantPayloadShape.voidUnit
					: (variant.isTuplePayload ? creek.types.VariantPayloadShape.positionalTuple : creek.types.VariantPayloadShape.single);
				if (creek.types.addTaggedVariant(targetTypes, recordId, fp.string.slice(variant.name), variant.tagValue, payId, shape) == fp.pointer.notFound)
					return false;
			}
		}
		if (item.recordComplete)
			creek.types.markRecordComplete(targetTypes, recordId);
	}
	return true;
}

private bool readHeaderExports(ref ByteReader reader, const(creek.types.TypeId)[] compactToTarget, ref creek.emit_state.HeaderExports exports) {
	if (!readTypedefList(reader, compactToTarget, exports.typedefs)) return false;
	if (!readTagList(reader, compactToTarget, exports.tags)) return false;
	if (!readExportedSymbols(reader, compactToTarget, exports.symbols)) return false;
	if (!readPromotedExports(reader, compactToTarget, exports.promotedExports)) return false;
	return readExportedNamespaces(reader, compactToTarget, exports.namespaces);
}

private bool readTypedefList(ref ByteReader reader, const(creek.types.TypeId)[] compactToTarget, ref fp.dynarray.DynamicArray!(creek.emit_state.TypedefEntry) output) {
	immutable typedefCount = readU32(reader);
	if (reader.failed || typedefCount > maxCachedTypes) return false;
	foreach (_; 0 .. typedefCount) {
		fp.string.String name;
		if (!readString(reader, name)) return false;
		immutable typeCompact = readU32(reader);
		immutable qualByte = readByte(reader);
		if (reader.failed || typeCompact >= compactToTarget.length) {
			fp.string.free(name);
			return false;
		}
		if (!fp.dynarray.pushBack(output, creek.emit_state.TypedefEntry(name, compactToTarget[typeCompact], cast(creek.types.PointerQualifiers) qualByte))) {
			fp.string.free(name);
			return false;
		}
	}
	return true;
}

private bool readTagList(ref ByteReader reader, const(creek.types.TypeId)[] compactToTarget, ref fp.dynarray.DynamicArray!(creek.emit_state.TagEntry) output) {
	immutable tagCount = readU32(reader);
	if (reader.failed || tagCount > maxCachedTypes) return false;
	foreach (_; 0 .. tagCount) {
		fp.string.String name;
		if (!readString(reader, name)) return false;
		immutable typeCompact = readU32(reader);
		if (reader.failed || typeCompact >= compactToTarget.length) {
			fp.string.free(name);
			return false;
		}
		if (!fp.dynarray.pushBack(output, creek.emit_state.TagEntry(name, compactToTarget[typeCompact]))) {
			fp.string.free(name);
			return false;
		}
	}
	return true;
}

private bool readExportedNamespaces(ref ByteReader reader, const(creek.types.TypeId)[] compactToTarget, ref fp.dynarray.DynamicArray!(creek.emit_state.ExportedNamespace) output) {
	immutable count = readU32(reader);
	if (reader.failed || count > maxCachedTypes) return false;
	foreach (_; 0 .. count) {
		creek.emit_state.ExportedNamespace nsItem;
		if (!readString(reader, nsItem.fullPath)) return false;
		immutable ownerCompact = readU32(reader);
		if (reader.failed || (ownerCompact != uint.max && ownerCompact >= compactToTarget.length)) {
			fp.string.free(nsItem.fullPath);
			return false;
		}
		nsItem.ownerTypeId = ownerCompact == uint.max ? creek.types.invalidType : compactToTarget[ownerCompact];
		nsItem.isDoirPassthrough = readByte(reader) != 0;
		if (reader.failed || !readString(reader, nsItem.doirPath)
			|| !readTypedefList(reader, compactToTarget, nsItem.typedefs)
			|| !readTagList(reader, compactToTarget, nsItem.tags)
			|| !readExportedSymbols(reader, compactToTarget, nsItem.symbols)
			|| !fp.dynarray.pushBack(output, nsItem)) {
			fp.string.free(nsItem.fullPath);
			fp.string.free(nsItem.doirPath);
			foreach (ref td; fp.dynarray.slice(nsItem.typedefs)) fp.string.free(td.name);
			fp.dynarray.free(nsItem.typedefs);
			foreach (ref tg; fp.dynarray.slice(nsItem.tags)) fp.string.free(tg.name);
			fp.dynarray.free(nsItem.tags);
			foreach (ref sy; fp.dynarray.slice(nsItem.symbols)) creek.emit_state.freeSymbolEntry(sy);
			fp.dynarray.free(nsItem.symbols);
			return false;
		}
	}
	return true;
}

private bool readExportedSymbols(ref ByteReader reader, const(creek.types.TypeId)[] compactToTarget, ref fp.dynarray.DynamicArray!(creek.emit_state.SymbolEntry) output) {
	immutable count = readU32(reader);
	if (reader.failed || count > maxCachedTypes) return false;
	foreach (_; 0 .. count) {
		creek.emit_state.SymbolEntry sym;
		if (!readString(reader, sym.name) || !readString(reader, sym.linkName)) {
			creek.emit_state.freeSymbolEntry(sym);
			return false;
		}
		immutable typeCompact = readU32(reader);
		immutable ctTypeCompact = readU32(reader);
		immutable constBits = readU64(reader);
		immutable kindByte = readByte(reader);
		immutable flags = readByte(reader);
		immutable attrKindByte = readByte(reader);
		immutable attrTargetsVal = readU32(reader);
		immutable attrPolicyByte = readByte(reader);
		if (reader.failed || typeCompact >= compactToTarget.length
			|| (ctTypeCompact != uint.max && ctTypeCompact >= compactToTarget.length)) {
			creek.emit_state.freeSymbolEntry(sym);
			return false;
		}
		sym.typeId = compactToTarget[typeCompact];
		sym.comptimeTypeVal = ctTypeCompact == uint.max ? creek.types.invalidType : compactToTarget[ctTypeCompact];
		sym.constantValue = cast(long) constBits;
		sym.kind = cast(creek.emit_state.SymbolKind) kindByte;
		sym.attrSpec = creek.types.AttrSpecInfo(cast(creek.types.AttrDeclKind) attrKindByte, attrTargetsVal, cast(creek.types.AttrPolicy) attrPolicyByte);
		sym.isUnsignedConstant = (flags & 1) != 0;
		sym.isStatic = (flags & 2) != 0;
		sym.isVolatile = (flags & 4) != 0;
		sym.isAtomic = (flags & 8) != 0;
		sym.isThreadLocal = (flags & 16) != 0;
		sym.hasConstexprValue = (flags & 32) != 0;
		sym.isConst = (flags & 64) != 0;
		sym.isNoreturn = (flags & 128) != 0;
		if (!fp.dynarray.pushBack(output, sym)) {
			creek.emit_state.freeSymbolEntry(sym);
			return false;
		}
	}
	return true;
}

private bool readPromotedExports(ref ByteReader reader, const(creek.types.TypeId)[] compactToTarget, ref fp.dynarray.DynamicArray!(creek.emit_state.PromotedExport) output) {
	immutable count = readU32(reader);
	if (reader.failed || count > maxCachedTypes) return false;
	foreach (_; 0 .. count) {
		creek.emit_state.PromotedExport item;
		if (!readString(reader, item.name) || !readString(reader, item.textValue)) {
			fp.string.free(item.name);
			fp.string.free(item.textValue);
			return false;
		}
		immutable typeCompact = readU32(reader);
		immutable signedBits = readU64(reader);
		item.floatValue = readDouble(reader);
		immutable kindByte = readByte(reader);
		immutable unsignedByte = readByte(reader);
		immutable paramCount = readU32(reader);
		if (reader.failed) {
			fp.string.free(item.name);
			fp.string.free(item.textValue);
			return false;
		}
		item.typeId = typeCompact < compactToTarget.length ? compactToTarget[typeCompact] : creek.types.invalidType;
		item.signedValue = cast(long) signedBits;
		item.kind = cast(creek.emit_state.PromotedExportKind) kindByte;
		item.isUnsigned = unsignedByte != 0;
		foreach (paramIndex; 0 .. paramCount) {
			cast(void) paramIndex;
			fp.string.String paramName;
			if (!readString(reader, paramName) || !fp.dynarray.pushBack(item.macroParams, paramName)) {
				fp.string.free(paramName);
				fp.string.free(item.name);
				fp.string.free(item.textValue);
				foreach (ref existing; fp.dynarray.slice(item.macroParams)) fp.string.free(existing);
				fp.dynarray.free(item.macroParams);
				return false;
			}
		}
		if (!fp.dynarray.pushBack(output, item)) {
			fp.string.free(item.name);
			fp.string.free(item.textValue);
			foreach (ref existing; fp.dynarray.slice(item.macroParams)) fp.string.free(existing);
			fp.dynarray.free(item.macroParams);
			return false;
		}
	}
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Pure-ECRS `.bin.doir` header cache round-trips cyclic structs, validates via `ModuleHeader`, and invalidates on edits.
	creek.types.TypeTable sourceTypes;
	scope(exit) creek.types.free(sourceTypes);
	assert(creek.types.initialize(sourceTypes), "source type table initializes");

	immutable nodeRec = creek.types.createRecord(sourceTypes, creek.types.RecordKind.struct_, "Node");
	immutable nodePtr = creek.types.makePointer(sourceTypes, nodeRec);
	assert(creek.types.addRecordField(sourceTypes, nodeRec, "value", creek.types.builtinType(sourceTypes, creek.types.TypeKind.int_)), "add int field");
	assert(creek.types.addRecordField(sourceTypes, nodeRec, "next", nodePtr), "add cyclic pointer field");
	creek.types.markRecordComplete(sourceTypes, nodeRec);

	creek.components.source.PromotedHeader meta;
	scope(exit) creek.components.source.free(meta);
	meta.canonicalPath = fp.string.clone("/virtual/node.h").get;
	meta.dialect = creek.driver.Dialect.strictC23;
	meta.promotedConstantCount = 1;

	creek.components.source.HeaderMacros macros;
	scope(exit) creek.components.source.free(macros);
	creek.emit_state.HeaderExports exports;
	scope(exit) creek.emit_state.freeHeaderExports(exports);
	assert(fp.dynarray.pushBack(exports.tags, creek.emit_state.TagEntry(fp.string.clone("Node").get, nodeRec)), "add tag");

	static immutable string cacheDir = "/tmp/creek_hdr_bin_doir_unittest";
	static immutable string rawHeader = "#ifndef NODE_H\n#define NODE_H\nstruct Node { int value; struct Node *next; };\n#endif\n";
	assert(writeDiskHeaderModule(cacheDir, meta, hashBytes(rawHeader), null, macros, exports, sourceTypes), "write pure .bin.doir header cache");

	auto writtenFile = diskCacheFilePath(cacheDir, "/virtual/node.h", creek.driver.Dialect.strictC23);
	scope(exit) {
		cast(void) fp.io.file.removeFile(fp.string.slice(writtenFile));
		fp.string.free(writtenFile);
	}
	assert(fp.string.endsWith(fp.string.slice(writtenFile), ".bin.doir"), "cache file uses pure .bin.doir extension");
	const rawDisk = fp.io.readFile(fp.string.slice(writtenFile));
	assert(!rawDisk.isNull, "reads written .bin.doir bytes");
	auto ownedRaw = cast(fp.string.String) rawDisk.get;
	scope(exit) fp.string.free(ownedRaw);
	const rawBytes = cast(const(ubyte)[]) fp.string.slice(ownedRaw);
	assert(doir.core.modules.isBinaryModuleBytes(rawBytes), "file carries DOIM binary module magic");
	const headerOpt = doir.core.modules.readHeader(rawBytes);
	assert(!headerOpt.isNull, "DOIR readHeader parses Creek header cache");
	auto parsedHeader = cast(doir.core.modules.ModuleHeader) headerOpt.get;
	scope(exit) doir.core.modules.free(parsedHeader);
	assert(parsedHeader.sourceHash == hashBytes(rawHeader), "ModuleHeader records header sourceHash");

	creek.types.TypeTable targetTypes;
	scope(exit) creek.types.free(targetTypes);
	assert(creek.types.initialize(targetTypes), "target type table initializes");
	creek.preprocess_macro.MacroTable callerMacros;
	scope(exit) creek.preprocess_macro.free(callerMacros);

	LoadedDiskHeader loaded;
	scope(exit) free(loaded);
	assert(tryReadDiskHeaderModule(cacheDir, "/virtual/node.h", rawHeader, creek.driver.Dialect.strictC23, callerMacros, targetTypes, loaded), "warm .bin.doir cache read succeeds");
	assert(fp.dynarray.size(loaded.exports.tags) == 1, "Node tag round-tripped");
	immutable loadedRec = loaded.exports.tags[0].typeId;
	assert(creek.types.typeOf(targetTypes, loadedRec).recordComplete, "Node record complete");
	assert(creek.types.findField(targetTypes, loadedRec, "next") == 1, "cyclic next field preserved");

	LoadedDiskHeader stale;
	scope(exit) free(stale);
	assert(!tryReadDiskHeaderModule(cacheDir, "/virtual/node.h", "#define CHANGED 1\n", creek.driver.Dialect.strictC23, callerMacros, targetTypes, stale), "modified content invalidates .bin.doir cache");
}
