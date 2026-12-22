/// Built-in `-betterC` ISO C23 preprocessor (Phases 1–4) with `OriginMap` ECRS provenance, include-guard detection, and opportunistic header-to-DOIR-module promotion hooks (`PP-C23`, `PP-Origin`, `PP-Headers`, `PP-Limits`).
module creek.preprocess;

static import creek.components.source;
static import creek.driver;
static import creek.preprocess_expr;
static import creek.preprocess_macro;
static import creek.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;
static import fp.string.numbers;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Maximum nested `#include` depth permitted before emitting a diagnostic (`PP-Limits`).
enum size_t maxIncludeDepth = 64;

/// Maximum nested `#if` / `#ifdef` / `#ifndef` depth permitted (`PP-Limits`).
enum size_t maxConditionalDepth = 128;

/// Maximum preprocessed UTF-8 output buffer size in bytes (`PP-Limits`).
enum size_t maxPreprocessOutputBytes = 16 * 1024 * 1024;

/// Builtin freestanding compiler headers embedded directly in the Creek binary.
enum string builtinStddef = import("stddef.h");
/// Embedded `<stdarg.h>` builtin header.
enum string builtinStdarg = import("stdarg.h");
/// Embedded `<stdbool.h>` builtin header.
enum string builtinStdbool = import("stdbool.h");
/// Embedded `<limits.h>` builtin header.
enum string builtinLimits = import("limits.h");
/// Embedded `<float.h>` builtin header.
enum string builtinFloat = import("float.h");
/// Embedded `<stdalign.h>` builtin header.
enum string builtinStdalign = import("stdalign.h");
/// Embedded `<stdatomic.h>` builtin header.
enum string builtinStdatomic = import("stdatomic.h");
/// Embedded `<complex.h>` builtin wrapper ensuring C23 `CMPLX`/`CMPLXF`/`CMPLXL`.
enum string builtinComplex = import("complex.h");
/// Embedded `<iso646.h>` builtin header (C23 §7.9 alternative operator macros; no-op in Creek dialect where tokens are lexical).
enum string builtinIso646 = import("iso646.h");
/// Embedded `<stdbit.h>` builtin header (ISO C23 §7.18 bit and byte utilities).
enum string builtinStdbit = import("stdbit.h");
/// Embedded `<stdckdint.h>` builtin header (ISO C23 §7.20 checked integer arithmetic).
enum string builtinStdckdint = import("stdckdint.h");

/// Classification of a header file's top-level include guard for opportunistic module promotion (`PP-Headers`).
enum IncludeGuardKind : ubyte {
	none, /// File is unguarded (for example `<assert.h>` or an X-macro fragment).
	pragmaOnce, /// File contains a top-level `#pragma once` directive.
	ifndefGuard, /// File is wrapped by `#ifndef GUARD` / `#define GUARD` ... `#endif`.
}

/// Outcome returned by a `PromoteHeaderFn` callback attempting to promote an `#include` to a DOIR module.
enum HeaderPromoteOutcome : ubyte {
	fallbackTextual, /// Not promotable as a standalone module; preprocess textually instead.
	promoted, /// Promoted or served from the DOIR header module cache; replay its macros and emit no textual C body.
	failed, /// Fatal error or allocation refusal during promotion.
}

/// Information describing one candidate top-level `#include` passed to `HeaderPromoteHook`.
struct HeaderPromoteCandidate {
	const(char)[] canonicalPath; /// Resolved canonical file path (or `<builtin>/name`).
	const(char)[] rawText; /// Verbatim UTF-8 header text.
	const(char)[] guardMacro; /// Classic `#ifndef` include guard macro name, or empty for `#pragma once`.
	creek.components.source.SourceOriginKind originKind = creek.components.source.SourceOriginKind.diskFile; /// Disk or builtin header origin.
	size_t searchIndex = 0; /// Include search-path index used for `#include_next`.
}

/// Output populated by `PromoteHeaderFn` when returning `HeaderPromoteOutcome.promoted`.
struct HeaderPromoteResult {
	HeaderPromoteOutcome outcome = HeaderPromoteOutcome.fallbackTextual; /// Promotion decision.
	ecrs.registry.EntityId headerEntity = ecrs.registry.invalidEntity; /// Promoted header entity in the shared ECRS store.
}

/// Callback invoked when the preprocessor encounters an eligible top-level guarded `#include`.
alias PromoteHeaderFn = HeaderPromoteResult function(void* userData, ref const HeaderPromoteCandidate candidate, ref const creek.preprocess_macro.MacroTable callerMacros, const PreprocessOptions options, ref ecrs.context.Context store) @nogc nothrow;

/// Optional hook connecting `creek.preprocess` to `creek.headers` for opportunistic DOIR header-module promotion.
struct HeaderPromoteHook {
	PromoteHeaderFn tryPromote = null; /// Promotion callback, or null to preprocess every header textually.
	void* userData = null; /// Opaque context pointer forwarded to `tryPromote`.
}

/// Command-line style preprocessor configuration (`-I`, `-D`, `-U`, dialect, and header promotion hook).
struct PreprocessOptions {
	const(char[])[] includeDirs; /// User `-I` search directories checked before system include paths.
	const(char[])[] systemIncludeDirs; /// Extra `-isystem` search directories checked after `-I` and before default system paths.
	const(char[])[] forceIncludes; /// Files force-included via `-include` before the primary source text.
	const(char[])[] defines; /// Command-line `-D` specs (`NAME` or `NAME=VALUE`).
	const(char[])[] undefines; /// Command-line `-U` macro names removed after predefined macros.
	creek.driver.Dialect dialect = creek.driver.Dialect.strictC23; /// Active language dialect.
	creek.types.TargetDataModel targetModel = creek.types.TargetDataModel.lp64; /// Active target C data model (`machine.c_abi`).
	HeaderPromoteHook promoteHook; /// Optional top-level header-to-DOIR-module promotion hook.
	creek.preprocess_macro.QueryTracking tracking = creek.preprocess_macro.QueryTracking.disabled; /// External macro tracking mode.
	size_t startSearchIndex = 0; /// Starting search index for `#include_next` inside a promoted header.
	const(char)[] ignoreGuardMacro; /// Candidate header's own include guard excluded from `queriedExternalMacros`.
	bool freestanding = false; /// True under `-ffreestanding` (sets `__STDC_HOSTED__` to `0`).
	bool pthread = false; /// True under `-pthread` (defines `_REENTRANT` to `1`).
}

/// One disk file read transitively while preprocessing a candidate header (for on-disk cache staleness verification).
struct IncludedDep {
	fp.string.String path; /// Canonical disk path of the included file; owned.
	ulong contentHash = 0; /// 64-bit FNV-1a hash of the included file's raw bytes.
}

/// Result of preprocessing one translation unit or candidate header.
/// Release with `scope(exit) free(result)`.
struct PreprocessResult {
	fp.string.String output; /// Preprocessed UTF-8 C23/Creek source text ready for `libparse`; owned.
	fp.string.String errorMessage; /// First error diagnostic message when `ok` is false; owned.
	fp.string.String warningText; /// Accumulated `#warning` lines emitted during preprocessing; owned.
	creek.preprocess_macro.MacroTable macros; /// Final active macro state (plus tracked external queries & exported delta); owned.
	fp.dynarray.DynamicArray!IncludedDep includedDeps; /// Transitive disk headers read during preprocessing; owned.
	ecrs.registry.EntityId unitEntity = ecrs.registry.invalidEntity; /// Entity in `store` carrying `OriginMap` and `ImportedHeaders`.
	size_t errorLine = 0; /// 1-based line number of the first error, if any.
	bool ok = false; /// True when preprocessing completed without `#error` or fatal failures.
}


// --- lifecycle ---------------------------------------------------------------

/// Releases owned strings and macro tables inside `result`, leaving it empty.
///
/// Params:
///   result = Preprocessor result to release.
///
/// Examples:
/// ---
/// PreprocessResult result;
/// free(result);
/// assert(!result.ok);
/// ---
void free(ref PreprocessResult result) {
	fp.string.free(result.output);
	fp.string.free(result.errorMessage);
	fp.string.free(result.warningText);
	creek.preprocess_macro.free(result.macros);
	foreach (ref dep; fp.dynarray.slice(result.includedDeps))
		fp.string.free(dep.path);
	fp.dynarray.free(result.includedDeps);
	result = PreprocessResult.init;

	assert(!result.ok, "freed preprocess result is marked not ok");
}


// --- preprocessing entry points ----------------------------------------------

/// Preprocesses `source` (named `filePath`) into `result` using the shared ECRS `store`.
/// Populates `OriginMap` and `ImportedHeaders` on `result.unitEntity` inside `store`.
///
/// Params:
///   store = Shared ECRS context receiving source file entities, `OriginMap`, and `ImportedHeaders`.
///   filePath = Path of the primary source file (used for relative `#include "..."` lookup).
///   source = Verbatim UTF-8 source text.
///   options = Include directories, defines, dialect, and optional header promotion hook.
///   seedMacros = Optional borrowed initial macro table (used when preprocessing a candidate header module), or null.
///
/// Returns: Owned `PreprocessResult`; release with `free`.
///
/// Examples:
/// ---
/// static import creek.components.source;
/// static import ecrs.context;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) {
/// 	creek.components.source.freeAllSourceComponents(store);
/// 	ecrs.context.free(store);
/// }
/// auto result = preprocessSource(store, "sample.c", "#define VAL 42\nint x = VAL;\n", PreprocessOptions.init);
/// scope(exit) free(result);
/// assert(result.ok);
/// assert(fp.string.contains(result.output, "int x = 42;"));
/// ---
PreprocessResult preprocessSource(ref ecrs.context.Context store, const(char)[] filePath, const(char)[] source, const PreprocessOptions options, const(creek.preprocess_macro.MacroTable)* seedMacros = null) @trusted {
	PreprocessResult result;
	PreprocessContext context;
	context.store = &store;
	context.options = &options;
	context.result = &result;
	scope(exit) freeContext(context);

	if (seedMacros !is null) {
		if (!creek.preprocess_macro.cloneDefinitions(*seedMacros, result.macros))
			return failPreprocess(result, 0, "out of memory cloning seed macro table");
	} else {
		if (!populatePredefinedMacros(result.macros, options))
			return failPreprocess(result, 0, "out of memory initializing predefined macros");
	}
	result.macros.tracking = options.tracking;
	result.macros.rawStrings = options.dialect == creek.driver.Dialect.creek
		? creek.preprocess_macro.RawStringScanning.enabled
		: creek.preprocess_macro.RawStringScanning.disabled;
	if (options.ignoreGuardMacro.length > 0 && !creek.preprocess_macro.markLocalMacro(result.macros, options.ignoreGuardMacro))
		return failPreprocess(result, 0, "out of memory recording include guard name");

	result.unitEntity = ecrs.context.addEntity(store);
	if (result.unitEntity == ecrs.registry.invalidEntity)
		return failPreprocess(result, 0, "out of memory creating preprocessing unit entity");

	immutable fileEntity = creek.components.source.registerSourceFile(store, filePath, source, creek.components.source.SourceOriginKind.syntheticBuffer);
	if (fileEntity == ecrs.registry.invalidEntity)
		return failPreprocess(result, 0, "out of memory registering source file");

	if (!processForceIncludes(context, filePath, options.forceIncludes)) {
		if (fp.string.size(result.errorMessage) == 0)
			cast(void) setError(result, 0, "processing `-include` file failed");
		return result;
	}

	if (!processFile(context, filePath, source, fileEntity, options.startSearchIndex, 0)) {
		if (fp.string.size(result.errorMessage) == 0)
			cast(void) setError(result, 0, "preprocessing failed");
		return result;
	}
	if (!ecrs.context.setComponent!(creek.components.source.OriginMap)(store, result.unitEntity, context.originMap)) {
		creek.components.source.free(context.originMap);
		return failPreprocess(result, 0, "out of memory attaching origin map");
	}
	context.originMap = creek.components.source.OriginMap.init;
	result.ok = true;
	return result;
}

/// Result of resolving a C/Creek header include specification (`<stdio.h>` or `"foo.h"`).
/// Release with `scope(exit) freeResolvedHeaderFile(resolved)`.
struct ResolvedHeaderFile {
	fp.string.String canonicalPath; /// Resolved file path (or `<builtin>/...`); owned.
	fp.string.String ownedText; /// Owned UTF-8 bytes when loaded from disk; empty for builtins.
	const(char)[] textSlice; /// Borrowed slice of header contents (valid while `ownedText` lives).
	creek.components.source.SourceOriginKind originKind = creek.components.source.SourceOriginKind.diskFile; /// Disk vs embedded builtin header.
	size_t searchIndex = 0; /// Include search slot index for `#include_next`.
}

/// Releases owned buffers inside `resolved`.
///
/// Params:
///   resolved = Resolved header record to free.
///
/// Examples:
/// ---
/// ResolvedHeaderFile resolved;
/// freeResolvedHeaderFile(resolved);
/// assert(resolved.textSlice.length == 0);
/// ---
void freeResolvedHeaderFile(ref ResolvedHeaderFile resolved) {
	fp.string.free(resolved.canonicalPath);
	fp.string.free(resolved.ownedText);
	resolved = ResolvedHeaderFile.init;
}

/// Lexically normalizes a POSIX file path by collapsing duplicate slashes, `.` segments, and `..` parent traversals (`PP-Headers`, `CK-Import`).
/// Virtual paths starting with `<` (such as `<builtin>/stddef.h` or `<stdin>`) are preserved verbatim.
///
/// Params:
///   rawPath = Input file path to normalize.
///
/// Returns: Owned normalized path string, or an empty `String` on empty input or allocation refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto cleanAbs = normalizeFilePath("/a/b/.././c.ck");
/// scope(exit) fp.string.free(cleanAbs);
/// assert(fp.string.slice(cleanAbs) == "/a/c.ck");
/// auto cleanRel = normalizeFilePath("./sub/../common.ck");
/// scope(exit) fp.string.free(cleanRel);
/// assert(fp.string.slice(cleanRel) == "common.ck");
/// ---
fp.string.String normalizeFilePath(const(char)[] rawPath) {
	if (rawPath.length == 0) return fp.string.String.init;
	if (rawPath[0] == '<') {
		const copy = fp.string.clone(rawPath);
		return copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get;
	}
	immutable isAbsolute = rawPath[0] == '/';
	fp.dynarray.DynamicArray!(const(char)[]) segments;
	scope(exit) fp.dynarray.free(segments);
	size_t cursor = 0;
	while (cursor < rawPath.length) {
		while (cursor < rawPath.length && rawPath[cursor] == '/') ++cursor;
		immutable start = cursor;
		while (cursor < rawPath.length && rawPath[cursor] != '/') ++cursor;
		const segment = rawPath[start .. cursor];
		if (segment.length == 0 || segment == ".") continue;
		if (segment == "..") {
			immutable count = fp.dynarray.size(segments);
			if (count > 0 && segments[count - 1] != "..")
				cast(void) fp.dynarray.removeLast(segments, 1);
			else if (!isAbsolute && !fp.dynarray.pushBack(segments, segment))
				return fp.string.String.init;
			continue;
		}
		if (!fp.dynarray.pushBack(segments, segment))
			return fp.string.String.init;
	}
	return joinNormalizedSegments(isAbsolute, fp.dynarray.slice(segments));
}

private fp.string.String joinNormalizedSegments(bool isAbsolute, const(const(char)[])[] segments) {
	fp.string.String output;
	if (isAbsolute && !fp.string.concatenate(output, "/")) {
		fp.string.free(output);
		return fp.string.String.init;
	}
	foreach (index, segment; segments) {
		if (index > 0 && !fp.string.concatenate(output, "/")) {
			fp.string.free(output);
			return fp.string.String.init;
		}
		if (!fp.string.concatenate(output, segment)) {
			fp.string.free(output);
			return fp.string.String.init;
		}
	}
	if (!isAbsolute && segments.length == 0 && !fp.string.concatenate(output, ".")) {
		fp.string.free(output);
		return fp.string.String.init;
	}
	return output;
}

/// Locates and reads a header specified as `<name.h>` or `"name.h"` using `currentFile`, embedded freestanding headers, `includeDirs`, and standard system paths.
///
/// Params:
///   spec = Header specifier including enclosing `<...>` or `"..."`.
///   currentFile = Path of the importing file for relative `"..."` resolution.
///   includeDirs = User `-I` search directories.
///   resolvedOut = Populated `ResolvedHeaderFile` on success.
///
/// Returns: True if the header was located and loaded, or false otherwise.
///
/// Examples:
/// ---
/// ResolvedHeaderFile found;
/// scope(exit) freeResolvedHeaderFile(found);
/// assert(resolveHeaderSpec("<stddef.h>", "app.ck", null, found));
/// assert(found.textSlice.length > 0);
/// ---
bool resolveHeaderSpec(const(char)[] spec, const(char)[] currentFile, const(char[])[] includeDirs, ref ResolvedHeaderFile resolvedOut) {
	freeResolvedHeaderFile(resolvedOut);
	PreprocessOptions options;
	options.includeDirs = includeDirs;
	PreprocessContext context;
	context.options = &options;
	ResolvedHeader internal;
	if (!resolveHeaderTarget(context, spec, currentFile, 0, false, internal))
		return false;
	resolvedOut.canonicalPath = internal.canonicalPath;
	resolvedOut.ownedText = internal.ownedDiskText;
	resolvedOut.textSlice = internal.textSlice;
	resolvedOut.originKind = internal.originKind;
	resolvedOut.searchIndex = internal.searchIndex;
	return true;
}

/// Detects whether a header file text `source` has a top-level `#pragma once` or classic `#ifndef GUARD` include guard (`PP-Headers`).
///
/// Params:
///   source = Raw UTF-8 header text.
///
/// Returns: `IncludeGuardKind.pragmaOnce`, `IncludeGuardKind.ifndefGuard`, or `IncludeGuardKind.none`.
///
/// Examples:
/// ---
/// assert(detectIncludeGuard("#pragma once\nint x;\n") == IncludeGuardKind.pragmaOnce);
/// assert(detectIncludeGuard("#ifndef FOO_H\n#define FOO_H\nint x;\n#endif\n") == IncludeGuardKind.ifndefGuard);
/// assert(detectIncludeGuard("int unguarded;\n") == IncludeGuardKind.none);
/// ---
IncludeGuardKind detectIncludeGuard(const(char)[] source) {
	fp.string.String unusedGuard;
	scope(exit) fp.string.free(unusedGuard);
	return detectIncludeGuardWithName(source, unusedGuard);
}

/// Normalizes physical line endings, splices `\`-newline continuations, and strips C/C++ comments into `output`.
///
/// Params:
///   input = Raw UTF-8 source text.
///   output = Destination string buffer receiving normalized text.
///   rawStrings = Whether DOIR multi-quote raw strings (`"""..."""`) are preserved verbatim without line splicing or comment stripping.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// fp.string.String clean;
/// scope(exit) fp.string.free(clean);
/// assert(normalizeSource("int /* c */ x = 1; // tail\n", clean));
/// assert(fp.string.slice(clean) == "int   x = 1;  \n");
/// ---
bool normalizeSource(const(char)[] input, ref fp.string.String output, creek.preprocess_macro.RawStringScanning rawStrings = creek.preprocess_macro.RawStringScanning.disabled) {
	fp.string.String spliced;
	scope(exit) fp.string.free(spliced);
	if (!splicePhysicalLines(input, spliced, rawStrings)) return false;
	return stripComments(fp.string.slice(spliced), output, rawStrings);
}

/// Resolves an embedded compiler-builtin freestanding header by angle-bracket name, or returns null when not a builtin header.
///
/// Params:
///   headerName = Header name inside `<...>` (for example `"stddef.h"`).
///
/// Returns: Verbatim embedded header text, or null if `headerName` is not a builtin header.
///
/// Examples:
/// ---
/// assert(lookupBuiltinHeader("stddef.h") !is null);
/// assert(lookupBuiltinHeader("nonexistent_header.h") is null);
/// ---
const(char)[] lookupBuiltinHeader(const(char)[] headerName) @safe {
	if (headerName == "stddef.h") return builtinStddef;
	if (headerName == "stdarg.h") return builtinStdarg;
	if (headerName == "stdbool.h") return builtinStdbool;
	if (headerName == "limits.h") return builtinLimits;
	if (headerName == "float.h") return builtinFloat;
	if (headerName == "stdalign.h") return builtinStdalign;
	if (headerName == "stdatomic.h") return builtinStdatomic;
	if (headerName == "complex.h") return builtinComplex;
	if (headerName == "iso646.h") return builtinIso646;
	if (headerName == "stdbit.h") return builtinStdbit;
	if (headerName == "stdckdint.h") return builtinStdckdint;
	return null;
}


// --- helpers -----------------------------------------------------------------

private struct ConditionalFrame {
	bool parentActive = true;
	bool branchActive = true;
	bool anyTaken = false;
	bool sawElse = false;
}

private struct PreprocessContext {
	ecrs.context.Context* store = null;
	const(PreprocessOptions)* options = null;
	PreprocessResult* result = null;
	creek.components.source.OriginMap originMap;
	fp.dynarray.DynamicArray!(fp.string.String) onceFiles;
	fp.dynarray.DynamicArray!size_t packStack;
	size_t currentPackAlign = 0;
	size_t braceDepth = 0;
	size_t parenDepth = 0;
}

private void freeContext(ref PreprocessContext context) {
	creek.components.source.free(context.originMap);
	foreach (ref item; fp.dynarray.slice(context.onceFiles))
		fp.string.free(item);
	fp.dynarray.free(context.onceFiles);
	fp.dynarray.free(context.packStack);
}

private PreprocessResult failPreprocess(ref PreprocessResult result, size_t line, const(char)[] message) {
	cast(void) setError(result, line, message);
	result.ok = false;
	return result;
}

private bool setError(ref PreprocessResult result, size_t line, const(char)[] message) {
	if (fp.string.size(result.errorMessage) > 0) return false;
	result.errorLine = line;
	const copy = fp.string.clone(message);
	if (!copy.isNull) result.errorMessage = cast(fp.string.String) copy.get;
	return false;
}

private bool appendByte(ref fp.string.String text, char byteChar) {
	immutable char[1] single = [byteChar];
	return fp.string.concatenate(text, single[]);
}

private bool appendRawStringNormalizedNewlines(const(char)[] slice, ref fp.string.String output) {
	size_t cursor = 0;
	while (cursor < slice.length) {
		if (slice[cursor] == '\r') {
			if (!appendByte(output, '\n')) return false;
			cursor += (cursor + 1 < slice.length && slice[cursor + 1] == '\n') ? 2 : 1;
			continue;
		}
		if (!appendByte(output, slice[cursor])) return false;
		++cursor;
	}
	return true;
}

private bool splicePhysicalLines(const(char)[] input, ref fp.string.String output, creek.preprocess_macro.RawStringScanning rawStrings) {
	size_t cursor = 0;
	while (cursor < input.length) {
		if (rawStrings == creek.preprocess_macro.RawStringScanning.enabled && input[cursor] == '"') {
			immutable rawEnd = creek.preprocess_macro.scanRawStringTokenEnd(input, cursor);
			if (rawEnd != fp.pointer.notFound) {
				if (!appendRawStringNormalizedNewlines(input[cursor .. rawEnd], output)) return false;
				cursor = rawEnd;
				continue;
			}
		}
		if (input[cursor] == '\\') {
			if (cursor + 1 < input.length && input[cursor + 1] == '\n') {
				cursor += 2;
				continue;
			}
			if (cursor + 2 < input.length && input[cursor + 1] == '\r' && input[cursor + 2] == '\n') {
				cursor += 3;
				continue;
			}
		}
		if (input[cursor] == '\r') {
			if (!appendByte(output, '\n')) return false;
			cursor += (cursor + 1 < input.length && input[cursor + 1] == '\n') ? 2 : 1;
			continue;
		}
		if (!appendByte(output, input[cursor])) return false;
		++cursor;
	}
	return true;
}

private bool stripComments(const(char)[] input, ref fp.string.String output, creek.preprocess_macro.RawStringScanning rawStrings) {
	size_t cursor = 0;
	while (cursor < input.length) {
		immutable byteChar = input[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			if (rawStrings == creek.preprocess_macro.RawStringScanning.enabled && byteChar == '"') {
				immutable rawEnd = creek.preprocess_macro.scanRawStringTokenEnd(input, cursor);
				if (rawEnd != fp.pointer.notFound) {
					if (!fp.string.concatenate(output, input[cursor .. rawEnd])) return false;
					cursor = rawEnd;
					continue;
				}
			}
			immutable start = cursor;
			++cursor;
			while (cursor < input.length) {
				if (input[cursor] == '\\' && cursor + 1 < input.length) {
					cursor += 2;
					continue;
				}
				if (input[cursor] == byteChar) {
					++cursor;
					break;
				}
				if (input[cursor] == '\n') break;
				++cursor;
			}
			if (!fp.string.concatenate(output, input[start .. cursor])) return false;
			continue;
		}
		if (byteChar == '/' && cursor + 1 < input.length && input[cursor + 1] == '/') {
			if (!appendByte(output, ' ')) return false;
			cursor += 2;
			while (cursor < input.length && input[cursor] != '\n') ++cursor;
			continue;
		}
		if (byteChar == '/' && cursor + 1 < input.length && input[cursor + 1] == '*') {
			if (!appendByte(output, ' ')) return false;
			cursor += 2;
			while (cursor + 1 < input.length && !(input[cursor] == '*' && input[cursor + 1] == '/'))
				++cursor;
			cursor = (cursor + 1 < input.length) ? cursor + 2 : input.length;
			continue;
		}
		if (!appendByte(output, byteChar)) return false;
		++cursor;
	}
	return true;
}

private bool populatePredefinedMacros(ref creek.preprocess_macro.MacroTable macros, ref const PreprocessOptions options) {
	static immutable string[2][43] builtins = [
		["__STDC__", "1"],
		["__STDC_HOSTED__", "1"],
		["__STDC_VERSION__", "202311L"],
		["__DATE__", "\"Jan  1 1970\""],
		["__TIME__", "\"00:00:00\""],
		["__CREEK__", "1"],
		["__CREEK_EXTENSIONS__", "1"],
		["__STDC_EMBED_NOT_FOUND__", "0"],
		["__STDC_EMBED_FOUND__", "1"],
		["__STDC_EMBED_EMPTY__", "2"],
		["__x86_64__", "1"],
		["__amd64__", "1"],
		["__linux__", "1"],
		["__unix__", "1"],
		["__ELF__", "1"],
		["__LP64__", "1"],
		["_LP64", "1"],
		["__WORDSIZE", "64"],
		["__BYTE_ORDER__", "1234"],
		["__ORDER_LITTLE_ENDIAN__", "1234"],
		["__ORDER_BIG_ENDIAN__", "4321"],
		["__CHAR_BIT__", "8"],
		["__SIZEOF_POINTER__", "8"],
		["__SIZEOF_LONG__", "8"],
		["__SIZEOF_INT__", "4"],
		["__SIZEOF_SHORT__", "2"],
		["__SIZEOF_LONG_LONG__", "8"],
		["__SIZEOF_SIZE_T__", "8"],
		["__SIZE_TYPE__", "unsigned long"],
		["__PTRDIFF_TYPE__", "long"],
		["__WCHAR_TYPE__", "int"],
		["__WINT_TYPE__", "unsigned int"],
		["__INTMAX_TYPE__", "long"],
		["__UINTMAX_TYPE__", "unsigned long"],
		["__INT8_TYPE__", "signed char"],
		["__INT16_TYPE__", "short"],
		["__INT32_TYPE__", "int"],
		["__INT64_TYPE__", "long"],
		["__UINT8_TYPE__", "unsigned char"],
		["__UINT16_TYPE__", "unsigned short"],
		["__UINT32_TYPE__", "unsigned int"],
		["__UINT64_TYPE__", "unsigned long"],
		["__USER_LABEL_PREFIX__", ""],
	];
	foreach (pair; builtins)
		if (!creek.preprocess_macro.defineObject(macros, pair[0], pair[1])) return false;
	if (options.freestanding && !creek.preprocess_macro.defineObject(macros, "__STDC_HOSTED__", "0")) return false;
	if (options.pthread && !creek.preprocess_macro.defineObject(macros, "_REENTRANT", "1")) return false;
	if (!defineBuiltinNumericLimits(macros)) return false;
	if (!applyTargetModelMacros(macros, options.targetModel)) return false;
	if (options.dialect == creek.driver.Dialect.creek)
		if (!creek.preprocess_macro.defineObject(macros, "__CREEK_DIALECT__", "1")) return false;
	foreach (spec; options.defines)
		if (!applyCommandLineDefine(macros, spec)) return false;
	foreach (name; options.undefines)
		if (name.length > 0 && !creek.preprocess_macro.undefineMacro(macros, name)) return false;
	return true;
}

private bool applyTargetModelMacros(ref creek.preprocess_macro.MacroTable macros, creek.types.TargetDataModel model) {
	if (model == creek.types.TargetDataModel.lp64) return true;
	if (model == creek.types.TargetDataModel.lp64DoubleLdouble)
		return creek.preprocess_macro.defineObject(macros, "__SIZEOF_LONG_DOUBLE__", "8");
	// ILP32 overrides (`x86_32_linux`): 32-bit `long`, pointers, `size_t`, and 8-byte `long double`.
	cast(void) creek.preprocess_macro.undefineMacro(macros, "__x86_64__");
	cast(void) creek.preprocess_macro.undefineMacro(macros, "__amd64__");
	cast(void) creek.preprocess_macro.undefineMacro(macros, "__LP64__");
	cast(void) creek.preprocess_macro.undefineMacro(macros, "_LP64");
	static immutable string[2][13] ilp32Defs = [
		["__i386__", "1"],
		["__ILP32__", "1"],
		["_ILP32", "1"],
		["__WORDSIZE", "32"],
		["__SIZEOF_POINTER__", "4"],
		["__SIZEOF_LONG__", "4"],
		["__SIZEOF_SIZE_T__", "4"],
		["__SIZEOF_LONG_DOUBLE__", "8"],
		["__LONG_MAX__", "2147483647L"],
		["__SIZE_MAX__", "4294967295UL"],
		["__INT64_TYPE__", "long long"],
		["__UINT64_TYPE__", "unsigned long long"],
		["__INT64_MAX__", "9223372036854775807LL"],
	];
	foreach (pair; ilp32Defs)
		if (!creek.preprocess_macro.defineObject(macros, pair[0], pair[1])) return false;
	return true;
}

private bool defineBuiltinNumericLimits(ref creek.preprocess_macro.MacroTable macros) {
	static immutable string[2][10] limits = [
		["__SCHAR_MAX__", "127"],
		["__SHRT_MAX__", "32767"],
		["__INT_MAX__", "2147483647"],
		["__LONG_MAX__", "9223372036854775807L"],
		["__LONG_LONG_MAX__", "9223372036854775807LL"],
		["__SIZE_MAX__", "18446744073709551615UL"],
		["__WCHAR_MAX__", "2147483647"],
		["__WCHAR_MIN__", "(-2147483647 - 1)"],
		["__INT64_MAX__", "9223372036854775807L"],
		["__UINT64_MAX__", "18446744073709551615UL"],
	];
	foreach (pair; limits)
		if (!creek.preprocess_macro.defineObject(macros, pair[0], pair[1])) return false;

	static immutable string[2][8] constMacros = [
		["__INT8_C", "c"],
		["__INT16_C", "c"],
		["__INT32_C", "c"],
		["__INT64_C", "c ## L"],
		["__UINT8_C", "c"],
		["__UINT16_C", "c"],
		["__UINT32_C", "c ## U"],
		["__UINT64_C", "c ## UL"],
	];
	foreach (pair; constMacros) {
		creek.components.source.MacroDefinition entry;
		entry.kind = creek.components.source.MacroKind.functionLike;
		const nameCopy = fp.string.clone(pair[0]);
		const bodyCopy = fp.string.clone(pair[1]);
		const paramCopy = fp.string.clone("c");
		if (nameCopy.isNull || bodyCopy.isNull || paramCopy.isNull) {
			if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
			if (!bodyCopy.isNull) { auto owned = cast(fp.string.String) bodyCopy.get; fp.string.free(owned); }
			if (!paramCopy.isNull) { auto owned = cast(fp.string.String) paramCopy.get; fp.string.free(owned); }
			return false;
		}
		entry.name = cast(fp.string.String) nameCopy.get;
		entry.body = cast(fp.string.String) bodyCopy.get;
		if (!fp.dynarray.pushBack(entry.parameters, cast(fp.string.String) paramCopy.get)) {
			auto owned = cast(fp.string.String) paramCopy.get;
			fp.string.free(owned);
			creek.components.source.free(entry);
			return false;
		}
		if (!creek.preprocess_macro.applyDefinition(macros, entry)) return false;
	}
	return true;
}

private bool applyCommandLineDefine(ref creek.preprocess_macro.MacroTable macros, const(char)[] spec) {
	if (spec.length == 0) return true;
	size_t eqIndex = fp.pointer.notFound;
	foreach (index, byteChar; spec) {
		if (byteChar == '=') {
			eqIndex = index;
			break;
		}
	}
	if (eqIndex == fp.pointer.notFound)
		return creek.preprocess_macro.defineObject(macros, spec, "1");
	if (eqIndex == 0) return true;
	return creek.preprocess_macro.defineObject(macros, spec[0 .. eqIndex], spec[eqIndex + 1 .. $]);
}

private const(char)[] trimHorizontal(const(char)[] text) @safe {
	size_t start = 0;
	while (start < text.length && (text[start] == ' ' || text[start] == '\t' || text[start] == '\v' || text[start] == '\f'))
		++start;
	size_t end = text.length;
	while (end > start && (text[end - 1] == ' ' || text[end - 1] == '\t' || text[end - 1] == '\v' || text[end - 1] == '\f'))
		--end;
	return text[start .. end];
}

private bool isOnceMarked(ref const PreprocessContext context, const(char)[] canonicalPath) {
	foreach (ref item; fp.dynarray.slice(context.onceFiles))
		if (fp.string.slice(item) == canonicalPath) return true;
	return false;
}

private bool markOnceFile(ref PreprocessContext context, const(char)[] canonicalPath) {
	if (isOnceMarked(context, canonicalPath)) return true;
	const copy = fp.string.clone(canonicalPath);
	if (copy.isNull) return false;
	if (!fp.dynarray.pushBack(context.onceFiles, cast(fp.string.String) copy.get)) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
		return false;
	}
	return true;
}

private creek.preprocess_macro.RawStringScanning rawStringModeForFile(ref const PreprocessContext context, const(char)[] filePath, size_t includeDepth) @safe {
	if (context.options.dialect != creek.driver.Dialect.creek)
		return creek.preprocess_macro.RawStringScanning.disabled;
	if (includeDepth == 0 || fp.string.endsWith(filePath, ".ck") || fp.string.endsWith(filePath, ".hk"))
		return creek.preprocess_macro.RawStringScanning.enabled;
	return creek.preprocess_macro.RawStringScanning.disabled;
}

private void extendLinePastRawStrings(const(char)[] text, size_t lineStart, ref size_t lineEnd, ref size_t lineNumber) @safe {
	size_t scan = lineStart;
	while (scan < lineEnd) {
		immutable byteChar = text[scan];
		if (byteChar == '"') {
			immutable rawEnd = creek.preprocess_macro.scanRawStringTokenEnd(text, scan);
			if (rawEnd != fp.pointer.notFound) {
				if (rawEnd > lineEnd) {
					foreach (byteVal; text[lineEnd .. rawEnd])
						if (byteVal == '\n') ++lineNumber;
					lineEnd = rawEnd;
					while (lineEnd < text.length && text[lineEnd] != '\n') ++lineEnd;
				}
				scan = rawEnd;
				continue;
			}
		}
		if (byteChar == '"' || byteChar == '\'') {
			++scan;
			while (scan < lineEnd && text[scan] != byteChar) {
				if (text[scan] == '\\' && scan + 1 < lineEnd) scan += 2;
				else ++scan;
			}
			if (scan < lineEnd) ++scan;
			continue;
		}
		++scan;
	}
}

// bounded: `maxIncludeDepth`, recursive `#include` file processing
private bool processFile(ref PreprocessContext context, const(char)[] filePath, const(char)[] rawText, ecrs.registry.EntityId fileEntity, size_t searchIndex, size_t includeDepth) {
	if (includeDepth >= maxIncludeDepth)
		return setError(*context.result, 0, "PP-Limits: include nesting depth exceeded");
	if (isOnceMarked(context, filePath)) return true;

	immutable fileRawMode = rawStringModeForFile(context, filePath, includeDepth);
	immutable savedRawMode = context.result.macros.rawStrings;
	context.result.macros.rawStrings = fileRawMode;
	scope(exit) context.result.macros.rawStrings = savedRawMode;

	fp.string.String clean;
	scope(exit) fp.string.free(clean);
	if (!normalizeSource(rawText, clean, fileRawMode))
		return setError(*context.result, 0, "out of memory normalizing source");
	const text = fp.string.slice(clean);

	fp.dynarray.DynamicArray!ConditionalFrame stack;
	scope(exit) fp.dynarray.free(stack);

	const savedFile = context.result.macros.currentFile;
	immutable savedLine = context.result.macros.currentLine;
	context.result.macros.currentFile = filePath;
	scope(exit) {
		context.result.macros.currentFile = savedFile;
		context.result.macros.currentLine = savedLine;
	}
	size_t cursor = 0;
	size_t lineNumber = 1;
	while (cursor < text.length) {
		context.result.macros.currentLine = lineNumber;
		immutable lineStart = cursor;
		while (cursor < text.length && text[cursor] != '\n') ++cursor;
		const firstTrimmed = trimHorizontal(text[lineStart .. cursor]);
		if (fileRawMode == creek.preprocess_macro.RawStringScanning.enabled && !(firstTrimmed.length > 0 && firstTrimmed[0] == '#'))
			extendLinePastRawStrings(text, lineStart, cursor, lineNumber);
		const line = text[lineStart .. cursor];
		if (cursor < text.length && text[cursor] == '\n') ++cursor;

		const trimmed = trimHorizontal(line);
		if (trimmed.length > 0 && trimmed[0] == '#') {
			if (!handleDirective(context, trimmed[1 .. $], filePath, searchIndex, includeDepth, lineNumber, stack))
				return false;
		} else if (isActive(stack)) {
			if (!emitExpandedLogicalLine(context, line, text, cursor, lineNumber, fileEntity, lineStart, filePath))
				return false;
		}
		++lineNumber;
	}
	if (fp.dynarray.size(stack) > 0)
		return setError(*context.result, lineNumber, "unterminated #if conditional directive");
	return true;
}

private bool isActive(ref const fp.dynarray.DynamicArray!ConditionalFrame stack) {
	immutable depth = fp.dynarray.size(stack);
	if (depth == 0) return true;
	const top = fp.dynarray.slice(stack)[depth - 1];
	return top.parentActive && top.branchActive;
}

private bool emitExpandedLogicalLine(ref PreprocessContext context, const(char)[] firstLine, const(char)[] fullText, ref size_t cursor, ref size_t lineNumber, ecrs.registry.EntityId fileEntity, size_t sourceStart, const(char)[] currentFile) {
	fp.string.String joined;
	scope(exit) fp.string.free(joined);
	const(char)[] logicalLine = firstLine;

	if (needsNextLineForMacroCall(context.result.macros, firstLine, fullText, cursor)) {
		if (!fp.string.concatenate(joined, firstLine)) return false;
		while (cursor < fullText.length && needsNextLineForMacroCall(context.result.macros, fp.string.slice(joined), fullText, cursor)) {
			immutable nextStart = cursor;
			while (cursor < fullText.length && fullText[cursor] != '\n') ++cursor;
			const nextLine = fullText[nextStart .. cursor];
			if (cursor < fullText.length && fullText[cursor] == '\n') ++cursor;
			++lineNumber;
			if (!appendByte(joined, ' ') || !fp.string.concatenate(joined, nextLine)) return false;
		}
		logicalLine = fp.string.slice(joined);
	}

	immutable outStart = fp.string.size(context.result.output);
	fp.string.String expandedLine;
	scope(exit) fp.string.free(expandedLine);
	if (!creek.preprocess_macro.expandText(context.result.macros, logicalLine, expandedLine))
		return setError(*context.result, lineNumber, "PP-Limits: macro expansion failed or exceeded limit");
	const expandedSlice = fp.string.slice(expandedLine);
	if (fp.string.contains(expandedSlice, "_Pragma")) {
		if (!emitLineHandlingPragmaOperators(context, expandedSlice, currentFile))
			return setError(*context.result, lineNumber, "out of memory processing `_Pragma`");
	} else if (!fp.string.concatenate(context.result.output, expandedSlice)) {
		return setError(*context.result, lineNumber, "out of memory appending output line");
	}
	if (!appendByte(context.result.output, '\n'))
		return setError(*context.result, lineNumber, "out of memory appending output line");
	immutable outEnd = fp.string.size(context.result.output);
	if (outEnd > maxPreprocessOutputBytes)
		return setError(*context.result, lineNumber, "PP-Limits: preprocessed output exceeded byte limit");

	updateStructuralDepth(context, fp.string.slice(context.result.output)[outStart .. outEnd]);
	return creek.components.source.appendOriginSpan(context.originMap, creek.components.source.OriginSpan(outStart, outEnd, sourceStart, sourceStart + firstLine.length, fileEntity));
}

private bool needsNextLineForMacroCall(ref const creek.preprocess_macro.MacroTable macros, const(char)[] line, const(char)[] fullText, size_t cursor) {
	if (hasUnclosedFunctionMacroCall(macros, line)) return true;
	return hasTrailingFunctionMacroIdent(macros, line) && nextNonEmptyLineStartsWithParen(fullText, cursor);
}

private bool hasTrailingFunctionMacroIdent(ref const creek.preprocess_macro.MacroTable macros, const(char)[] line) {
	size_t end = line.length;
	while (end > 0 && (line[end - 1] == ' ' || line[end - 1] == '\t' || line[end - 1] == '\r')) --end;
	if (end == 0 || !creek.preprocess_macro.isIdentContinue(line[end - 1])) return false;
	size_t start = end;
	while (start > 0 && creek.preprocess_macro.isIdentContinue(line[start - 1])) --start;
	if (!creek.preprocess_macro.isIdentStart(line[start])) return false;
	return creek.preprocess_macro.isFunctionLikeMacro(macros, line[start .. end]);
}

private bool nextNonEmptyLineStartsWithParen(const(char)[] fullText, size_t cursor) @safe {
	size_t scan = cursor;
	while (scan < fullText.length) {
		while (scan < fullText.length && (fullText[scan] == ' ' || fullText[scan] == '\t' || fullText[scan] == '\r')) ++scan;
		if (scan >= fullText.length) return false;
		if (fullText[scan] == '\n') { ++scan; continue; }
		return fullText[scan] == '(';
	}
	return false;
}

private bool emitLineHandlingPragmaOperators(ref PreprocessContext context, const(char)[] line, const(char)[] currentFile) {
	size_t cursor = 0;
	while (cursor < line.length) {
		immutable byteChar = line[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			size_t end = cursor + 1;
			while (end < line.length && line[end] != byteChar) {
				if (line[end] == '\\' && end + 1 < line.length) end += 2;
				else ++end;
			}
			if (end < line.length) ++end;
			if (!fp.string.concatenate(context.result.output, line[cursor .. end])) return false;
			cursor = end;
			continue;
		}
		if (creek.preprocess_macro.isIdentStart(byteChar)) {
			immutable start = cursor;
			while (cursor < line.length && creek.preprocess_macro.isIdentContinue(line[cursor])) ++cursor;
			const ident = line[start .. cursor];
			if (ident == "_Pragma") {
				size_t afterPragma = cursor;
				fp.string.String destringized;
				scope(exit) fp.string.free(destringized);
				if (parsePragmaOperatorCall(line, afterPragma, destringized)) {
					if (!handlePragma(context, trimHorizontal(fp.string.slice(destringized)), currentFile)) return false;
					cursor = afterPragma;
					continue;
				}
			}
			if (!fp.string.concatenate(context.result.output, ident)) return false;
			continue;
		}
		if (!appendByte(context.result.output, byteChar)) return false;
		++cursor;
	}
	return true;
}

private bool parsePragmaOperatorCall(const(char)[] line, ref size_t cursor, ref fp.string.String output) {
	size_t scan = cursor;
	while (scan < line.length && (line[scan] == ' ' || line[scan] == '\t')) ++scan;
	if (scan >= line.length || line[scan] != '(') return false;
	++scan;
	while (scan < line.length && (line[scan] == ' ' || line[scan] == '\t')) ++scan;
	if (scan < line.length && (line[scan] == 'L' || line[scan] == 'u' || line[scan] == 'U')) ++scan;
	if (scan >= line.length || line[scan] != '"') return false;
	++scan;
	while (scan < line.length && line[scan] != '"') {
		if (line[scan] == '\\' && scan + 1 < line.length && (line[scan + 1] == '"' || line[scan + 1] == '\\')) {
			if (!appendByte(output, line[scan + 1])) return false;
			scan += 2;
		} else {
			if (!appendByte(output, line[scan])) return false;
			++scan;
		}
	}
	if (scan >= line.length || line[scan] != '"') return false;
	++scan;
	while (scan < line.length && (line[scan] == ' ' || line[scan] == '\t')) ++scan;
	if (scan >= line.length || line[scan] != ')') return false;
	cursor = scan + 1;
	return true;
}

private bool hasUnclosedFunctionMacroCall(ref const creek.preprocess_macro.MacroTable macros, const(char)[] line) {
	long openParens = 0;
	bool sawFunctionMacro = false;
	size_t cursor = 0;
	while (cursor < line.length) {
		immutable byteChar = line[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			if (macros.rawStrings == creek.preprocess_macro.RawStringScanning.enabled && byteChar == '"') {
				immutable rawEnd = creek.preprocess_macro.scanRawStringTokenEnd(line, cursor);
				if (rawEnd != fp.pointer.notFound) { cursor = rawEnd; continue; }
			}
			++cursor;
			while (cursor < line.length && line[cursor] != byteChar) {
				if (line[cursor] == '\\' && cursor + 1 < line.length) cursor += 2;
				else ++cursor;
			}
			if (cursor < line.length) ++cursor;
			continue;
		}
		if (creek.preprocess_macro.isIdentStart(byteChar)) {
			immutable start = cursor;
			while (cursor < line.length && creek.preprocess_macro.isIdentContinue(line[cursor])) ++cursor;
			if (openParens == 0 && creek.preprocess_macro.isFunctionLikeMacro(macros, line[start .. cursor])) {
				size_t probe = cursor;
				while (probe < line.length && (line[probe] == ' ' || line[probe] == '\t')) ++probe;
				if (probe < line.length && line[probe] == '(') sawFunctionMacro = true;
			}
			continue;
		}
		if (byteChar == '(' && sawFunctionMacro) ++openParens;
		else if (byteChar == ')' && openParens > 0) {
			--openParens;
			if (openParens == 0) sawFunctionMacro = false;
		}
		++cursor;
	}
	return sawFunctionMacro && openParens > 0;
}

private void updateStructuralDepth(ref PreprocessContext context, const(char)[] slice) @safe {
	size_t cursor = 0;
	while (cursor < slice.length) {
		immutable byteChar = slice[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			if (context.result.macros.rawStrings == creek.preprocess_macro.RawStringScanning.enabled && byteChar == '"') {
				immutable rawEnd = creek.preprocess_macro.scanRawStringTokenEnd(slice, cursor);
				if (rawEnd != fp.pointer.notFound) { cursor = rawEnd; continue; }
			}
			++cursor;
			while (cursor < slice.length && slice[cursor] != byteChar) {
				if (slice[cursor] == '\\' && cursor + 1 < slice.length) cursor += 2;
				else ++cursor;
			}
			if (cursor < slice.length) ++cursor;
			continue;
		}
		if (byteChar == '{') ++context.braceDepth;
		else if (byteChar == '}' && context.braceDepth > 0) --context.braceDepth;
		else if (byteChar == '(') ++context.parenDepth;
		else if (byteChar == ')' && context.parenDepth > 0) --context.parenDepth;
		++cursor;
	}
}

// bounded: `maxIncludeDepth`, directive dispatch may invoke `#include`
private bool handleDirective(ref PreprocessContext context, const(char)[] afterHash, const(char)[] currentFile, size_t searchIndex, size_t includeDepth, size_t lineNumber, ref fp.dynarray.DynamicArray!ConditionalFrame stack) {
	const trimmed = trimHorizontal(afterHash);
	if (trimmed.length == 0) return true;
	size_t wordEnd = 0;
	while (wordEnd < trimmed.length && creek.preprocess_macro.isIdentContinue(trimmed[wordEnd])) ++wordEnd;
	const directive = trimmed[0 .. wordEnd];
	const rest = trimHorizontal(trimmed[wordEnd .. $]);

	if (directive == "if" || directive == "ifdef" || directive == "ifndef")
		return handleConditionalOpen(context, directive, rest, currentFile, searchIndex, lineNumber, stack);
	if (directive == "elif" || directive == "elifdef" || directive == "elifndef")
		return handleConditionalElif(context, directive, rest, currentFile, searchIndex, lineNumber, stack);
	if (directive == "else") return handleConditionalElse(context, lineNumber, stack);
	if (directive == "endif") return handleConditionalEndif(context, lineNumber, stack);
	if (!isActive(stack)) return true;

	if (directive == "define") return handleDefine(context, rest, lineNumber);
	if (directive == "undef") return handleUndef(context, rest);
	if (directive == "include") return handleInclude(context, rest, currentFile, searchIndex, includeDepth, lineNumber, false);
	if (directive == "include_next") return handleInclude(context, rest, currentFile, searchIndex, includeDepth, lineNumber, true);
	if (directive == "embed") return handleEmbed(context, rest, currentFile, searchIndex, lineNumber);
	if (directive == "pragma") return handlePragma(context, rest, currentFile);
	if (directive == "error") return setError(*context.result, lineNumber, rest.length > 0 ? rest : "#error directive");
	if (directive == "warning") return recordWarning(*context.result, currentFile, lineNumber, rest);
	if (directive == "line") return true;
	return true;
}

private bool recordWarning(ref PreprocessResult result, const(char)[] currentFile, size_t lineNumber, const(char)[] rest) {
	const trimmed = fp.string.trim(rest);
	const bodyText = trimmed.length > 0 ? trimmed : "#warning directive";
	if (!fp.string.concatenate(result.warningText, "warning: ")) return false;
	if (currentFile.length > 0) {
		if (!fp.string.concatenate(result.warningText, currentFile)
			|| !fp.string.concatenate(result.warningText, ":")
			|| !fp.string.numbers.appendUnsigned(result.warningText, lineNumber)
			|| !fp.string.concatenate(result.warningText, ": "))
			return false;
	}
	return fp.string.concatenate(result.warningText, "#warning ")
		&& fp.string.concatenate(result.warningText, bodyText)
		&& fp.string.concatenate(result.warningText, "\n");
}

private bool handleConditionalOpen(ref PreprocessContext context, const(char)[] directive, const(char)[] rest, const(char)[] currentFile, size_t searchIndex, size_t lineNumber, ref fp.dynarray.DynamicArray!ConditionalFrame stack) {
	if (fp.dynarray.size(stack) >= maxConditionalDepth)
		return setError(*context.result, lineNumber, "PP-Limits: conditional directive nesting exceeded");
	immutable parentActive = isActive(stack);
	bool taken = false;
	if (parentActive) {
		immutable evaluated = evaluateCondition(context, directive, rest, currentFile, searchIndex, lineNumber);
		if (!evaluated.ok) return false;
		taken = evaluated.taken;
	}
	return fp.dynarray.pushBack(stack, ConditionalFrame(parentActive, taken, taken, false));
}

private bool handleConditionalElif(ref PreprocessContext context, const(char)[] directive, const(char)[] rest, const(char)[] currentFile, size_t searchIndex, size_t lineNumber, ref fp.dynarray.DynamicArray!ConditionalFrame stack) {
	immutable depth = fp.dynarray.size(stack);
	if (depth == 0) return setError(*context.result, lineNumber, "unexpected #elif without matching #if");
	auto frame = &fp.dynarray.slice(stack)[depth - 1];
	if (frame.sawElse) return setError(*context.result, lineNumber, "#elif after #else");
	if (!frame.parentActive || frame.anyTaken) {
		frame.branchActive = false;
		return true;
	}
	const kind = directive == "elif" ? "if" : (directive == "elifdef" ? "ifdef" : "ifndef");
	immutable evaluated = evaluateCondition(context, kind, rest, currentFile, searchIndex, lineNumber);
	if (!evaluated.ok) return false;
	frame.branchActive = evaluated.taken;
	frame.anyTaken = evaluated.taken;
	return true;
}

private bool handleConditionalElse(ref PreprocessContext context, size_t lineNumber, ref fp.dynarray.DynamicArray!ConditionalFrame stack) {
	immutable depth = fp.dynarray.size(stack);
	if (depth == 0) return setError(*context.result, lineNumber, "unexpected #else without matching #if");
	auto frame = &fp.dynarray.slice(stack)[depth - 1];
	if (frame.sawElse) return setError(*context.result, lineNumber, "duplicate #else in conditional block");
	frame.sawElse = true;
	frame.branchActive = frame.parentActive && !frame.anyTaken;
	frame.anyTaken = true;
	return true;
}

private bool handleConditionalEndif(ref PreprocessContext context, size_t lineNumber, ref fp.dynarray.DynamicArray!ConditionalFrame stack) {
	immutable depth = fp.dynarray.size(stack);
	if (depth == 0) return setError(*context.result, lineNumber, "unexpected #endif without matching #if");
	fp.dynarray.removeAt(stack, depth - 1);
	return true;
}

private struct ConditionEval {
	bool ok = false;
	bool taken = false;
}

private ConditionEval evaluateCondition(ref PreprocessContext context, const(char)[] kind, const(char)[] rest, const(char)[] currentFile, size_t searchIndex, size_t lineNumber) {
	if (kind == "ifdef" || kind == "ifndef") {
		size_t nameEnd = 0;
		while (nameEnd < rest.length && creek.preprocess_macro.isIdentContinue(rest[nameEnd])) ++nameEnd;
		if (nameEnd == 0) {
			cast(void) setError(*context.result, lineNumber, "expected macro identifier");
			return ConditionEval.init;
		}
		immutable present = creek.preprocess_macro.queryDefined(context.result.macros, rest[0 .. nameEnd]);
		return ConditionEval(true, (kind == "ifdef") ? present : !present);
	}
	fp.string.String preResolved, expanded, postResolved;
	scope(exit) {
		fp.string.free(preResolved);
		fp.string.free(expanded);
		fp.string.free(postResolved);
	}
	if (!rewriteIfOperators(context, rest, currentFile, searchIndex, preResolved)) return ConditionEval.init;
	if (!creek.preprocess_macro.expandText(context.result.macros, fp.string.slice(preResolved), expanded)) return ConditionEval.init;
	if (!rewriteIfOperators(context, fp.string.slice(expanded), currentFile, searchIndex, postResolved)) return ConditionEval.init;

	immutable evaluated = creek.preprocess_expr.evaluateIfExpression(fp.string.slice(postResolved));
	if (!evaluated.ok) {
		fp.string.String detail;
		scope(exit) fp.string.free(detail);
		cast(void) fp.string.append(detail, currentFile, ": invalid #if expression: ", fp.string.slice(postResolved));
		cast(void) setError(*context.result, lineNumber, fp.string.slice(detail));
		return ConditionEval.init;
	}
	return ConditionEval(true, evaluated.signedValue != 0);
}

private bool rewriteIfOperators(ref PreprocessContext context, const(char)[] input, const(char)[] currentFile, size_t searchIndex, ref fp.string.String output) {
	size_t cursor = 0;
	while (cursor < input.length) {
		immutable byteChar = input[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			immutable start = cursor++;
			while (cursor < input.length && input[cursor] != byteChar) {
				if (input[cursor] == '\\' && cursor + 1 < input.length) cursor += 2;
				else ++cursor;
			}
			if (cursor < input.length) ++cursor;
			if (!fp.string.concatenate(output, input[start .. cursor])) return false;
			continue;
		}
		if (!creek.preprocess_macro.isIdentStart(byteChar)) {
			if (!appendByte(output, byteChar)) return false;
			++cursor;
			continue;
		}
		immutable start = cursor;
		while (cursor < input.length && creek.preprocess_macro.isIdentContinue(input[cursor])) ++cursor;
		const ident = input[start .. cursor];
		if (ident == "defined") {
			if (!rewriteDefinedOperator(context, input, cursor, output)) return false;
			continue;
		}
		if (ident == "__has_include" || ident == "__has_include_next") {
			if (!rewriteHasIncludeOperator(context, ident == "__has_include_next", input, cursor, currentFile, searchIndex, output))
				return false;
			continue;
		}
		if (ident == "__has_embed") {
			if (!rewriteHasEmbedOperator(context, input, cursor, currentFile, searchIndex, output))
				return false;
			continue;
		}
		if (ident == "__has_c_attribute") {
			if (!rewriteHasAttrOperator(true, input, cursor, output)) return false;
			continue;
		}
		if (ident == "__has_attribute") {
			if (!rewriteHasAttrOperator(false, input, cursor, output)) return false;
			continue;
		}
		if (ident == "__has_builtin") {
			if (!rewriteHasBuiltinOperator(input, cursor, output)) return false;
			continue;
		}
		if (!fp.string.concatenate(output, ident)) return false;
	}
	return true;
}

private bool rewriteDefinedOperator(ref PreprocessContext context, const(char)[] input, ref size_t cursor, ref fp.string.String output) {
	while (cursor < input.length && (input[cursor] == ' ' || input[cursor] == '\t')) ++cursor;
	immutable hasParen = cursor < input.length && input[cursor] == '(';
	if (hasParen) {
		++cursor;
		while (cursor < input.length && (input[cursor] == ' ' || input[cursor] == '\t')) ++cursor;
	}
	immutable nameStart = cursor;
	while (cursor < input.length && creek.preprocess_macro.isIdentContinue(input[cursor])) ++cursor;
	const name = input[nameStart .. cursor];
	if (hasParen) {
		while (cursor < input.length && (input[cursor] == ' ' || input[cursor] == '\t')) ++cursor;
		if (cursor < input.length && input[cursor] == ')') ++cursor;
	}
	immutable builtinOp = name == "__has_include" || name == "__has_include_next" || name == "__has_embed"
		|| name == "__has_c_attribute" || name == "__has_attribute";
	immutable present = builtinOp || (name.length > 0 && creek.preprocess_macro.queryDefined(context.result.macros, name));
	return appendByte(output, present ? '1' : '0');
}

private bool rewriteHasAttrOperator(bool isC23, const(char)[] input, ref size_t cursor, ref fp.string.String output) {
	while (cursor < input.length && (input[cursor] == ' ' || input[cursor] == '\t')) ++cursor;
	if (cursor >= input.length || input[cursor] != '(') return appendByte(output, '0');
	++cursor;
	immutable start = cursor;
	size_t depth = 1;
	while (cursor < input.length && depth > 0) {
		if (input[cursor] == '(') ++depth;
		else if (input[cursor] == ')') --depth;
		if (depth > 0) ++cursor;
	}
	const rawToken = trimHorizontal(input[start .. cursor]);
	if (cursor < input.length && input[cursor] == ')') ++cursor;
	const valueText = isC23 ? evaluateHasCAttribute(rawToken) : (isSupportedGnuAttrName(stripAttrUnderscores(rawToken)) ? "1" : "0");
	return fp.string.concatenate(output, valueText);
}

private bool isSupportedCreekAttrLeaf(const(char)[] leaf) @safe {
	if (fp.string.startsWith(leaf, "cxx::")) {
		const sub = leaf["cxx::".length .. $];
		return sub == "method" || sub == "static_method" || sub == "class"
			|| sub == "reference" || sub == "rvalue_reference"
			|| sub == "constructor" || sub == "copy_constructor" || sub == "move_constructor"
			|| sub == "destructor" || sub == "non_trivial" || sub == "template"
			|| sub == "virtual" || sub == "vtable" || sub == "noexcept";
	}
	return leaf == "attribute" || leaf == "ecrs"
		|| leaf == "lvalue" || leaf == "comptime_only"
		|| leaf == "link_name" || leaf == "unmangled" || leaf == "export_specialization" || leaf == "instantiate"
		|| leaf == "abi" || leaf == "mangler" || leaf == "section" || leaf == "optimize"
		|| leaf == "switch_policy" || leaf == "compile_for" || leaf == "move_only"
		|| leaf == "internal" || leaf == "panic_handler";
}

private const(char)[] evaluateHasCAttribute(const(char)[] token) @safe {
	if (token.length == 0) return "0";
	const clean = fp.string.startsWith(token, "::") ? token[2 .. $] : token;
	if (!fp.string.contains(clean, "::")) {
		const bare = stripAttrUnderscores(clean);
		if (bare == "deprecated" || bare == "fallthrough" || bare == "maybe_unused"
			|| bare == "nodiscard" || bare == "noreturn" || bare == "reproducible" || bare == "unsequenced")
			return "202311L";
		return "0";
	}
	if (fp.string.startsWith(clean, "creek::"))
		return isSupportedCreekAttrLeaf(clean["creek::".length .. $]) ? "1" : "0";
	if (fp.string.startsWith(clean, "gnu::"))
		return isSupportedGnuAttrName(stripAttrUnderscores(clean["gnu::".length .. $])) ? "1" : "0";
	return "0";
}

private const(char)[] stripAttrUnderscores(const(char)[] name) @safe {
	if (name.length > 4 && name[0] == '_' && name[1] == '_' && name[$ - 1] == '_' && name[$ - 2] == '_')
		return name[2 .. $ - 2];
	return name;
}

private bool isSupportedGnuAttrName(const(char)[] name) @safe {
	return name == "packed" || name == "aligned" || name == "section" || name == "visibility"
		|| name == "weak" || name == "always_inline" || name == "noinline" || name == "used"
		|| name == "constructor" || name == "destructor" || name == "alias"
		|| name == "noreturn" || name == "returns_twice" || name == "deprecated" || name == "unused"
		|| name == "fallthrough" || name == "warn_unused_result" || name == "pure" || name == "const";
}

private bool isSupportedBuiltinName(const(char)[] name) @safe {
	return name == "__builtin_expect" || name == "__builtin_expect_with_probability"
		|| name == "__builtin_clz" || name == "__builtin_clzl" || name == "__builtin_clzll"
		|| name == "__builtin_ctz" || name == "__builtin_ctzl" || name == "__builtin_ctzll"
		|| name == "__builtin_popcount" || name == "__builtin_popcountl" || name == "__builtin_popcountll"
		|| name == "__builtin_bswap16" || name == "__builtin_bswap32" || name == "__builtin_bswap64"
		|| name == "__builtin_memcpy" || name == "__builtin_memmove" || name == "__builtin_memset"
		|| name == "__builtin_constant_p" || name == "__builtin_types_compatible_p"
		|| name == "__builtin_huge_val" || name == "__builtin_huge_valf" || name == "__builtin_huge_vall"
		|| name == "__builtin_inf" || name == "__builtin_inff" || name == "__builtin_infl"
		|| name == "__builtin_nan" || name == "__builtin_nanf" || name == "__builtin_nanl"
		|| name == "__builtin_add_overflow" || name == "__builtin_sub_overflow" || name == "__builtin_mul_overflow"
		|| name == "__builtin_trap" || name == "__builtin_unreachable"
		|| name == "__builtin_offsetof" || name == "__builtin_alloca"
		|| name == "__builtin_va_start" || name == "__builtin_va_end"
		|| name == "__builtin_va_copy" || name == "__builtin_va_arg" || name == "__builtin_complex";
}

private bool rewriteHasBuiltinOperator(const(char)[] input, ref size_t cursor, ref fp.string.String output) {
	while (cursor < input.length && (input[cursor] == ' ' || input[cursor] == '\t')) ++cursor;
	if (cursor >= input.length || input[cursor] != '(') return appendByte(output, '0');
	++cursor;
	immutable start = cursor;
	size_t depth = 1;
	while (cursor < input.length && depth > 0) {
		if (input[cursor] == '(') ++depth;
		else if (input[cursor] == ')') --depth;
		if (depth > 0) ++cursor;
	}
	const rawName = trimHorizontal(input[start .. cursor]);
	if (cursor < input.length && input[cursor] == ')') ++cursor;
	return appendByte(output, isSupportedBuiltinName(rawName) ? '1' : '0');
}

private bool rewriteHasIncludeOperator(ref PreprocessContext context, bool isNext, const(char)[] input, ref size_t cursor, const(char)[] currentFile, size_t searchIndex, ref fp.string.String output) {
	while (cursor < input.length && (input[cursor] == ' ' || input[cursor] == '\t')) ++cursor;
	if (cursor >= input.length || input[cursor] != '(') return appendByte(output, '0');
	++cursor;
	immutable start = cursor;
	size_t depth = 1;
	while (cursor < input.length && depth > 0) {
		if (input[cursor] == '(') ++depth;
		else if (input[cursor] == ')') --depth;
		if (depth > 0) ++cursor;
	}
	const headerSpec = trimHorizontal(input[start .. cursor]);
	if (cursor < input.length && input[cursor] == ')') ++cursor;
	ResolvedHeader resolved;
	scope(exit) freeResolvedHeader(resolved);
	immutable found = resolveHeaderTarget(context, headerSpec, currentFile, searchIndex, isNext, resolved);
	return appendByte(output, found ? '1' : '0');
}

private struct EmbedParams {
	bool hasLimit = false;
	size_t limitBytes = 0;
	const(char)[] prefixText;
	const(char)[] suffixText;
	const(char)[] ifEmptyText;
}

private bool parseEmbedSpecAndParams(ref PreprocessContext context, const(char)[] rawRest, ref const(char)[] headerSpec, ref EmbedParams embedParams) {
	const trimmed = trimHorizontal(rawRest);
	if (trimmed.length < 3) return false;
	immutable opener = trimmed[0];
	immutable closer = opener == '<' ? '>' : (opener == '"' ? '"' : '\0');
	if (closer == '\0') return false;
	size_t closePos = 1;
	while (closePos < trimmed.length && trimmed[closePos] != closer) ++closePos;
	if (closePos >= trimmed.length) return false;
	headerSpec = trimmed[0 .. closePos + 1];
	size_t cursor = closePos + 1;
	while (cursor < trimmed.length) {
		while (cursor < trimmed.length && !creek.preprocess_macro.isIdentStart(trimmed[cursor])) ++cursor;
		if (cursor >= trimmed.length) break;
		immutable wordStart = cursor;
		while (cursor < trimmed.length && creek.preprocess_macro.isIdentContinue(trimmed[cursor])) ++cursor;
		const paramName = trimmed[wordStart .. cursor];
		while (cursor < trimmed.length && (trimmed[cursor] == ' ' || trimmed[cursor] == '\t')) ++cursor;
		if (cursor >= trimmed.length || trimmed[cursor] != '(') continue;
		++cursor;
		immutable argStart = cursor;
		size_t parenDepth = 1;
		while (cursor < trimmed.length && parenDepth > 0) {
			if (trimmed[cursor] == '(') ++parenDepth;
			else if (trimmed[cursor] == ')') --parenDepth;
			if (parenDepth > 0) ++cursor;
		}
		const argSlice = trimHorizontal(trimmed[argStart .. cursor]);
		if (cursor < trimmed.length && trimmed[cursor] == ')') ++cursor;
		if (paramName == "limit" || paramName == "__limit__") {
			fp.string.String expandedLimit;
			scope(exit) fp.string.free(expandedLimit);
			const limitText = creek.preprocess_macro.expandText(context.result.macros, argSlice, expandedLimit)
				? fp.string.slice(expandedLimit)
				: argSlice;
			immutable evalLimit = creek.preprocess_expr.evaluateIfExpression(limitText);
			if (evalLimit.ok && evalLimit.signedValue >= 0) {
				embedParams.hasLimit = true;
				embedParams.limitBytes = cast(size_t) evalLimit.signedValue;
			}
		} else if (paramName == "prefix" || paramName == "__prefix__") {
			embedParams.prefixText = argSlice;
		} else if (paramName == "suffix" || paramName == "__suffix__") {
			embedParams.suffixText = argSlice;
		} else if (paramName == "if_empty" || paramName == "__if_empty__") {
			embedParams.ifEmptyText = argSlice;
		}
	}
	return true;
}

private bool rewriteHasEmbedOperator(ref PreprocessContext context, const(char)[] input, ref size_t cursor, const(char)[] currentFile, size_t searchIndex, ref fp.string.String output) {
	while (cursor < input.length && (input[cursor] == ' ' || input[cursor] == '\t')) ++cursor;
	if (cursor >= input.length || input[cursor] != '(') return appendByte(output, '0');
	++cursor;
	immutable start = cursor;
	size_t depth = 1;
	while (cursor < input.length && depth > 0) {
		if (input[cursor] == '(') ++depth;
		else if (input[cursor] == ')') --depth;
		if (depth > 0) ++cursor;
	}
	const rawArgs = trimHorizontal(input[start .. cursor]);
	if (cursor < input.length && input[cursor] == ')') ++cursor;
	const(char)[] headerSpec;
	EmbedParams embedParams;
	if (!parseEmbedSpecAndParams(context, rawArgs, headerSpec, embedParams))
		return appendByte(output, '0');
	ResolvedHeader resolved;
	scope(exit) freeResolvedHeader(resolved);
	if (!resolveHeaderTarget(context, headerSpec, currentFile, searchIndex, false, resolved))
		return appendByte(output, '0');
	const bytes = resolved.textSlice;
	immutable capped = embedParams.hasLimit && embedParams.limitBytes < bytes.length;
	immutable effectiveLen = capped ? embedParams.limitBytes : bytes.length;
	return appendByte(output, effectiveLen == 0 ? '2' : '1');
}

private bool handleEmbed(ref PreprocessContext context, const(char)[] rest, const(char)[] currentFile, size_t searchIndex, size_t lineNumber) {
	fp.string.String expandedSpec;
	scope(exit) fp.string.free(expandedSpec);
	const rawSpec = (rest.length > 0 && (rest[0] == '<' || rest[0] == '"'))
		? rest
		: (creek.preprocess_macro.expandText(context.result.macros, rest, expandedSpec) ? trimHorizontal(fp.string.slice(expandedSpec)) : rest);
	const(char)[] headerSpec;
	EmbedParams embedParams;
	if (!parseEmbedSpecAndParams(context, rawSpec, headerSpec, embedParams))
		return setError(*context.result, lineNumber, "malformed #embed directive");
	ResolvedHeader resolved;
	scope(exit) freeResolvedHeader(resolved);
	if (!resolveHeaderTarget(context, headerSpec, currentFile, searchIndex, false, resolved))
		return setError(*context.result, lineNumber, "cannot locate #embed resource");
	const rawBytes = resolved.textSlice;
	immutable capped = embedParams.hasLimit && embedParams.limitBytes < rawBytes.length;
	immutable count = capped ? embedParams.limitBytes : rawBytes.length;

	fp.string.String lineOut;
	scope(exit) fp.string.free(lineOut);
	if (count == 0) {
		if (embedParams.ifEmptyText.length > 0 && !fp.string.concatenate(lineOut, embedParams.ifEmptyText))
			return setError(*context.result, lineNumber, "out of memory formatting #embed if_empty");
	} else {
		if (embedParams.prefixText.length > 0 && !fp.string.concatenate(lineOut, embedParams.prefixText))
			return setError(*context.result, lineNumber, "out of memory formatting #embed prefix");
		foreach (index; 0 .. count) {
			if (index > 0 && !fp.string.concatenate(lineOut, ","))
				return setError(*context.result, lineNumber, "out of memory formatting #embed bytes");
			if (!fp.string.numbers.appendUnsigned(lineOut, cast(ulong) cast(ubyte) rawBytes[index]))
				return setError(*context.result, lineNumber, "out of memory formatting #embed byte value");
		}
		if (embedParams.suffixText.length > 0 && !fp.string.concatenate(lineOut, embedParams.suffixText))
			return setError(*context.result, lineNumber, "out of memory formatting #embed suffix");
	}
	if (!appendByte(lineOut, '\n')) return setError(*context.result, lineNumber, "out of memory terminating #embed");
	if (!fp.string.concatenate(context.result.output, fp.string.slice(lineOut)))
		return setError(*context.result, lineNumber, "out of memory appending #embed bytes");
	if (fp.string.size(context.result.output) > maxPreprocessOutputBytes)
		return setError(*context.result, lineNumber, "PP-Limits: preprocessed output exceeded byte limit");
	return true;
}

private bool skipBalancedCall(const(char)[] input, ref size_t cursor) @safe {
	while (cursor < input.length && (input[cursor] == ' ' || input[cursor] == '\t')) ++cursor;
	if (cursor >= input.length || input[cursor] != '(') return true;
	++cursor;
	size_t depth = 1;
	while (cursor < input.length && depth > 0) {
		if (input[cursor] == '(') ++depth;
		else if (input[cursor] == ')') --depth;
		++cursor;
	}
	return true;
}

private bool handleDefine(ref PreprocessContext context, const(char)[] rest, size_t lineNumber) {
	size_t nameEnd = 0;
	while (nameEnd < rest.length && creek.preprocess_macro.isIdentContinue(rest[nameEnd])) ++nameEnd;
	if (nameEnd == 0) return setError(*context.result, lineNumber, "expected macro name after #define");
	const name = rest[0 .. nameEnd];

	creek.components.source.MacroDefinition entry;
	const nameCopy = fp.string.clone(name);
	if (nameCopy.isNull) return setError(*context.result, lineNumber, "out of memory storing macro name");
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.action = creek.components.source.MacroAction.define;

	size_t cursor = nameEnd;
	if (cursor < rest.length && rest[cursor] == '(') {
		entry.kind = creek.components.source.MacroKind.functionLike;
		if (!parseDefineParams(rest, cursor, entry)) {
			creek.components.source.free(entry);
			return setError(*context.result, lineNumber, "malformed function-like #define parameter list");
		}
	} else {
		entry.kind = creek.components.source.MacroKind.objectLike;
	}
	const trimmedBody = trimHorizontal(rest[cursor .. $]);
	// Preserve Creek's native GNU `__attribute__((...))` syntax against glibc `<sys/cdefs.h>`'s empty fallback macro.
	if (name == "__attribute__" && entry.kind == creek.components.source.MacroKind.functionLike && trimmedBody.length == 0) {
		creek.components.source.free(entry);
		return true;
	}
	const bodyCopy = fp.string.clone(trimmedBody);
	if (bodyCopy.isNull) {
		creek.components.source.free(entry);
		return setError(*context.result, lineNumber, "out of memory storing macro body");
	}
	entry.body = cast(fp.string.String) bodyCopy.get;
	return creek.preprocess_macro.applyDefinition(context.result.macros, entry);
}

private bool parseDefineParams(const(char)[] rest, ref size_t cursor, ref creek.components.source.MacroDefinition entry) {
	++cursor;
	while (cursor < rest.length) {
		while (cursor < rest.length && (rest[cursor] == ' ' || rest[cursor] == '\t')) ++cursor;
		if (cursor < rest.length && rest[cursor] == ')') {
			++cursor;
			return true;
		}
		if (cursor + 3 <= rest.length && rest[cursor .. cursor + 3] == "...") {
			entry.variadic = creek.components.source.MacroVariadic.variadic;
			cursor += 3;
			while (cursor < rest.length && (rest[cursor] == ' ' || rest[cursor] == '\t')) ++cursor;
			if (cursor < rest.length && rest[cursor] == ')') {
				++cursor;
				return true;
			}
			return false;
		}
		immutable start = cursor;
		while (cursor < rest.length && creek.preprocess_macro.isIdentContinue(rest[cursor])) ++cursor;
		if (cursor == start) return false;
		const paramCopy = fp.string.clone(rest[start .. cursor]);
		if (paramCopy.isNull || !fp.dynarray.pushBack(entry.parameters, cast(fp.string.String) paramCopy.get)) {
			if (!paramCopy.isNull) {
				auto owned = cast(fp.string.String) paramCopy.get;
				fp.string.free(owned);
			}
			return false;
		}
		while (cursor < rest.length && (rest[cursor] == ' ' || rest[cursor] == '\t')) ++cursor;
		if (cursor + 3 <= rest.length && rest[cursor .. cursor + 3] == "...") {
			entry.variadic = creek.components.source.MacroVariadic.variadic;
			cursor += 3;
			while (cursor < rest.length && (rest[cursor] == ' ' || rest[cursor] == '\t')) ++cursor;
		}
		if (cursor < rest.length && rest[cursor] == ',') ++cursor;
		else if (cursor < rest.length && rest[cursor] == ')') {
			++cursor;
			return true;
		} else return false;
	}
	return false;
}

private bool handleUndef(ref PreprocessContext context, const(char)[] rest) {
	size_t nameEnd = 0;
	while (nameEnd < rest.length && creek.preprocess_macro.isIdentContinue(rest[nameEnd])) ++nameEnd;
	if (nameEnd == 0) return true;
	return creek.preprocess_macro.undefineMacro(context.result.macros, rest[0 .. nameEnd]);
}

private bool handlePragma(ref PreprocessContext context, const(char)[] rest, const(char)[] currentFile) {
	if (rest == "once" || fp.string.startsWith(rest, "once "))
		return markOnceFile(context, currentFile);
	if (fp.string.startsWith(rest, "pack"))
		return handlePragmaPack(context, trimHorizontal(rest["pack".length .. $]));
	return true;
}

private bool parseSmallPowerOfTwoPack(const(char)[] text, ref size_t valueOut) @safe {
	const trimmed = trimHorizontal(text);
	if (trimmed.length == 0) return false;
	size_t parsed = 0;
	foreach (digit; trimmed) {
		if (digit < '0' || digit > '9') return false;
		parsed = parsed * 10 + cast(size_t) (digit - '0');
		if (parsed > 64) return false;
	}
	if (parsed != 1 && parsed != 2 && parsed != 4 && parsed != 8 && parsed != 16) return false;
	valueOut = parsed;
	return true;
}

private bool emitPragmaPackMarker(ref PreprocessContext context, size_t packAlign) {
	if (!fp.string.concatenate(context.result.output, "__creek_pragma_pack(")) return false;
	if (!fp.string.numbers.appendUnsigned(context.result.output, packAlign)) return false;
	return fp.string.concatenate(context.result.output, ");\n");
}

private bool handlePragmaPack(ref PreprocessContext context, const(char)[] tail) {
	if (tail.length < 2 || tail[0] != '(') return true;
	size_t close = 1;
	while (close < tail.length && tail[close] != ')') ++close;
	if (close >= tail.length) return true;
	const inner = trimHorizontal(tail[1 .. close]);
	immutable previous = context.currentPackAlign;
	if (inner.length == 0) {
		context.currentPackAlign = 0;
	} else if (fp.string.startsWith(inner, "push")) {
		if (!fp.dynarray.pushBack(context.packStack, context.currentPackAlign)) return false;
		const afterPush = trimHorizontal(inner["push".length .. $]);
		if (afterPush.length > 0 && afterPush[0] == ',') {
			const argPart = trimHorizontal(afterPush[1 .. $]);
			size_t comma = 0;
			while (comma < argPart.length && argPart[comma] != ',') ++comma;
			const numSlice = comma < argPart.length ? trimHorizontal(argPart[comma + 1 .. $]) : argPart;
			size_t packVal = 0;
			if (parseSmallPowerOfTwoPack(numSlice, packVal)) context.currentPackAlign = packVal;
		}
	} else if (fp.string.startsWith(inner, "pop")) {
		immutable stackLen = fp.dynarray.size(context.packStack);
		if (stackLen > 0) {
			context.currentPackAlign = context.packStack[stackLen - 1];
			fp.dynarray.removeAt(context.packStack, stackLen - 1);
		} else {
			context.currentPackAlign = 0;
		}
	} else {
		size_t packVal = 0;
		if (parseSmallPowerOfTwoPack(inner, packVal)) context.currentPackAlign = packVal;
	}
	if (context.currentPackAlign != previous)
		return emitPragmaPackMarker(context, context.currentPackAlign);
	return true;
}

private struct ResolvedHeader {
	fp.string.String canonicalPath;
	fp.string.String ownedDiskText;
	const(char)[] textSlice;
	creek.components.source.SourceOriginKind originKind = creek.components.source.SourceOriginKind.diskFile;
	size_t searchIndex = 0;
}

private void freeResolvedHeader(ref ResolvedHeader header) {
	fp.string.free(header.canonicalPath);
	fp.string.free(header.ownedDiskText);
	header = ResolvedHeader.init;
}

// bounded: `maxIncludeDepth`, recursive `#include` file processing
private bool handleInclude(ref PreprocessContext context, const(char)[] rest, const(char)[] currentFile, size_t searchIndex, size_t includeDepth, size_t lineNumber, bool isNext) {
	fp.string.String expandedSpec;
	scope(exit) fp.string.free(expandedSpec);
	const(char)[] spec = rest;
	if (rest.length > 0 && rest[0] != '<' && rest[0] != '"') {
		if (!creek.preprocess_macro.expandText(context.result.macros, rest, expandedSpec))
			return setError(*context.result, lineNumber, "failed expanding computed #include path");
		spec = trimHorizontal(fp.string.slice(expandedSpec));
	}

	ResolvedHeader resolved;
	scope(exit) freeResolvedHeader(resolved);
	if (!resolveHeaderTarget(context, spec, currentFile, searchIndex, isNext, resolved)) {
		fp.string.String message;
		scope(exit) fp.string.free(message);
		cast(void) fp.string.concatenate(message, "cannot find included header ");
		cast(void) fp.string.concatenate(message, spec);
		return setError(*context.result, lineNumber, fp.string.slice(message));
	}

	const pathSlice = fp.string.slice(resolved.canonicalPath);
	if (resolved.originKind == creek.components.source.SourceOriginKind.diskFile)
		recordIncludedDep(*context.result, pathSlice, resolved.textSlice);
	if (isOnceMarked(context, pathSlice)) return true;

	// Attempt opportunistic header-to-DOIR-module promotion for top-level guarded `#include`s (`PP-Headers`).
	if (!isNext && context.braceDepth == 0 && context.parenDepth == 0 && context.options.promoteHook.tryPromote !is null) {
		fp.string.String guardName;
		scope(exit) fp.string.free(guardName);
		if (detectIncludeGuardWithName(resolved.textSlice, guardName) != IncludeGuardKind.none) {
			const candidate = HeaderPromoteCandidate(pathSlice, resolved.textSlice, fp.string.slice(guardName), resolved.originKind, resolved.searchIndex);
			immutable promoted = context.options.promoteHook.tryPromote(cast(void*) context.options.promoteHook.userData, candidate, context.result.macros, *context.options, *context.store);
			if (promoted.outcome == HeaderPromoteOutcome.failed)
				return setError(*context.result, lineNumber, "header module promotion failed");
			if (promoted.outcome == HeaderPromoteOutcome.promoted)
				return applyPromotedHeader(context, promoted.headerEntity, pathSlice);
		}
	}

	immutable childFile = creek.components.source.registerSourceFile(*context.store, pathSlice, resolved.textSlice, resolved.originKind);
	if (childFile == ecrs.registry.invalidEntity)
		return setError(*context.result, lineNumber, "out of memory registering included header");
	return processFile(context, pathSlice, resolved.textSlice, childFile, resolved.searchIndex, includeDepth + 1);
}

private void recordIncludedDep(ref PreprocessResult result, const(char)[] path, const(char)[] bytes) {
	foreach (ref existing; fp.dynarray.slice(result.includedDeps))
		if (fp.string.slice(existing.path) == path) return;
	const copy = fp.string.clone(path);
	if (copy.isNull) return;
	ulong hash = 14_695_981_039_346_656_037UL;
	foreach (byteChar; bytes) {
		hash ^= cast(ubyte) byteChar;
		hash *= 1_099_511_628_211UL;
	}
	if (!fp.dynarray.pushBack(result.includedDeps, IncludedDep(cast(fp.string.String) copy.get, hash))) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
	}
}

private bool applyPromotedHeader(ref PreprocessContext context, ecrs.registry.EntityId headerEntity, const(char)[] canonicalPath) @trusted {
	if (const meta = ecrs.context.findComponent!(creek.components.source.PromotedHeader)(*context.store, headerEntity)) {
		foreach (ref dep; fp.dynarray.slice(meta.includedDeps))
			recordIncludedDepHash(*context.result, fp.string.slice(dep.path), dep.contentHash);
		if (context.result.macros.tracking == creek.preprocess_macro.QueryTracking.recordExternal) {
			foreach (ref queried; fp.dynarray.slice(meta.queriedExternalMacros))
				cast(void) creek.preprocess_macro.queryDefined(context.result.macros, fp.string.slice(queried.name));
		}
	}
	if (auto macros = ecrs.context.findComponent!(creek.components.source.HeaderMacros)(*context.store, headerEntity)) {
		if (!creek.preprocess_macro.replayHeaderMacros(context.result.macros, *macros))
			return false;
	}
	if (!markOnceFile(context, canonicalPath)) return false;
	auto imported = ecrs.context.ensureComponent!(creek.components.source.ImportedHeaders)(*context.store, context.result.unitEntity);
	if (imported is null) return false;
	foreach (existing; fp.dynarray.slice(imported.related))
		if (existing == headerEntity) return true;
	return fp.dynarray.pushBack(imported.related, headerEntity);
}

private void recordIncludedDepHash(ref PreprocessResult result, const(char)[] path, ulong hash) {
	foreach (ref existing; fp.dynarray.slice(result.includedDeps))
		if (fp.string.slice(existing.path) == path) return;
	const copy = fp.string.clone(path);
	if (copy.isNull) return;
	if (!fp.dynarray.pushBack(result.includedDeps, IncludedDep(cast(fp.string.String) copy.get, hash))) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
	}
}

private bool resolveHeaderTarget(ref PreprocessContext context, const(char)[] spec, const(char)[] currentFile, size_t currentSearchIndex, bool isNext, ref ResolvedHeader resolved) {
	if (spec.length < 3) return false;
	immutable isAngle = spec[0] == '<' && spec[$ - 1] == '>';
	immutable isQuoted = spec[0] == '"' && spec[$ - 1] == '"';
	if (!isAngle && !isQuoted) return false;
	const headerName = spec[1 .. $ - 1];
	if (headerName.length == 0) return false;

	immutable startIndex = isNext ? currentSearchIndex + 1 : 0;
	// Slot 0: relative to current file for quoted includes.
	if (isQuoted && startIndex == 0) {
		if (tryLoadRelative(currentFile, headerName, 0, resolved)) return true;
	}
	// Slot 1: embedded compiler-builtin freestanding headers.
	if (startIndex <= 1) {
		const builtin = lookupBuiltinHeader(headerName);
		if (builtin !is null) {
			const tagged = fp.string.joined("<builtin>/", headerName);
			if (tagged.isNull) return false;
			resolved.canonicalPath = cast(fp.string.String) tagged.get;
			resolved.textSlice = builtin;
			resolved.originKind = creek.components.source.SourceOriginKind.builtinHeader;
			resolved.searchIndex = 1;
			return true;
		}
	}
	// Slots 2 .. 2 + includeDirs.length: user `-I` directories.
	foreach (index, dir; context.options.includeDirs) {
		immutable slot = 2 + index;
		if (slot < startIndex) continue;
		if (tryLoadInDirectory(dir, headerName, slot, resolved)) return true;
	}
	// Extra `-isystem` directories checked after `-I` and before default system paths.
	immutable baseIsystemSlot = 2 + context.options.includeDirs.length;
	foreach (index, dir; context.options.systemIncludeDirs) {
		immutable slot = baseIsystemSlot + index;
		if (slot < startIndex) continue;
		if (tryLoadInDirectory(dir, headerName, slot, resolved)) return true;
	}
	// Trailing slots: standard Linux system include directories.
	static immutable string[3] systemDirs = [
		"/usr/local/include",
		"/usr/include/x86_64-linux-gnu",
		"/usr/include",
	];
	immutable baseSystemSlot = baseIsystemSlot + context.options.systemIncludeDirs.length;
	foreach (index, dir; systemDirs) {
		immutable slot = baseSystemSlot + index;
		if (slot < startIndex) continue;
		if (tryLoadInDirectory(dir, headerName, slot, resolved)) return true;
	}
	return false;
}

private bool processForceIncludes(ref PreprocessContext context, const(char)[] primaryPath, const(char[])[] forceIncludes) @trusted {
	foreach (incPath; forceIncludes) {
		if (incPath.length == 0) continue;
		ResolvedHeader resolved;
		scope(exit) freeResolvedHeader(resolved);
		fp.string.String quotedSpec;
		scope(exit) fp.string.free(quotedSpec);
		cast(void) fp.string.append(quotedSpec, "\"", incPath, "\"");
		if (!tryLoadPath(incPath, 0, resolved) && !resolveHeaderTarget(context, fp.string.slice(quotedSpec), primaryPath, 0, false, resolved)) {
			fp.string.String message;
			scope(exit) fp.string.free(message);
			cast(void) fp.string.append(message, "cannot open `-include` file `", incPath, "`");
			return setError(*context.result, 0, fp.string.slice(message));
		}
		if (resolved.originKind == creek.components.source.SourceOriginKind.diskFile)
			cast(void) recordIncludedDep(*context.result, fp.string.slice(resolved.canonicalPath), resolved.textSlice);
		immutable incEntity = creek.components.source.registerSourceFile(*context.store, fp.string.slice(resolved.canonicalPath), resolved.textSlice, resolved.originKind);
		if (incEntity == ecrs.registry.invalidEntity)
			return setError(*context.result, 0, "out of memory registering `-include` file");
		if (!processFile(context, fp.string.slice(resolved.canonicalPath), resolved.textSlice, incEntity, resolved.searchIndex, 1))
			return false;
	}
	return true;
}

private bool tryLoadRelative(const(char)[] currentFile, const(char)[] headerName, size_t slot, ref ResolvedHeader resolved) {
	if (headerName[0] == '/') return tryLoadPath(headerName, slot, resolved);
	size_t slash = currentFile.length;
	while (slash > 0 && currentFile[slash - 1] != '/') --slash;
	const dir = slash > 0 ? currentFile[0 .. slash - 1] : ".";
	return tryLoadInDirectory(dir, headerName, slot, resolved);
}

private bool tryLoadInDirectory(const(char)[] dir, const(char)[] headerName, size_t slot, ref ResolvedHeader resolved) {
	immutable trailingSlash = dir.length > 0 && dir[$ - 1] == '/';
	const joined = trailingSlash
		? fp.string.joined(dir, headerName)
		: fp.string.joined(dir, "/", headerName);
	if (joined.isNull) return false;
	auto ownedPath = cast(fp.string.String) joined.get;
	scope(exit) fp.string.free(ownedPath);
	return tryLoadPath(fp.string.slice(ownedPath), slot, resolved);
}

private bool tryLoadPath(const(char)[] candidatePath, size_t slot, ref ResolvedHeader resolved) {
	const read = fp.io.readFile(candidatePath);
	if (read.isNull) return false;
	auto normalized = normalizeFilePath(candidatePath);
	if (fp.string.size(normalized) == 0) {
		auto ownedText = cast(fp.string.String) read.get;
		fp.string.free(ownedText);
		return false;
	}
	resolved.canonicalPath = normalized;
	resolved.ownedDiskText = cast(fp.string.String) read.get;
	resolved.textSlice = fp.string.slice(resolved.ownedDiskText);
	resolved.originKind = creek.components.source.SourceOriginKind.diskFile;
	resolved.searchIndex = slot;
	return true;
}

private bool hasTopLevelPragmaOnce(const(char)[] text) {
	size_t depth = 0;
	size_t cursor = 0;
	while (cursor < text.length) {
		immutable start = cursor;
		while (cursor < text.length && text[cursor] != '\n') ++cursor;
		const trimmed = trimHorizontal(text[start .. cursor]);
		if (cursor < text.length && text[cursor] == '\n') ++cursor;
		if (trimmed.length == 0 || trimmed[0] != '#') continue;
		const rest = trimHorizontal(trimmed[1 .. $]);
		if (fp.string.startsWith(rest, "if")) ++depth;
		else if (fp.string.startsWith(rest, "endif") && depth > 0) --depth;
		else if (depth == 0 && fp.string.startsWith(rest, "pragma")) {
			const pragmaArg = trimHorizontal(rest[6 .. $]);
			if (pragmaArg == "once" || fp.string.startsWith(pragmaArg, "once ")) return true;
		}
	}
	return false;
}

private IncludeGuardKind detectIncludeGuardWithName(const(char)[] source, ref fp.string.String guardOut) {
	fp.string.String clean;
	scope(exit) fp.string.free(clean);
	if (!normalizeSource(source, clean)) return IncludeGuardKind.none;
	const text = fp.string.slice(clean);
	if (hasTopLevelPragmaOnce(text)) return IncludeGuardKind.pragmaOnce;
	if (hasClassicIfndefGuard(text, guardOut)) return IncludeGuardKind.ifndefGuard;
	return IncludeGuardKind.none;
}

private bool hasClassicIfndefGuard(const(char)[] text, ref fp.string.String guardOut) {
	size_t cursor = 0;
	const(char)[] guardName;
	bool sawDefine = false;
	size_t depth = 0;
	bool closedOuter = false;

	while (cursor < text.length) {
		immutable start = cursor;
		while (cursor < text.length && text[cursor] != '\n') ++cursor;
		const trimmed = trimHorizontal(text[start .. cursor]);
		if (cursor < text.length && text[cursor] == '\n') ++cursor;
		if (trimmed.length == 0) continue;
		if (closedOuter) return false;
		if (guardName.length == 0) {
			if (trimmed[0] != '#') return false;
			const afterHash = trimHorizontal(trimmed[1 .. $]);
			if (!fp.string.startsWith(afterHash, "ifndef")) return false;
			const rest = trimHorizontal(afterHash[6 .. $]);
			size_t end = 0;
			while (end < rest.length && creek.preprocess_macro.isIdentContinue(rest[end])) ++end;
			if (end == 0) return false;
			guardName = rest[0 .. end];
			depth = 1;
			continue;
		}
		if (trimmed[0] != '#') continue;
		const afterHash = trimHorizontal(trimmed[1 .. $]);
		if (depth == 1 && !sawDefine && fp.string.startsWith(afterHash, "define")) {
			const rest = trimHorizontal(afterHash[6 .. $]);
			size_t end = 0;
			while (end < rest.length && creek.preprocess_macro.isIdentContinue(rest[end])) ++end;
			if (rest[0 .. end] == guardName) sawDefine = true;
		}
		if (fp.string.startsWith(afterHash, "ifdef") || fp.string.startsWith(afterHash, "ifndef") || fp.string.startsWith(afterHash, "if ") || fp.string.startsWith(afterHash, "if(")) {
			++depth;
		} else if (fp.string.startsWith(afterHash, "endif")) {
			if (depth == 0) return false;
			--depth;
			if (depth == 0) closedOuter = true;
		} else if (depth == 1 && (fp.string.startsWith(afterHash, "else") || fp.string.startsWith(afterHash, "elif"))) {
			return false;
		}
	}
	if (!sawDefine || !closedOuter) return false;
	const copy = fp.string.clone(guardName);
	if (!copy.isNull) guardOut = cast(fp.string.String) copy.get;
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Native preprocessor expands C23 directives, macros, conditionals, and real Linux glibc `<stdio.h>`, `<stdlib.h>`, and `<stdint.h>` cleanly into parseable C23.
	static import creek.syntax.grammar;
	static import parse.vm;

	auto store = ecrs.context.create();
	scope(exit) {
		creek.components.source.freeAllSourceComponents(store);
		ecrs.context.free(store);
	}
	PreprocessOptions options;
	options.dialect = creek.driver.Dialect.strictC23;

	static immutable string sample =
		"#include <stdio.h>\n" ~
		"#include <stdlib.h>\n" ~
		"#include <stdint.h>\n" ~
		"int main(void) {\n" ~
		"	int32_t value = EOF;\n" ~
		"	printf(\"value=%d\\n\", value);\n" ~
		"	return EXIT_SUCCESS;\n" ~
		"}\n";
	auto result = preprocessSource(store, "glibc_probe.c", sample, options);
	scope(exit) free(result);
	assert(result.ok, "real glibc stdio/stdlib/stdint preprocess cleanly");
	assert(fp.string.contains(result.output, "printf"), "printf declaration present in preprocessed output");
	assert(fp.string.contains(result.output, "(-1)"), "EOF macro expanded");

	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23), "strict C23 grammar loads");
	const parsed = creek.syntax.grammar.parseInto(grammar, store, fp.string.slice(result.output));
	assert(parsed.ok, "real preprocessed glibc stdio/stdlib/stdint parse cleanly through libparse");
}

@system unittest {
	// Include-guard detector distinguishes `#pragma once`, `#ifndef` guards, and unguarded files.
	assert(detectIncludeGuard("#pragma once\nint a;\n") == IncludeGuardKind.pragmaOnce, "detects pragma once");
	assert(detectIncludeGuard("/* header */\n#ifndef MY_H\n#define MY_H 1\n#if 1\nint a;\n#endif\n#endif\n") == IncludeGuardKind.ifndefGuard, "detects nested ifndef guard");
	assert(detectIncludeGuard("#ifndef PART\n#define PART\n#endif\nint trailing;\n") == IncludeGuardKind.none, "rejects trailing code after guard");
	assert(detectIncludeGuard("#ifndef A\n#define A\n#else\n#endif\n") == IncludeGuardKind.none, "rejects guard with top-level else");
}

@system unittest {
	// `__CREEK__` and `__CREEK_EXTENSIONS__` are predefined in all builds, while `__CREEK_DIALECT__` tracks `--std=creek`.
	auto store = ecrs.context.create();
	scope(exit) {
		creek.components.source.freeAllSourceComponents(store);
		ecrs.context.free(store);
	}
	static immutable string probe =
		"#if defined(__CREEK__) && defined(__CREEK_EXTENSIONS__)\n" ~
		"int has_creek = __CREEK__;\n" ~
		"#endif\n" ~
		"#ifdef __CREEK_DIALECT__\n" ~
		"int in_dialect = __CREEK_DIALECT__;\n" ~
		"#endif\n";

	PreprocessOptions c23Opts;
	c23Opts.dialect = creek.driver.Dialect.strictC23;
	auto c23Out = preprocessSource(store, "probe.c", probe, c23Opts);
	scope(exit) free(c23Out);
	assert(c23Out.ok, "strict C23 probe preprocesses");
	assert(fp.string.contains(c23Out.output, "int has_creek = 1;"), "__CREEK__ defined in strict C23 mode");
	assert(!fp.string.contains(c23Out.output, "in_dialect"), "__CREEK_DIALECT__ omitted in strict C23 mode");

	PreprocessOptions creekOpts;
	creekOpts.dialect = creek.driver.Dialect.creek;
	auto creekOut = preprocessSource(store, "probe.ck", probe, creekOpts);
	scope(exit) free(creekOut);
	assert(creekOut.ok, "Creek dialect probe preprocesses");
	assert(fp.string.contains(creekOut.output, "int has_creek = 1;"), "__CREEK__ defined in Creek dialect mode");
	assert(fp.string.contains(creekOut.output, "int in_dialect = 1;"), "__CREEK_DIALECT__ defined in Creek dialect mode");
}
