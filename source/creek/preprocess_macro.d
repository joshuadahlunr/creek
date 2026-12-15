/// Macro symbol table, demand-tracked external macro query recording, and ISO C23 macro expansion (`#`, `##`, `__VA_ARGS__`, `__VA_OPT__`, blue-paint hide sets) (`PP-C23`, `PP-Headers`).
module creek.preprocess_macro;

static import creek.components.source;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Maximum recursive macro expansion depth permitted before stopping (`PP-Limits`).
enum size_t maxMacroExpansionDepth = 128;

/// Maximum expanded text length in bytes allowed from a single expansion step (`PP-Limits`).
enum size_t maxExpansionBytes = 2 * 1024 * 1024;

/// Controls whether macro lookups record external queries for header-module fingerprinting.
enum QueryTracking : ubyte {
	disabled, /// Do not record queried external macros.
	recordExternal, /// Record external macros queried that were not defined inside the current header.
}

/// Active macro table supporting lookup, mutation, hide sets, and external query tracking.
/// Release with `scope(exit) free(table)`.
struct MacroTable {
	fp.dynarray.DynamicArray!(creek.components.source.MacroDefinition) definitions; /// Active macro definitions; owned.
	fp.dynarray.DynamicArray!(fp.string.String) localDefinedNames; /// Macro names defined inside the current candidate header; owned.
	fp.dynarray.DynamicArray!(creek.components.source.QueriedMacro) queriedExternal; /// External macros queried while tracking; owned.
	fp.dynarray.DynamicArray!(creek.components.source.MacroDefinition) exportedDelta; /// Net definitions/undefines produced while tracking; owned.
	QueryTracking tracking = QueryTracking.disabled; /// Whether external queries and delta exports are tracked.
}


// --- lifecycle ---------------------------------------------------------------

/// Releases all owned macro definitions and tracking buffers inside `table`.
///
/// Params:
///   table = Macro table to release.
///
/// Examples:
/// ---
/// MacroTable table;
/// free(table);
/// assert(validateInvariants(table));
/// ---
void free(ref MacroTable table) {
	foreach (ref entry; fp.dynarray.slice(table.definitions))
		creek.components.source.free(entry);
	fp.dynarray.free(table.definitions);
	foreach (ref localName; fp.dynarray.slice(table.localDefinedNames))
		fp.string.free(localName);
	fp.dynarray.free(table.localDefinedNames);
	foreach (ref queried; fp.dynarray.slice(table.queriedExternal))
		creek.components.source.free(queried);
	fp.dynarray.free(table.queriedExternal);
	foreach (ref delta; fp.dynarray.slice(table.exportedDelta))
		creek.components.source.free(delta);
	fp.dynarray.free(table.exportedDelta);
	table = MacroTable.init;

	assert(validateInvariants(table), "freed macro table satisfies invariants");
}

/// Clones active definitions from `source` into `destination` without copying query tracking state.
/// Returns false on allocation refusal, clearing `destination`.
///
/// Params:
///   source = Source macro table whose active definitions are copied.
///   destination = Destination macro table to populate.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// MacroTable original, copy;
/// scope(exit) free(original);
/// scope(exit) free(copy);
/// assert(defineObject(original, "FOO", "42"));
/// assert(cloneDefinitions(original, copy));
/// assert(isDefined(copy, "FOO"));
/// ---
bool cloneDefinitions(ref const MacroTable source, ref MacroTable destination) {
	free(destination);
	foreach (ref item; fp.dynarray.slice(source.definitions)) {
		auto cloned = creek.components.source.cloneMacro(item);
		if (cloned.isNull || !fp.dynarray.pushBack(destination.definitions, cloned.get)) {
			if (!cloned.isNull) {
				auto owned = cloned.get;
				creek.components.source.free(owned);
			}
			free(destination);
			return false;
		}
	}
	return true;
}


// --- mutations and lookups ---------------------------------------------------

/// Defines or replaces an object-like macro `name` with replacement `body`.
/// Returns false on allocation refusal.
///
/// Params:
///   table = Target macro table.
///   name = Macro identifier.
///   bodyText = Replacement list text.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// MacroTable table;
/// scope(exit) free(table);
/// assert(defineObject(table, "ANSWER", "42"));
/// assert(isDefined(table, "ANSWER"));
/// ---
bool defineObject(ref MacroTable table, const(char)[] name, const(char)[] bodyText) {
	assert(name.length > 0, "macro name must be non-empty");

	creek.components.source.MacroDefinition entry;
	const nameCopy = fp.string.clone(name);
	const bodyCopy = fp.string.clone(bodyText);
	if (nameCopy.isNull || bodyCopy.isNull) {
		if (!nameCopy.isNull) {
			auto ownedName = cast(fp.string.String) nameCopy.get;
			fp.string.free(ownedName);
		}
		if (!bodyCopy.isNull) {
			auto ownedBody = cast(fp.string.String) bodyCopy.get;
			fp.string.free(ownedBody);
		}
		return false;
	}
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.body = cast(fp.string.String) bodyCopy.get;
	entry.kind = creek.components.source.MacroKind.objectLike;
	entry.action = creek.components.source.MacroAction.define;
	return applyDefinition(table, entry);
}

/// Inserts or replaces a macro entry in `table` (taking ownership of `entry` on success, freeing it on failure).
///
/// Params:
///   table = Target macro table.
///   entry = Macro definition or undefine action to apply.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.components.source;
/// static import fp.string;
/// MacroTable table;
/// scope(exit) free(table);
/// creek.components.source.MacroDefinition entry;
/// entry.name = fp.string.clone("X").get;
/// entry.body = fp.string.clone("1").get;
/// assert(applyDefinition(table, entry));
/// assert(isDefined(table, "X"));
/// ---
bool applyDefinition(ref MacroTable table, ref creek.components.source.MacroDefinition entry) {
	assert(fp.string.size(entry.name) > 0, "applied macro has non-empty name");

	const nameSlice = fp.string.slice(entry.name);
	if (table.tracking == QueryTracking.recordExternal) {
		if (!recordLocalName(table, nameSlice) || !recordDelta(table, entry)) {
			creek.components.source.free(entry);
			return false;
		}
	}
	immutable existing = findIndex(table, nameSlice);
	if (entry.action == creek.components.source.MacroAction.undefine) {
		if (existing != fp.pointer.notFound) {
			creek.components.source.free(table.definitions[existing]);
			fp.dynarray.removeAt(table.definitions, existing);
		}
		creek.components.source.free(entry);
		return true;
	}
	if (existing != fp.pointer.notFound) {
		creek.components.source.free(table.definitions[existing]);
		table.definitions[existing] = entry;
		entry = creek.components.source.MacroDefinition.init;
		return true;
	}
	if (!fp.dynarray.pushBack(table.definitions, entry)) {
		creek.components.source.free(entry);
		return false;
	}
	entry = creek.components.source.MacroDefinition.init;
	return true;
}

/// Removes `name` from `table` if defined, recording `#undef` when tracking.
///
/// Params:
///   table = Target macro table.
///   name = Macro name to undefine.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// MacroTable table;
/// scope(exit) free(table);
/// assert(defineObject(table, "TEMP", "1"));
/// assert(undefineMacro(table, "TEMP"));
/// assert(!isDefined(table, "TEMP"));
/// ---
bool undefineMacro(ref MacroTable table, const(char)[] name) {
	assert(name.length > 0, "undefine name must be non-empty");

	creek.components.source.MacroDefinition entry;
	const nameCopy = fp.string.clone(name);
	if (nameCopy.isNull) return false;
	entry.name = cast(fp.string.String) nameCopy.get;
	entry.action = creek.components.source.MacroAction.undefine;
	return applyDefinition(table, entry);
}

/// Replays every exported macro definition and `#undef` from `macros` into `table`.
///
/// Params:
///   table = Destination macro table.
///   macros = Exported header macro list to replay.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.components.source;
/// MacroTable table;
/// scope(exit) free(table);
/// creek.components.source.HeaderMacros empty;
/// assert(replayHeaderMacros(table, empty));
/// ---
bool replayHeaderMacros(ref MacroTable table, ref const creek.components.source.HeaderMacros macros) {
	foreach (ref item; fp.dynarray.slice(macros.entries)) {
		const copy = creek.components.source.cloneMacro(item);
		if (copy.isNull) return false;
		auto owned = cast(creek.components.source.MacroDefinition) copy.get;
		if (!applyDefinition(table, owned)) return false;
	}
	return true;
}

/// Returns true if `name` is currently defined in `table` (without recording a query).
///
/// Params:
///   table = Macro table to query.
///   name = Macro name to test.
///
/// Returns: True when `name` is active in `table`.
///
/// Examples:
/// ---
/// MacroTable table;
/// scope(exit) free(table);
/// assert(!isDefined(table, "MISSING"));
/// ---
bool isDefined(ref const MacroTable table, const(char)[] name) {
	return findIndex(table, name) != fp.pointer.notFound;
}

/// Marks `name` as locally owned by the current candidate header so querying it does not record an external macro dependency.
///
/// Params:
///   table = Macro table tracking external queries.
///   name = Include-guard or local macro identifier.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// MacroTable table;
/// scope(exit) free(table);
/// table.tracking = QueryTracking.recordExternal;
/// assert(markLocalMacro(table, "_MY_GUARD_H"));
/// assert(!queryDefined(table, "_MY_GUARD_H"));
/// ---
bool markLocalMacro(ref MacroTable table, const(char)[] name) {
	if (name.length == 0) return true;
	return recordLocalName(table, name);
}

/// Queries whether `name` is defined in `table`, recording an external macro query when tracking is enabled.
///
/// Params:
///   table = Macro table to query.
///   name = Macro identifier inspected by `#ifdef`, `defined`, or expansion.
///
/// Returns: True when `name` is defined in `table`.
///
/// Examples:
/// ---
/// MacroTable table;
/// scope(exit) free(table);
/// assert(defineObject(table, "FLAG", "1"));
/// assert(queryDefined(table, "FLAG"));
/// ---
bool queryDefined(ref MacroTable table, const(char)[] name) {
	immutable index = findIndex(table, name);
	if (table.tracking == QueryTracking.recordExternal)
		cast(void) recordExternalQuery(table, name, index);
	return index != fp.pointer.notFound;
}

/// Returns a borrowed pointer to `name`'s active definition (recording an external query when tracking), or null.
///
/// Params:
///   table = Macro table to query.
///   name = Macro identifier to find.
///
/// Returns: Borrowed `const(MacroDefinition)*`, or null when undefined.
///
/// Examples:
/// ---
/// MacroTable table;
/// scope(exit) free(table);
/// assert(queryLookup(table, "NONE") is null);
/// ---
const(creek.components.source.MacroDefinition)* queryLookup(ref MacroTable table, const(char)[] name) {
	immutable index = findIndex(table, name);
	if (table.tracking == QueryTracking.recordExternal)
		cast(void) recordExternalQuery(table, name, index);
	if (index == fp.pointer.notFound) return null;
	return &fp.dynarray.slice(table.definitions)[index];
}

/// Returns true if every external macro snapshot in `queried` still matches its current state in `table`.
///
/// Params:
///   table = Caller's active macro table.
///   queried = External macro snapshots captured when a header module was promoted.
///
/// Returns: True when `table` matches every entry in `queried`.
///
/// Examples:
/// ---
/// static import creek.components.source;
/// MacroTable table;
/// scope(exit) free(table);
/// creek.components.source.QueriedMacro[1] empty;
/// assert(matchesQueriedMacros(table, empty[0 .. 0]));
/// ---
bool matchesQueriedMacros(ref const MacroTable table, const(creek.components.source.QueriedMacro)[] queried) {
	foreach (ref item; queried) {
		immutable index = findIndex(table, fp.string.slice(item.name));
		if (item.presence == creek.components.source.MacroPresence.undefined) {
			if (index != fp.pointer.notFound) return false;
		} else {
			if (index == fp.pointer.notFound) return false;
			if (fp.string.slice(table.definitions[index].body) != fp.string.slice(item.body))
				return false;
		}
	}
	return true;
}

/// Validates structural invariants of `table`.
///
/// Params:
///   table = Macro table to validate.
///
/// Returns: True when every stored definition has a non-empty name.
///
/// Examples:
/// ---
/// MacroTable table;
/// assert(validateInvariants(table));
/// ---
bool validateInvariants(ref const MacroTable table) {
	foreach (ref item; fp.dynarray.slice(table.definitions))
		if (fp.string.size(item.name) == 0) return false;
	return true;
}


// --- macro expansion ---------------------------------------------------------

// bounded: `maxMacroExpansionDepth`, recursive macro rescanning
/// Expands all active object-like and function-like macros in `input` into `output`.
/// Respects string/char literals, blue-paint hide sets, `#` stringification, `##` token pasting, `__VA_ARGS__`, and C23 `__VA_OPT__`.
///
/// Params:
///   table = Active macro table.
///   input = Input text slice to expand.
///   output = Output buffer receiving expanded UTF-8 text.
///   depth = Current recursive expansion depth (caller starts at `0`).
///
/// Returns: True on success, or false on allocation refusal or exceeding `maxExpansionBytes`.
///
/// Examples:
/// ---
/// static import fp.string;
/// MacroTable table;
/// scope(exit) free(table);
/// assert(defineObject(table, "X", "10"));
/// fp.string.String expanded;
/// scope(exit) fp.string.free(expanded);
/// assert(expandText(table, "X + 5", expanded));
/// assert(fp.string.slice(expanded) == "10 + 5");
/// ---
bool expandText(ref MacroTable table, const(char)[] input, ref fp.string.String output, size_t depth = 0) {
	const(char)[][1] emptyHidden;
	return expandWithHidden(table, input, output, emptyHidden[0 .. 0], depth);
}

/// Returns true if `character` can start a C identifier.
///
/// Params:
///   character = ASCII byte to inspect.
///
/// Returns: True for `[A-Za-z_]` or non-ASCII UTF-8 lead bytes.
///
/// Examples:
/// ---
/// assert(isIdentStart('_'));
/// assert(!isIdentStart('5'));
/// ---
bool isIdentStart(char character) {
	return fp.string.ascii.isLetter(character) || character == '_' || cast(ubyte) character >= 0x80;
}

/// Returns true if `character` can continue a C identifier.
///
/// Params:
///   character = ASCII byte to inspect.
///
/// Returns: True for `[A-Za-z0-9_]` or non-ASCII UTF-8 bytes.
///
/// Examples:
/// ---
/// assert(isIdentContinue('9'));
/// assert(!isIdentContinue('+'));
/// ---
bool isIdentContinue(char character) {
	return isIdentStart(character) || fp.string.ascii.isDigit(character);
}


// --- helpers -----------------------------------------------------------------

private size_t findIndex(ref const MacroTable table, const(char)[] name) {
	foreach (index, ref item; fp.dynarray.slice(table.definitions))
		if (fp.string.slice(item.name) == name) return index;
	return fp.pointer.notFound;
}

private bool isLocallyDefined(ref const MacroTable table, const(char)[] name) {
	foreach (ref item; fp.dynarray.slice(table.localDefinedNames))
		if (fp.string.slice(item) == name) return true;
	return false;
}

private bool recordLocalName(ref MacroTable table, const(char)[] name) {
	if (isLocallyDefined(table, name)) return true;
	const copy = fp.string.clone(name);
	if (copy.isNull) return false;
	if (!fp.dynarray.pushBack(table.localDefinedNames, cast(fp.string.String) copy.get)) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
		return false;
	}
	return true;
}

private bool recordDelta(ref MacroTable table, ref const creek.components.source.MacroDefinition entry) {
	const nameSlice = fp.string.slice(entry.name);
	const cloned = creek.components.source.cloneMacro(entry);
	if (cloned.isNull) return false;
	auto owned = cast(creek.components.source.MacroDefinition) cloned.get;
	foreach (ref existing; fp.dynarray.slice(table.exportedDelta)) {
		if (fp.string.slice(existing.name) == nameSlice) {
			creek.components.source.free(existing);
			existing = owned;
			return true;
		}
	}
	if (!fp.dynarray.pushBack(table.exportedDelta, owned)) {
		creek.components.source.free(owned);
		return false;
	}
	return true;
}

private bool recordExternalQuery(ref MacroTable table, const(char)[] name, size_t index) {
	if (isLocallyDefined(table, name)) return true;
	foreach (ref item; fp.dynarray.slice(table.queriedExternal))
		if (fp.string.slice(item.name) == name) return true;
	creek.components.source.QueriedMacro snapshot;
	const nameCopy = fp.string.clone(name);
	if (nameCopy.isNull) return false;
	snapshot.name = cast(fp.string.String) nameCopy.get;
	if (index == fp.pointer.notFound) {
		snapshot.presence = creek.components.source.MacroPresence.undefined;
	} else {
		snapshot.presence = creek.components.source.MacroPresence.defined;
		const bodyCopy = fp.string.clone(fp.string.slice(table.definitions[index].body));
		if (bodyCopy.isNull) {
			creek.components.source.free(snapshot);
			return false;
		}
		snapshot.body = cast(fp.string.String) bodyCopy.get;
	}
	if (!fp.dynarray.pushBack(table.queriedExternal, snapshot)) {
		creek.components.source.free(snapshot);
		return false;
	}
	return true;
}

private bool isHidden(const(char[])[] hidden, const(char)[] name) @safe {
	foreach (item; hidden)
		if (item == name) return true;
	return false;
}

private size_t scanQuoted(const(char)[] input, size_t start) @safe {
	immutable quote = input[start];
	size_t cursor = start + 1;
	while (cursor < input.length) {
		if (input[cursor] == '\\' && cursor + 1 < input.length) {
			cursor += 2;
			continue;
		}
		if (input[cursor] == quote) return cursor + 1;
		++cursor;
	}
	return cursor;
}

private size_t scanNumberToken(const(char)[] input, size_t start) {
	size_t cursor = start;
	while (cursor < input.length) {
		immutable byteChar = input[cursor];
		if ((byteChar == 'e' || byteChar == 'E' || byteChar == 'p' || byteChar == 'P')
			&& cursor + 1 < input.length && (input[cursor + 1] == '+' || input[cursor + 1] == '-')) {
			cursor += 2;
			continue;
		}
		if (isIdentContinue(byteChar) || byteChar == '.' || byteChar == '\'') {
			++cursor;
			continue;
		}
		break;
	}
	return cursor;
}

// bounded: `maxMacroExpansionDepth`, recursive macro rescanning
private bool expandWithHidden(ref MacroTable table, const(char)[] input, ref fp.string.String output, const(char[])[] hidden, size_t depth) {
	if (depth >= maxMacroExpansionDepth)
		return fp.string.concatenate(output, input);

	size_t cursor = 0;
	while (cursor < input.length) {
		if (fp.string.size(output) > maxExpansionBytes) return false;
		immutable byteChar = input[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			immutable end = scanQuoted(input, cursor);
			if (!fp.string.concatenate(output, input[cursor .. end])) return false;
			cursor = end;
			continue;
		}
		if (fp.string.ascii.isDigit(byteChar)) {
			immutable end = scanNumberToken(input, cursor);
			if (!fp.string.concatenate(output, input[cursor .. end])) return false;
			cursor = end;
			continue;
		}
		if (!isIdentStart(byteChar)) {
			if (!appendByte(output, byteChar)) return false;
			++cursor;
			continue;
		}
		immutable identStart = cursor;
		while (cursor < input.length && isIdentContinue(input[cursor])) ++cursor;
		const ident = input[identStart .. cursor];
		if (isHidden(hidden, ident)) {
			if (!fp.string.concatenate(output, ident)) return false;
			continue;
		}
		const found = queryLookup(table, ident);
		if (found is null) {
			if (!fp.string.concatenate(output, ident)) return false;
			continue;
		}
		if (found.kind == creek.components.source.MacroKind.objectLike) {
			if (!expandObjectMacro(table, found, output, hidden, depth)) return false;
			continue;
		}
		if (!tryExpandFunctionMacro(table, found, ident, input, cursor, output, hidden, depth)) return false;
	}
	return true;
}

// bounded: `maxMacroExpansionDepth`, object macro expansion
private bool expandObjectMacro(ref MacroTable table, const(creek.components.source.MacroDefinition)* macroDef, ref fp.string.String output, const(char[])[] hidden, size_t depth) {
	fp.string.String pasted;
	scope(exit) fp.string.free(pasted);
	if (!applyTokenPaste(fp.string.slice(macroDef.body), pasted)) return false;

	fp.dynarray.DynamicArray!(const(char)[]) nextHidden;
	scope(exit) fp.dynarray.free(nextHidden);
	foreach (item; hidden)
		if (!fp.dynarray.pushBack(nextHidden, item)) return false;
	if (!fp.dynarray.pushBack(nextHidden, fp.string.slice(macroDef.name))) return false;
	return expandWithHidden(table, fp.string.slice(pasted), output, fp.dynarray.slice(nextHidden), depth + 1);
}

// bounded: `maxMacroExpansionDepth`, function-like macro expansion
private bool tryExpandFunctionMacro(ref MacroTable table, const(creek.components.source.MacroDefinition)* macroDef, const(char)[] ident, const(char)[] input, ref size_t cursor, ref fp.string.String output, const(char[])[] hidden, size_t depth) {
	size_t probe = cursor;
	while (probe < input.length && (input[probe] == ' ' || input[probe] == '\t' || input[probe] == '\n' || input[probe] == '\r'))
		++probe;
	if (probe >= input.length || input[probe] != '(')
		return fp.string.concatenate(output, ident);

	fp.dynarray.DynamicArray!(const(char)[]) rawArgs;
	scope(exit) fp.dynarray.free(rawArgs);
	size_t closeCursor = probe + 1;
	if (!parseMacroCallArguments(input, closeCursor, rawArgs))
		return fp.string.concatenate(output, ident);

	cursor = closeCursor;
	fp.string.String substituted;
	scope(exit) fp.string.free(substituted);
	if (!substituteMacroBody(table, macroDef, fp.dynarray.slice(rawArgs), substituted, hidden, depth))
		return false;

	fp.dynarray.DynamicArray!(const(char)[]) nextHidden;
	scope(exit) fp.dynarray.free(nextHidden);
	foreach (item; hidden)
		if (!fp.dynarray.pushBack(nextHidden, item)) return false;
	if (!fp.dynarray.pushBack(nextHidden, fp.string.slice(macroDef.name))) return false;
	return expandWithHidden(table, fp.string.slice(substituted), output, fp.dynarray.slice(nextHidden), depth + 1);
}

private bool parseMacroCallArguments(const(char)[] input, ref size_t cursor, ref fp.dynarray.DynamicArray!(const(char)[]) args) {
	size_t depth = 1;
	size_t argStart = cursor;
	while (cursor < input.length) {
		immutable byteChar = input[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			cursor = scanQuoted(input, cursor);
			continue;
		}
		if (byteChar == '(') {
			++depth;
			++cursor;
			continue;
		}
		if (byteChar == ')') {
			--depth;
			if (depth == 0) {
				const trimmed = trimAscii(input[argStart .. cursor]);
				if (fp.dynarray.size(args) > 0 || trimmed.length > 0) {
					if (!fp.dynarray.pushBack(args, trimmed)) return false;
				}
				++cursor;
				return true;
			}
			++cursor;
			continue;
		}
		if (byteChar == ',' && depth == 1) {
			if (!fp.dynarray.pushBack(args, trimAscii(input[argStart .. cursor]))) return false;
			++cursor;
			argStart = cursor;
			continue;
		}
		++cursor;
	}
	return false;
}

private const(char)[] trimAscii(const(char)[] text) @safe {
	size_t start = 0;
	while (start < text.length && (text[start] == ' ' || text[start] == '\t' || text[start] == '\r' || text[start] == '\n'))
		++start;
	size_t end = text.length;
	while (end > start && (text[end - 1] == ' ' || text[end - 1] == '\t' || text[end - 1] == '\r' || text[end - 1] == '\n'))
		--end;
	return text[start .. end];
}

// bounded: `maxMacroExpansionDepth`, macro parameter prescanning
private bool substituteMacroBody(ref MacroTable table, const(creek.components.source.MacroDefinition)* macroDef, const(char[])[] rawArgs, ref fp.string.String output, const(char[])[] hidden, size_t depth) {
	immutable paramCount = fp.dynarray.size(macroDef.parameters);
	fp.string.String varArgsRaw;
	scope(exit) fp.string.free(varArgsRaw);
	if (macroDef.variadic == creek.components.source.MacroVariadic.variadic && rawArgs.length > paramCount) {
		foreach (index; paramCount .. rawArgs.length) {
			if (index > paramCount && !fp.string.concatenate(varArgsRaw, ", ")) return false;
			if (!fp.string.concatenate(varArgsRaw, rawArgs[index])) return false;
		}
	}

	fp.string.String stageOne;
	scope(exit) fp.string.free(stageOne);
	if (!substituteTokens(table, macroDef, rawArgs, fp.string.slice(varArgsRaw), stageOne, hidden, depth))
		return false;
	return applyTokenPaste(fp.string.slice(stageOne), output);
}

// bounded: `maxMacroExpansionDepth`, parameter substitution
private bool substituteTokens(ref MacroTable table, const(creek.components.source.MacroDefinition)* macroDef, const(char[])[] rawArgs, const(char)[] varArgsRaw, ref fp.string.String output, const(char[])[] hidden, size_t depth) {
	const bodyText = fp.string.slice(macroDef.body);
	size_t cursor = 0;
	while (cursor < bodyText.length) {
		immutable byteChar = bodyText[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			immutable end = scanQuoted(bodyText, cursor);
			if (!fp.string.concatenate(output, bodyText[cursor .. end])) return false;
			cursor = end;
			continue;
		}
		if (byteChar == '#' && cursor + 1 < bodyText.length && bodyText[cursor + 1] == '#') {
			if (!fp.string.concatenate(output, "##")) return false;
			cursor += 2;
			continue;
		}
		if (byteChar == '#') {
			if (tryStringifyParam(macroDef, rawArgs, varArgsRaw, bodyText, cursor, output)) continue;
		}
		if (!isIdentStart(byteChar)) {
			if (!appendByte(output, byteChar)) return false;
			++cursor;
			continue;
		}
		immutable identStart = cursor;
		while (cursor < bodyText.length && isIdentContinue(bodyText[cursor])) ++cursor;
		const ident = bodyText[identStart .. cursor];
		if (ident == "__VA_OPT__") {
			if (!handleVaOpt(bodyText, cursor, varArgsRaw, output)) return false;
			continue;
		}
		immutable adjacentPaste = isAdjacentToPaste(bodyText, identStart, cursor);
		if (ident == "__VA_ARGS__") {
			if (adjacentPaste) {
				if (!fp.string.concatenate(output, varArgsRaw)) return false;
			} else if (!expandWithHidden(table, varArgsRaw, output, hidden, depth + 1)) {
				return false;
			}
			continue;
		}
		immutable paramIndex = findParamIndex(macroDef, ident);
		if (paramIndex == fp.pointer.notFound) {
			if (!fp.string.concatenate(output, ident)) return false;
			continue;
		}
		const argSlice = paramIndex < rawArgs.length ? rawArgs[paramIndex] : "";
		if (adjacentPaste) {
			if (!fp.string.concatenate(output, argSlice)) return false;
		} else if (!expandWithHidden(table, argSlice, output, hidden, depth + 1)) {
			return false;
		}
	}
	return true;
}

private size_t findParamIndex(const(creek.components.source.MacroDefinition)* macroDef, const(char)[] ident) {
	foreach (index, ref parameter; fp.dynarray.slice(macroDef.parameters))
		if (fp.string.slice(parameter) == ident) return index;
	return fp.pointer.notFound;
}

private bool isAdjacentToPaste(const(char)[] text, size_t start, size_t end) @safe {
	size_t left = start;
	while (left > 0 && (text[left - 1] == ' ' || text[left - 1] == '\t')) --left;
	if (left >= 2 && text[left - 2] == '#' && text[left - 1] == '#') return true;
	size_t right = end;
	while (right < text.length && (text[right] == ' ' || text[right] == '\t')) ++right;
	return right + 1 < text.length && text[right] == '#' && text[right + 1] == '#';
}

private bool tryStringifyParam(const(creek.components.source.MacroDefinition)* macroDef, const(char[])[] rawArgs, const(char)[] varArgsRaw, const(char)[] bodyText, ref size_t cursor, ref fp.string.String output) {
	size_t probe = cursor + 1;
	while (probe < bodyText.length && (bodyText[probe] == ' ' || bodyText[probe] == '\t')) ++probe;
	if (probe >= bodyText.length || !isIdentStart(bodyText[probe])) return false;
	immutable nameStart = probe;
	while (probe < bodyText.length && isIdentContinue(bodyText[probe])) ++probe;
	const name = bodyText[nameStart .. probe];
	const(char)[] rawValue;
	if (name == "__VA_ARGS__") {
		rawValue = varArgsRaw;
	} else {
		immutable paramIndex = findParamIndex(macroDef, name);
		if (paramIndex == fp.pointer.notFound) return false;
		rawValue = paramIndex < rawArgs.length ? rawArgs[paramIndex] : "";
	}
	cursor = probe;
	if (!appendByte(output, '"')) return false;
	foreach (byteChar; rawValue) {
		if (byteChar == '"' || byteChar == '\\') {
			if (!appendByte(output, '\\')) return false;
		}
		if (!appendByte(output, byteChar)) return false;
	}
	return appendByte(output, '"');
}

private bool handleVaOpt(const(char)[] bodyText, ref size_t cursor, const(char)[] varArgsRaw, ref fp.string.String output) {
	size_t probe = cursor;
	while (probe < bodyText.length && (bodyText[probe] == ' ' || bodyText[probe] == '\t')) ++probe;
	if (probe >= bodyText.length || bodyText[probe] != '(')
		return fp.string.concatenate(output, "__VA_OPT__");
	size_t depth = 1;
	immutable contentStart = probe + 1;
	size_t scan = contentStart;
	while (scan < bodyText.length && depth > 0) {
		if (bodyText[scan] == '"' || bodyText[scan] == '\'') {
			scan = scanQuoted(bodyText, scan);
			continue;
		}
		if (bodyText[scan] == '(') ++depth;
		else if (bodyText[scan] == ')') --depth;
		if (depth > 0) ++scan;
	}
	if (depth != 0) return fp.string.concatenate(output, "__VA_OPT__");
	const inner = bodyText[contentStart .. scan];
	cursor = scan + 1;
	if (trimAscii(varArgsRaw).length > 0)
		return fp.string.concatenate(output, inner);
	return true;
}

private bool applyTokenPaste(const(char)[] text, ref fp.string.String output) {
	size_t cursor = 0;
	while (cursor < text.length) {
		immutable byteChar = text[cursor];
		if (byteChar == '"' || byteChar == '\'') {
			immutable end = scanQuoted(text, cursor);
			if (!fp.string.concatenate(output, text[cursor .. end])) return false;
			cursor = end;
			continue;
		}
		if (byteChar == '#' && cursor + 1 < text.length && text[cursor + 1] == '#') {
			trimTrailingHorizontalSpace(output);
			cursor += 2;
			while (cursor < text.length && (text[cursor] == ' ' || text[cursor] == '\t')) ++cursor;
			// GNU `, ## __VA_ARGS__` swallows a preceding comma when the right operand is empty.
			if ((cursor >= text.length || text[cursor] == ')') && fp.string.size(output) > 0 && fp.string.slice(output)[$ - 1] == ',')
				cast(void) dropLastByte(output);
			continue;
		}
		if (!appendByte(output, byteChar)) return false;
		++cursor;
	}
	return true;
}

private bool appendByte(ref fp.string.String text, char byteChar) {
	immutable char[1] single = [byteChar];
	return fp.string.concatenate(text, single[]);
}

private bool dropLastByte(ref fp.string.String text) {
	immutable size = fp.string.size(text);
	if (size == 0) return true;
	return fp.string.replaceRange(text, size - 1, 1, "");
}

private void trimTrailingHorizontalSpace(ref fp.string.String text) {
	while (fp.string.size(text) > 0) {
		immutable tail = fp.string.slice(text)[$ - 1];
		if (tail == ' ' || tail == '\t') cast(void) dropLastByte(text);
		else break;
	}
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Object macros, function macros, `#` stringification, `##` pasting, `__VA_ARGS__`, `__VA_OPT__`, and hide sets expand cleanly.
	MacroTable table;
	scope(exit) free(table);
	assert(defineObject(table, "SELF", "SELF"), "self-referential macro defined");
	assert(defineObject(table, "NUM", "7"), "object macro defined");

	creek.components.source.MacroDefinition addMacro;
	addMacro.name = fp.string.clone("ADD").get;
	addMacro.body = fp.string.clone("((a) + (b))").get;
	addMacro.kind = creek.components.source.MacroKind.functionLike;
	assert(fp.dynarray.pushBack(addMacro.parameters, fp.string.clone("a").get), "param a");
	assert(fp.dynarray.pushBack(addMacro.parameters, fp.string.clone("b").get), "param b");
	assert(applyDefinition(table, addMacro), "ADD macro applied");

	creek.components.source.MacroDefinition glueMacro;
	glueMacro.name = fp.string.clone("GLUE").get;
	glueMacro.body = fp.string.clone("a ## b").get;
	glueMacro.kind = creek.components.source.MacroKind.functionLike;
	assert(fp.dynarray.pushBack(glueMacro.parameters, fp.string.clone("a").get), "param a");
	assert(fp.dynarray.pushBack(glueMacro.parameters, fp.string.clone("b").get), "param b");
	assert(applyDefinition(table, glueMacro), "GLUE macro applied");

	creek.components.source.MacroDefinition optMacro;
	optMacro.name = fp.string.clone("LOG").get;
	optMacro.body = fp.string.clone("printf(fmt __VA_OPT__(,) __VA_ARGS__)").get;
	optMacro.kind = creek.components.source.MacroKind.functionLike;
	optMacro.variadic = creek.components.source.MacroVariadic.variadic;
	assert(fp.dynarray.pushBack(optMacro.parameters, fp.string.clone("fmt").get), "param fmt");
	assert(applyDefinition(table, optMacro), "LOG macro applied");

	fp.string.String out1, out2, out3, out4;
	scope(exit) {
		fp.string.free(out1);
		fp.string.free(out2);
		fp.string.free(out3);
		fp.string.free(out4);
	}
	assert(expandText(table, "SELF + ADD(NUM, 3)", out1), "expands hide-set and nested function macro");
	assert(fp.string.slice(out1) == "SELF + ((7) + (3))", "hide set prevents self recursion");
	assert(expandText(table, "GLUE(foo_, 42)", out2), "expands token paste");
	assert(fp.string.slice(out2) == "foo_42", "token paste joins tokens cleanly");
	assert(expandText(table, "LOG(\"hi\")", out3), "expands empty __VA_OPT__");
	assert(fp.string.slice(out3) == "printf(\"hi\"  )", "empty __VA_OPT__ omits comma");
	assert(expandText(table, "LOG(\"%d\", 1)", out4), "expands non-empty __VA_OPT__");
	assert(fp.string.slice(out4) == "printf(\"%d\" , 1)", "non-empty __VA_OPT__ emits comma");
}
