/// Top-level compiler driver types and source dialect selection for Creek.
module creek.driver;

static import fp.string;

@nogc nothrow:

/// Selects which language dialect applies to a translation unit.
enum Dialect : ubyte {
	/// ISO/IEC 9899:2024 (strict C23); Creek extensions require underscore aliases or explicit opt-in.
	strictC23,
	/// Full Creek superset (C23 plus expression `if`/loops, `defer`, `comptime`, namespaces, and DOIR interop).
	creek,
}

/// Determines the default language dialect for a source file path from its extension.
///
/// Params:
///     path = File path to inspect (case-sensitive extension match).
///
/// Returns:
///     `Dialect.creek` for `.ck` and `.hk` files, and `Dialect.strictC23` for `.c`, `.h`, or any other extension.
///
/// Examples:
/// ---
/// assert(dialectForPath("main.ck") == Dialect.creek);
/// assert(dialectForPath("types.hk") == Dialect.creek);
/// assert(dialectForPath("legacy.c") == Dialect.strictC23);
/// assert(dialectForPath("stdio.h") == Dialect.strictC23);
/// ---
Dialect dialectForPath(const(char)[] path) @safe {
	if (fp.string.endsWith(path, ".ck")) return Dialect.creek;
	if (fp.string.endsWith(path, ".hk")) return Dialect.creek;
	return Dialect.strictC23;
}

@safe unittest {
	// Creek source and header extensions enable Creek extensions by default.
	assert(dialectForPath("app.ck") == Dialect.creek, ".ck selects Creek dialect");
	assert(dialectForPath("dir/defs.hk") == Dialect.creek, ".hk selects Creek dialect");
	assert(dialectForPath("plain.c") == Dialect.strictC23, ".c selects strict C23 dialect");
	assert(dialectForPath("plain.h") == Dialect.strictC23, ".h selects strict C23 dialect");
	assert(dialectForPath("noext") == Dialect.strictC23, "unknown extension defaults to strict C23");
	assert(dialectForPath("") == Dialect.strictC23, "empty path defaults to strict C23");
}
