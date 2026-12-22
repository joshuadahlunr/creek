/// The `creek` executable: a C23 superset compiler frontend built in-process on DOIR.
///
///     creek [options] file.c
///       -o <path>               write output to <path> (default: a.out, <stem>.o for -c, or stdout for -E/--emit-doir)
///       -g                      emit DWARF v4 debug info (`.debug_info`, `.debug_line`, `.debug_abbrev`, `.debug_str`)
///       -c                      emit a relocatable ELF .o object file
///       -shared                 emit a shared ELF .so library
///       -E                      run Phases 1-4 preprocessing only
///       --syntax                preprocess and check C23/Creek syntax via libparse
///       --emit-doir             emit formatted DOIR IR produced in the shared ECRS store
///       -I <dir> | -I<dir>      add an include search directory
///       -isystem <dir>          add a system include search directory
///       -include <file>         force-include a file before each translation unit
///       -D <macro> | -D<macro>  predefine a macro (NAME or NAME=VALUE)
///       -U <name> | -U<name>    undefine a predefined macro
///       -L <dir> | -L<dir>      add a library search directory
///       -l <lib> | -l<lib>      link an extra dynamic library
///       -Wl,<flags>             pass linker flags when linking external objects or archives
///       -M / -MD / -MF / -MT / -MP emit Make dependency rules
///       -ffreestanding          compile without hosted `libc.so.6` assumptions
///       -pthread                define `_REENTRANT` and link `pthread`
///       -Wall / -Werror / -Wsuggest-const configure compiler warnings
///       @<rspfile>              expand additional command-line arguments from a response file
///       --std=c23 | --std=creek override the language dialect
///       --doir-prelude <dir>    path to DOIR's builtin.doir / std/ directory
///       --no-header-modules     disable opportunistic header-to-DOIR-module promotion
///       --help | -h             print this usage summary
module main;

static import creek.driver;
static import doir.core.comptime;
static import fp.dynarray;
static import fp.io;
static import fp.string;
static import fp.string.numbers;

@nogc nothrow:

private enum size_t maxRspDepth = 8;

private enum usageText =
	"Usage: creek [test] [options] <file...>\n"
	~ "Options:\n"
	~ "  test                    Compile and run `unittest` / `constexpr unittest` blocks in-process\n"
	~ "  -o <path>               Output file path (default: a.out, <stem>.o for -c, stdout for -E/--emit-doir)\n"
	~ "  -g                      Emit DWARF v4 debug info\n"
	~ "  -c                      Emit relocatable ELF object file (.o)\n"
	~ "  -shared                 Emit dynamic shared library (.so)\n"
	~ "  -E                      Preprocess only\n"
	~ "  --syntax                Check syntax only\n"
	~ "  --emit-doir             Emit generated DOIR IR\n"
	~ "  --emit-doir-module      Emit standalone importable DOIR module\n"
	~ "  -I <dir>                Add include search directory\n"
	~ "  -isystem <dir>          Add system include search directory\n"
	~ "  -include <file>         Force-include header before each source file\n"
	~ "  -D <name[=val]>         Predefine macro\n"
	~ "  -U <name>               Undefine macro\n"
	~ "  -L <dir>                Add library search directory\n"
	~ "  -l <lib>                Link additional dynamic library\n"
	~ "  -Wl,<flags>             Pass linker flags through host linker\n"
	~ "  -M, -MD, -MF, -MT, -MP  Generate Make dependency files\n"
	~ "  -ffreestanding          Compile in freestanding mode (`__STDC_HOSTED__=0`, no default libc)\n"
	~ "  -pthread                Define `_REENTRANT` and link `pthread`\n"
	~ "  -Wall, -Werror, -Wsuggest-const  Configure compiler warnings\n"
	~ "  @<file>                 Read additional options from response file\n"
	~ "  --std=c23|--std=creek   Select language dialect (default inferred from extension)\n"
	~ "  --target=<name>         Select DOIR target (x86_linux, x86_32_linux, c11, mizu, x86_freestanding)\n"
	~ "  --doir-prelude <dir>    Directory containing DOIR's builtin.doir and std/\n"
	~ "  --module-root <dir>     Optional DOIR .bin.doir module and header cache directory\n"
	~ "  --constexpr-host=<mode> Select DOIR constexpr/comptime host: auto, jit, or mizu\n"
	~ "  --comptime-timeout <s>  Seconds one comptime evaluation may run (default: guessed from program size)\n"
	~ "  --no-header-modules     Disable opportunistic header-to-DOIR-module promotion\n"
	~ "  --header-stats          Print header module cache statistics to stderr\n"
	~ "  -h, --help              Show this help text\n";

private struct CliArguments {
	fp.dynarray.DynamicArray!(fp.string.String) rspStorage;
	fp.dynarray.DynamicArray!(const(char)[]) inputPaths;
	fp.dynarray.DynamicArray!(const(char)[]) linkObjects;
	const(char)[] outputPath;
	const(char)[] doirPreludeDir;
	const(char)[] doirModuleRoot;
	const(char)[] depFilePath;
	const(char)[] depTarget;
	const(char)[] targetName;
	fp.dynarray.DynamicArray!(const(char)[]) includeDirs;
	fp.dynarray.DynamicArray!(const(char)[]) systemIncludeDirs;
	fp.dynarray.DynamicArray!(const(char)[]) forceIncludes;
	fp.dynarray.DynamicArray!(const(char)[]) defines;
	fp.dynarray.DynamicArray!(const(char)[]) undefines;
	fp.dynarray.DynamicArray!(const(char)[]) libraries;
	fp.dynarray.DynamicArray!(const(char)[]) libraryDirs;
	fp.dynarray.DynamicArray!(const(char)[]) linkerFlags;
	creek.driver.ActionKind action = creek.driver.ActionKind.compileExecutable;
	creek.driver.Dialect dialect = creek.driver.Dialect.strictC23;
	creek.driver.HeaderModulePolicy headerModules = creek.driver.HeaderModulePolicy.enabled;
	doir.core.comptime.ComptimeHost comptimeHost = doir.core.comptime.ComptimeHost.auto_;
	double comptimeTimeout = 0;
	creek.driver.WarningFlags warnings;
	bool explicitDialect = false;
	bool emitDeps = false;
	bool depsOnly = false;
	bool depPhony = false;
	bool freestanding = false;
	bool pthread = false;
	bool debugInfo = false;
	bool headerStats = false;
	bool showHelp = false;
}

/// Runs the `creek` CLI compiler driver.
///
/// Params:
///     argc = Number of command-line arguments.
///     argv = Null-terminated command-line argument strings.
///
/// Returns:
///     Zero on success or `--help`, or one on argument or compilation failure.
extern(C) int main(int argc, const(char)** argv) {
	if (argc <= 1) {
		cast(void) fp.io.print(fp.io.Console.error, usageText);
		return 1;
	}
	CliArguments parsed;
	scope(exit) freeCliArguments(parsed);
	if (!parseCliArguments(argc, argv, parsed))
		return 1;
	if (parsed.showHelp) {
		cast(void) fp.io.print(usageText);
		return 0;
	}
	if (fp.dynarray.size(parsed.inputPaths) == 0 && fp.dynarray.size(parsed.linkObjects) == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "creek: missing input file\n");
		return 1;
	}
	return runCompilation(fp.string.slice(argv[0]), parsed);
}

private void freeCliArguments(ref CliArguments parsed) {
	fp.dynarray.free(parsed.inputPaths);
	fp.dynarray.free(parsed.linkObjects);
	fp.dynarray.free(parsed.includeDirs);
	fp.dynarray.free(parsed.systemIncludeDirs);
	fp.dynarray.free(parsed.forceIncludes);
	fp.dynarray.free(parsed.defines);
	fp.dynarray.free(parsed.undefines);
	fp.dynarray.free(parsed.libraries);
	fp.dynarray.free(parsed.libraryDirs);
	fp.dynarray.free(parsed.linkerFlags);
	foreach (ref owned; fp.dynarray.slice(parsed.rspStorage))
		fp.string.free(owned);
	fp.dynarray.free(parsed.rspStorage);
}

private bool parseCliArguments(int argc, const(char)** argv, ref CliArguments parsed) {
	fp.dynarray.DynamicArray!(const(char)[]) rawTokens;
	scope(exit) fp.dynarray.free(rawTokens);
	for (int i = 1; i < argc; ++i)
		if (!fp.dynarray.pushBack(rawTokens, fp.string.slice(argv[i]))) return false;
	fp.dynarray.DynamicArray!(const(char)[]) tokens;
	scope(exit) fp.dynarray.free(tokens);
	if (!expandResponseFiles(fp.dynarray.slice(rawTokens), 0, tokens, parsed.rspStorage))
		return false;

	const slice = fp.dynarray.slice(tokens);
	size_t startIndex = 0;
	if (slice.length > 0 && slice[0] == "test") {
		parsed.action = creek.driver.ActionKind.runTests;
		startIndex = 1;
	}
	for (size_t index = startIndex; index < slice.length; ++index) {
		const token = slice[index];
		if (token == "-h" || token == "--help") {
			parsed.showHelp = true;
			return true;
		}
		if (handleSimpleFlag(token, parsed)) continue;
		if (handleWarningFlag(token, parsed.warnings)) continue;
		if (token == "--comptime-timeout" || fp.string.startsWith(token, "--comptime-timeout=")) {
			if (parseComptimeTimeout(token, slice, index, parsed.comptimeTimeout)) continue;
			cast(void) fp.io.print(fp.io.Console.error, "creek: --comptime-timeout needs a number of seconds above zero, as in --comptime-timeout 2.5\n");
			return false;
		}
		if (handleValueFlag(token, slice, index, parsed)) continue;
		if (token.length > 0 && token[0] == '-') {
			cast(void) fp.io.print(fp.io.Console.error, "creek: unknown option `", token, "`\n");
			return false;
		}
		if (!recordInputPath(token, parsed)) {
			cast(void) fp.io.print(fp.io.Console.error, "creek: out of memory recording input file\n");
			return false;
		}
	}
	return true;
}

// bounded: `maxRspDepth`, response file nesting depth
private bool expandResponseFiles(const(char[])[] inputs, size_t depth, ref fp.dynarray.DynamicArray!(const(char)[]) output, ref fp.dynarray.DynamicArray!(fp.string.String) storage) {
	if (depth > maxRspDepth) {
		cast(void) fp.io.print(fp.io.Console.error, "creek: response file nesting limit exceeded\n");
		return false;
	}
	foreach (token; inputs) {
		if (token.length <= 1 || token[0] != '@') {
			if (!fp.dynarray.pushBack(output, token)) return false;
			continue;
		}
		const rspPath = token[1 .. $];
		const loaded = fp.io.readFile(rspPath);
		if (loaded.isNull) {
			cast(void) fp.io.print(fp.io.Console.error, "creek: cannot read response file `", rspPath, "`\n");
			return false;
		}
		auto text = cast(fp.string.String) loaded.get;
		scope(exit) fp.string.free(text);
		fp.dynarray.DynamicArray!(const(char)[]) nested;
		scope(exit) fp.dynarray.free(nested);
		if (!tokenizeResponseText(fp.string.slice(text), nested, storage))
			return false;
		if (!expandResponseFiles(fp.dynarray.slice(nested), depth + 1, output, storage))
			return false;
	}
	return true;
}

private bool tokenizeResponseText(const(char)[] text, ref fp.dynarray.DynamicArray!(const(char)[]) tokens, ref fp.dynarray.DynamicArray!(fp.string.String) storage) {
	size_t pos = 0;
	while (pos < text.length) {
		while (pos < text.length && isRspSpace(text[pos])) ++pos;
		if (pos >= text.length) break;
		fp.string.String current;
		bool closed = true;
		while (pos < text.length && !isRspSpace(text[pos])) {
			immutable character = text[pos++];
			if (character == '"' || character == '\'') {
				closed = false;
				while (pos < text.length) {
					immutable inner = text[pos++];
					if (inner == '\\' && character == '"' && pos < text.length) {
						if (!fp.string.append(current, text[pos .. pos + 1])) { fp.string.free(current); return false; }
						++pos;
						continue;
					}
					if (inner == character) { closed = true; break; }
					if (!fp.string.append(current, text[pos - 1 .. pos])) { fp.string.free(current); return false; }
				}
			} else if (character == '\\' && pos < text.length) {
				if (!fp.string.append(current, text[pos .. pos + 1])) { fp.string.free(current); return false; }
				++pos;
			} else {
				if (!fp.string.append(current, text[pos - 1 .. pos])) { fp.string.free(current); return false; }
			}
		}
		cast(void) closed;
		if (!fp.dynarray.pushBack(storage, current)) { fp.string.free(current); return false; }
		const storedSlice = fp.string.slice(storage[fp.dynarray.size(storage) - 1]);
		if (!fp.dynarray.pushBack(tokens, storedSlice)) return false;
	}
	return true;
}

private bool isRspSpace(char character) @safe {
	return character == ' ' || character == '\t' || character == '\r' || character == '\n';
}

private bool recordInputPath(const(char)[] token, ref CliArguments parsed) {
	if (fp.string.endsWith(token, ".o") || fp.string.endsWith(token, ".a")
		|| fp.string.endsWith(token, ".so") || fp.string.contains(token, ".so."))
		return fp.dynarray.pushBack(parsed.linkObjects, token);
	return fp.dynarray.pushBack(parsed.inputPaths, token);
}

private bool handleSimpleFlag(const(char)[] token, ref CliArguments parsed) {
	if (token == "-c") { parsed.action = creek.driver.ActionKind.compileObject; return true; }
	if (token == "-shared") { parsed.action = creek.driver.ActionKind.compileShared; return true; }
	if (token == "-E") { parsed.action = creek.driver.ActionKind.preprocessOnly; return true; }
	if (token == "--syntax") { parsed.action = creek.driver.ActionKind.checkSyntax; return true; }
	if (token == "--emit-doir") { parsed.action = creek.driver.ActionKind.emitDoir; return true; }
	if (token == "--emit-doir-module") { parsed.action = creek.driver.ActionKind.emitDoirModule; return true; }
	if (token == "--no-header-modules") { parsed.headerModules = creek.driver.HeaderModulePolicy.disabled; return true; }
	if (token == "--header-stats") { parsed.headerStats = true; return true; }
	if (token == "-ffreestanding") { parsed.freestanding = true; return true; }
	if (token == "-pthread") { parsed.pthread = true; return true; }
	if (token == "-g0") { parsed.debugInfo = false; return true; }
	if (token == "-g" || token == "-g1" || token == "-g2" || token == "-g3"
		|| fp.string.startsWith(token, "-ggdb") || fp.string.startsWith(token, "-gdwarf")) {
		parsed.debugInfo = true;
		return true;
	}
	if (token == "-M") { parsed.emitDeps = true; parsed.depsOnly = true; return true; }
	if (token == "-MD" || token == "-MMD") { parsed.emitDeps = true; return true; }
	if (token == "-MP") { parsed.depPhony = true; return true; }
	if (token == "--std=creek" || token == "-std=creek") {
		parsed.dialect = creek.driver.Dialect.creek;
		parsed.explicitDialect = true;
		return true;
	}
	if (isCStandardFlag(token)) {
		parsed.dialect = creek.driver.Dialect.strictC23;
		parsed.explicitDialect = true;
		return true;
	}
	return isIgnoredDriverFlag(token);
}

private bool isCStandardFlag(const(char)[] token) @safe {
	return token == "--std=c23" || token == "-std=c23" || token == "-std=c2x"
		|| token == "-std=c17" || token == "-std=c18" || token == "-std=c11" || token == "-std=c99"
		|| token == "-std=gnu23" || token == "-std=gnu17" || token == "-std=gnu11" || token == "-std=gnu99";
}

private bool isIgnoredDriverFlag(const(char)[] token) @safe {
	if (token == "-fPIC" || token == "-fpic" || token == "-fPIE" || token == "-fpie"
		|| token == "-fno-pic" || token == "-fno-pie" || token == "-fno-strict-aliasing"
		|| token == "-fstrict-aliasing" || token == "-fwrapv" || token == "-fno-omit-frame-pointer"
		|| token == "-pipe" || token == "-pedantic")
		return true;
	if (fp.string.startsWith(token, "-O") || fp.string.startsWith(token, "-g"))
		return true;
	return false;
}

private bool handleWarningFlag(const(char)[] token, ref creek.driver.WarningFlags flags) @safe {
	if (token == "-Werror") { flags.wError = true; return true; }
	if (token == "-Wno-error") { flags.wError = false; return true; }
	if (token == "-Wall" || token == "-Wextra") { flags.wAll = true; return true; }
	if (token == "-Wconversion") { flags.wConversion = true; return true; }
	if (token == "-Wno-conversion") { flags.wConversion = false; return true; }
	if (token == "-Wsign-compare") { flags.wSignCompare = true; return true; }
	if (token == "-Wno-sign-compare") { flags.wSignCompare = false; return true; }
	if (token == "-Wsuggest-const") { flags.wSuggestConst = true; return true; }
	if (token == "-Wno-suggest-const") { flags.wSuggestConst = false; return true; }
	if (token == "-Wunused-result") { flags.wNodiscard = true; return true; }
	if (token == "-Wno-unused-result") { flags.wNodiscard = false; return true; }
	if (token == "-Wdeprecated-declarations") { flags.wDeprecated = true; return true; }
	if (token == "-Wno-deprecated-declarations") { flags.wDeprecated = false; return true; }
	if (token == "-Wraii") { flags.wRaii = true; return true; }
	if (token == "-Wno-raii") { flags.wRaii = false; return true; }
	if (token == "-Werrno-in-defer") { flags.wErrnoInDefer = true; return true; }
	if (token == "-Wno-errno-in-defer") { flags.wErrnoInDefer = false; return true; }
	if (fp.string.startsWith(token, "-W") && !fp.string.startsWith(token, "-Wl,"))
		return true;
	return false;
}

// Reads the seconds of `--comptime-timeout <seconds>` or `--comptime-timeout=<seconds>` into `seconds`; false unless they are a number above zero.
private bool parseComptimeTimeout(const(char)[] token, const(char[])[] tokens, ref size_t index, ref double seconds) {
	const(char)[] text;
	if (token == "--comptime-timeout") {
		if (index + 1 >= tokens.length) return false;
		text = tokens[++index];
	} else {
		text = token["--comptime-timeout=".length .. $];
	}
	const parsed = fp.string.numbers.parseFloat(text);
	// Written as a negation, so NaN is refused too.
	if (parsed.isNull || parsed.get.value <= 0 || !(parsed.get.value < 1e9)) return false;
	seconds = parsed.get.value;
	return true;
}

private bool handleValueFlag(const(char)[] token, const(char[])[] tokens, ref size_t index, ref CliArguments parsed) {
	if (token == "-o" && index + 1 < tokens.length) { parsed.outputPath = tokens[++index]; return true; }
	if (token.length > 2 && fp.string.startsWith(token, "-o")) { parsed.outputPath = token[2 .. $]; return true; }
	if (token == "--doir-prelude" && index + 1 < tokens.length) { parsed.doirPreludeDir = tokens[++index]; return true; }
	if (fp.string.startsWith(token, "--doir-prelude=")) { parsed.doirPreludeDir = token["--doir-prelude=".length .. $]; return true; }
	if (token == "--module-root" && index + 1 < tokens.length) { parsed.doirModuleRoot = tokens[++index]; return true; }
	if (fp.string.startsWith(token, "--module-root=")) { parsed.doirModuleRoot = token["--module-root=".length .. $]; return true; }
	if (token == "--target" && index + 1 < tokens.length) { parsed.targetName = tokens[++index]; return true; }
	if (fp.string.startsWith(token, "--target=")) { parsed.targetName = token["--target=".length .. $]; return true; }
	if (fp.string.startsWith(token, "--comptime-host="))
		return doir.core.comptime.parseComptimeHost(token["--comptime-host=".length .. $], parsed.comptimeHost);
	if (fp.string.startsWith(token, "--constexpr-host="))
		return doir.core.comptime.parseComptimeHost(token["--constexpr-host=".length .. $], parsed.comptimeHost);
	if ((token == "--comptime-host" || token == "--constexpr-host") && index + 1 < tokens.length)
		return doir.core.comptime.parseComptimeHost(tokens[++index], parsed.comptimeHost);
	if (handleSingleValueFlag(token, "-MF", tokens, index, parsed.depFilePath)) return true;
	if (handleSingleValueFlag(token, "-MT", tokens, index, parsed.depTarget)) return true;
	if (handleSingleValueFlag(token, "-MQ", tokens, index, parsed.depTarget)) return true;
	if (fp.string.startsWith(token, "-Wl,")) {
		cast(void) fp.dynarray.pushBack(parsed.linkerFlags, token);
		return true;
	}
	return handleListFlag(token, "-I", tokens, index, parsed.includeDirs)
		|| handleListFlag(token, "-isystem", tokens, index, parsed.systemIncludeDirs)
		|| handleListFlag(token, "-include", tokens, index, parsed.forceIncludes)
		|| handleListFlag(token, "-D", tokens, index, parsed.defines)
		|| handleListFlag(token, "-U", tokens, index, parsed.undefines)
		|| handleListFlag(token, "-L", tokens, index, parsed.libraryDirs)
		|| handleListFlag(token, "-l", tokens, index, parsed.libraries);
}

private bool handleSingleValueFlag(const(char)[] token, const(char)[] prefix, const(char[])[] tokens, ref size_t index, ref const(char)[] target) @safe {
	if (token == prefix && index + 1 < tokens.length) {
		target = tokens[++index];
		return true;
	}
	if (token.length > prefix.length && fp.string.startsWith(token, prefix)) {
		target = token[prefix.length .. $];
		return true;
	}
	return false;
}

private bool handleListFlag(const(char)[] token, const(char)[] prefix, const(char[])[] tokens, ref size_t index, ref fp.dynarray.DynamicArray!(const(char)[]) list) {
	if (token == prefix && index + 1 < tokens.length) {
		cast(void) fp.dynarray.pushBack(list, tokens[++index]);
		return true;
	}
	if (token.length > prefix.length && fp.string.startsWith(token, prefix)) {
		cast(void) fp.dynarray.pushBack(list, token[prefix.length .. $]);
		return true;
	}
	return false;
}

private int runCompilation(const(char)[] executablePath, ref const CliArguments parsed) {
	fp.string.String preludeOwned;
	scope(exit) fp.string.free(preludeOwned);
	if (parsed.action == creek.driver.ActionKind.compileExecutable
		|| parsed.action == creek.driver.ActionKind.compileObject
		|| parsed.action == creek.driver.ActionKind.compileShared
		|| parsed.action == creek.driver.ActionKind.emitDoir
		|| parsed.action == creek.driver.ActionKind.emitDoirModule
		|| parsed.action == creek.driver.ActionKind.runTests)
		preludeOwned = creek.driver.discoverDoirPrelude(executablePath, parsed.doirPreludeDir);

	const inputs = fp.dynarray.slice(parsed.inputPaths);
	creek.driver.CompileOptions options;
	options.sourcePath = inputs.length > 0 ? inputs[0] : "";
	options.outputPath = parsed.outputPath;
	options.doirPreludeDir = fp.string.size(preludeOwned) > 0 ? fp.string.slice(preludeOwned) : parsed.doirPreludeDir;
	options.doirModuleRoot = parsed.doirModuleRoot;
	options.includeDirs = fp.dynarray.slice(parsed.includeDirs);
	options.systemIncludeDirs = fp.dynarray.slice(parsed.systemIncludeDirs);
	options.forceIncludes = fp.dynarray.slice(parsed.forceIncludes);
	options.defines = fp.dynarray.slice(parsed.defines);
	options.undefines = fp.dynarray.slice(parsed.undefines);
	options.libraries = fp.dynarray.slice(parsed.libraries);
	options.libraryDirs = fp.dynarray.slice(parsed.libraryDirs);
	options.linkerFlags = fp.dynarray.slice(parsed.linkerFlags);
	options.linkObjects = fp.dynarray.slice(parsed.linkObjects);
	options.depFilePath = parsed.depFilePath;
	options.depTarget = parsed.depTarget;
	options.targetName = parsed.targetName;
	options.dialect = parsed.explicitDialect ? parsed.dialect : (inputs.length > 0 ? creek.driver.dialectForPath(inputs[0]) : creek.driver.Dialect.strictC23);
	options.explicitDialect = parsed.explicitDialect;
	options.action = parsed.action;
	options.headerModules = parsed.headerModules;
	options.comptimeHost = parsed.comptimeHost;
	options.comptimeTimeout = parsed.comptimeTimeout;
	options.warnings = parsed.warnings;
	options.emitDeps = parsed.emitDeps;
	options.depsOnly = parsed.depsOnly;
	options.depPhony = parsed.depPhony;
	options.freestanding = parsed.freestanding;
	options.pthread = parsed.pthread;
	options.debugInfo = parsed.debugInfo;

	auto outcome = creek.driver.compileFiles(inputs, options);
	scope(exit) creek.driver.free(outcome);
	if (parsed.action == creek.driver.ActionKind.runTests && fp.string.size(outcome.outputText) > 0)
		cast(void) fp.io.writeAll(fp.io.Console.output, fp.string.slice(outcome.outputText));
	if (fp.string.size(outcome.warningText) > 0)
		cast(void) fp.io.writeAll(fp.io.Console.error, fp.string.slice(outcome.warningText));
	if (!outcome.ok) {
		if (fp.string.size(outcome.errorText) > 0)
			cast(void) fp.io.print(fp.io.Console.error, "creek: ", fp.string.slice(outcome.errorText), "\n");
		return 1;
	}
	if (parsed.headerStats)
		printHeaderStats(outcome);
	if (parsed.depsOnly && parsed.depFilePath.length == 0)
		return writeTextOutput(parsed.outputPath, fp.string.slice(outcome.outputText));
	if (parsed.action == creek.driver.ActionKind.preprocessOnly
		|| parsed.action == creek.driver.ActionKind.emitDoir
		|| parsed.action == creek.driver.ActionKind.emitDoirModule)
		return writeTextOutput(parsed.outputPath, fp.string.slice(outcome.outputText));
	return 0;
}

private void printHeaderStats(ref const creek.driver.CompileResult outcome) {
	fp.string.String line;
	scope(exit) fp.string.free(line);
	cast(void) fp.string.concatenate(line, "creek-header-stats: promoted=");
	cast(void) fp.string.numbers.appendUnsigned(line, outcome.promotedHeaders);
	cast(void) fp.string.concatenate(line, " hits=");
	cast(void) fp.string.numbers.appendUnsigned(line, outcome.cacheHits);
	cast(void) fp.string.concatenate(line, " disk_hits=");
	cast(void) fp.string.numbers.appendUnsigned(line, outcome.diskCacheHits);
	cast(void) fp.string.concatenate(line, " fallbacks=");
	cast(void) fp.string.numbers.appendUnsigned(line, outcome.textualFallbacks);
	cast(void) fp.string.concatenate(line, "\n");
	cast(void) fp.io.writeAll(fp.io.Console.error, fp.string.slice(line));
}

private int writeTextOutput(const(char)[] outputPath, const(char)[] text) {
	if (outputPath.length > 0) {
		if (!fp.io.writeFile(outputPath, text)) {
			cast(void) fp.io.print(fp.io.Console.error, "creek: cannot write `", outputPath, "`\n");
			return 1;
		}
		return 0;
	}
	return fp.io.writeAll(fp.io.Console.output, text) ? 0 : 1;
}
