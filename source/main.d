/// The `creek` executable: a C23 superset compiler frontend built in-process on DOIR.
///
///     creek [options] file.c
///       -o <path>               write output to <path> (default: a.out, <stem>.o for -c, or stdout for -E/--emit-doir)
///       -c                      emit a relocatable ELF .o object file
///       -E                      run Phases 1-4 preprocessing only
///       --syntax                preprocess and check C23/Creek syntax via libparse
///       --emit-doir             emit formatted DOIR IR produced in the shared ECRS store
///       -I <dir> | -I<dir>      add an include search directory
///       -D <macro> | -D<macro>  predefine a macro (NAME or NAME=VALUE)
///       -U <name> | -U<name>    undefine a predefined macro
///       -l <lib> | -l<lib>      link an extra dynamic library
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

private enum usageText =
	"Usage: creek [test] [options] <file...>\n"
	~ "Options:\n"
	~ "  test                    Compile and run `unittest` / `comptime unittest` blocks in-process\n"
	~ "  -o <path>               Output file path (default: a.out, <stem>.o for -c, stdout for -E/--emit-doir)\n"
	~ "  -c                      Emit relocatable ELF object file (.o)\n"
	~ "  -E                      Preprocess only\n"
	~ "  --syntax                Check syntax only\n"
	~ "  --emit-doir             Emit generated DOIR IR\n"
	~ "  --emit-doir-module      Emit standalone importable DOIR module\n"
	~ "  -I <dir>                Add include search directory\n"
	~ "  -D <name[=val]>         Predefine macro\n"
	~ "  -U <name>               Undefine macro\n"
	~ "  -l <lib>                Link additional dynamic library\n"
	~ "  --std=c23|--std=creek   Select language dialect (default inferred from extension)\n"
	~ "  --doir-prelude <dir>    Directory containing DOIR's builtin.doir and std/\n"
	~ "  --module-root <dir>     Optional DOIR .bin.doir and .creekhdr cache directory\n"
	~ "  --comptime-host=<mode>  Select DOIR comptime host: auto, jit, or mizu\n"
	~ "  --no-header-modules     Disable opportunistic header-to-DOIR-module promotion\n"
	~ "  --header-stats          Print header module cache statistics to stderr\n"
	~ "  -h, --help              Show this help text\n";

private struct CliArguments {
	fp.dynarray.DynamicArray!(const(char)[]) inputPaths;
	const(char)[] outputPath;
	const(char)[] doirPreludeDir;
	const(char)[] doirModuleRoot;
	fp.dynarray.DynamicArray!(const(char)[]) includeDirs;
	fp.dynarray.DynamicArray!(const(char)[]) defines;
	fp.dynarray.DynamicArray!(const(char)[]) undefines;
	fp.dynarray.DynamicArray!(const(char)[]) libraries;
	creek.driver.ActionKind action = creek.driver.ActionKind.compileExecutable;
	creek.driver.Dialect dialect = creek.driver.Dialect.strictC23;
	creek.driver.HeaderModulePolicy headerModules = creek.driver.HeaderModulePolicy.enabled;
	doir.core.comptime.ComptimeHost comptimeHost = doir.core.comptime.ComptimeHost.auto_;
	bool explicitDialect = false;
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
	if (fp.dynarray.size(parsed.inputPaths) == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "creek: missing input file\n");
		return 1;
	}
	return runCompilation(fp.string.slice(argv[0]), parsed);
}

private void freeCliArguments(ref CliArguments parsed) {
	fp.dynarray.free(parsed.inputPaths);
	fp.dynarray.free(parsed.includeDirs);
	fp.dynarray.free(parsed.defines);
	fp.dynarray.free(parsed.undefines);
	fp.dynarray.free(parsed.libraries);
}

private bool parseCliArguments(int argc, const(char)** argv, ref CliArguments parsed) {
	int startIndex = 1;
	if (argc > 1 && fp.string.slice(argv[1]) == "test") {
		parsed.action = creek.driver.ActionKind.runTests;
		startIndex = 2;
	}
	for (int index = startIndex; index < argc; ++index) {
		const token = fp.string.slice(argv[index]);
		if (token == "-h" || token == "--help") {
			parsed.showHelp = true;
			return true;
		}
		if (handleSimpleFlag(token, parsed)) continue;
		if (handleValueFlag(token, argc, argv, index, parsed)) continue;
		if (token.length > 0 && token[0] == '-') {
			cast(void) fp.io.print(fp.io.Console.error, "creek: unknown option `", token, "`\n");
			return false;
		}
		if (!fp.dynarray.pushBack(parsed.inputPaths, token)) {
			cast(void) fp.io.print(fp.io.Console.error, "creek: out of memory recording input file\n");
			return false;
		}
	}
	return true;
}

private bool handleSimpleFlag(const(char)[] token, ref CliArguments parsed) {
	if (token == "-c") {
		parsed.action = creek.driver.ActionKind.compileObject;
		return true;
	}
	if (token == "-E") {
		parsed.action = creek.driver.ActionKind.preprocessOnly;
		return true;
	}
	if (token == "--syntax") {
		parsed.action = creek.driver.ActionKind.checkSyntax;
		return true;
	}
	if (token == "--emit-doir") {
		parsed.action = creek.driver.ActionKind.emitDoir;
		return true;
	}
	if (token == "--emit-doir-module") {
		parsed.action = creek.driver.ActionKind.emitDoirModule;
		return true;
	}
	if (token == "--no-header-modules") {
		parsed.headerModules = creek.driver.HeaderModulePolicy.disabled;
		return true;
	}
	if (token == "--header-stats") {
		parsed.headerStats = true;
		return true;
	}
	if (token == "--std=c23" || token == "-std=c23" || token == "-std=c11") {
		parsed.dialect = creek.driver.Dialect.strictC23;
		parsed.explicitDialect = true;
		return true;
	}
	if (token == "--std=creek" || token == "-std=creek") {
		parsed.dialect = creek.driver.Dialect.creek;
		parsed.explicitDialect = true;
		return true;
	}
	return false;
}

private bool handleValueFlag(const(char)[] token, int argc, const(char)** argv, ref int index, ref CliArguments parsed) {
	if (token == "-o" && index + 1 < argc) {
		parsed.outputPath = fp.string.slice(argv[++index]);
		return true;
	}
	if (token == "--doir-prelude" && index + 1 < argc) {
		parsed.doirPreludeDir = fp.string.slice(argv[++index]);
		return true;
	}
	if (fp.string.startsWith(token, "--doir-prelude=")) {
		parsed.doirPreludeDir = token["--doir-prelude=".length .. $];
		return true;
	}
	if (token == "--module-root" && index + 1 < argc) {
		parsed.doirModuleRoot = fp.string.slice(argv[++index]);
		return true;
	}
	if (fp.string.startsWith(token, "--module-root=")) {
		parsed.doirModuleRoot = token["--module-root=".length .. $];
		return true;
	}
	if (fp.string.startsWith(token, "--comptime-host=")) {
		return doir.core.comptime.parseComptimeHost(token["--comptime-host=".length .. $], parsed.comptimeHost);
	}
	if (token == "--comptime-host" && index + 1 < argc) {
		return doir.core.comptime.parseComptimeHost(fp.string.slice(argv[++index]), parsed.comptimeHost);
	}
	return handleListFlag(token, "-I", argc, argv, index, parsed.includeDirs)
		|| handleListFlag(token, "-D", argc, argv, index, parsed.defines)
		|| handleListFlag(token, "-U", argc, argv, index, parsed.undefines)
		|| handleListFlag(token, "-l", argc, argv, index, parsed.libraries);
}

private bool handleListFlag(const(char)[] token, const(char)[] prefix, int argc, const(char)** argv, ref int index, ref fp.dynarray.DynamicArray!(const(char)[]) list) {
	if (token == prefix && index + 1 < argc) {
		cast(void) fp.dynarray.pushBack(list, fp.string.slice(argv[++index]));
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
		|| parsed.action == creek.driver.ActionKind.emitDoir
		|| parsed.action == creek.driver.ActionKind.emitDoirModule
		|| parsed.action == creek.driver.ActionKind.runTests)
		preludeOwned = creek.driver.discoverDoirPrelude(executablePath, parsed.doirPreludeDir);

	const inputs = fp.dynarray.slice(parsed.inputPaths);
	creek.driver.CompileOptions options;
	options.sourcePath = inputs[0];
	options.outputPath = parsed.outputPath;
	options.doirPreludeDir = fp.string.size(preludeOwned) > 0 ? fp.string.slice(preludeOwned) : parsed.doirPreludeDir;
	options.doirModuleRoot = parsed.doirModuleRoot;
	options.includeDirs = fp.dynarray.slice(parsed.includeDirs);
	options.defines = fp.dynarray.slice(parsed.defines);
	options.undefines = fp.dynarray.slice(parsed.undefines);
	options.libraries = fp.dynarray.slice(parsed.libraries);
	options.dialect = parsed.explicitDialect ? parsed.dialect : creek.driver.dialectForPath(inputs[0]);
	options.action = parsed.action;
	options.headerModules = parsed.headerModules;
	options.comptimeHost = parsed.comptimeHost;

	auto outcome = creek.driver.compileFiles(inputs, options);
	scope(exit) creek.driver.free(outcome);
	if (parsed.action == creek.driver.ActionKind.runTests && fp.string.size(outcome.outputText) > 0)
		cast(void) fp.io.writeAll(fp.io.Console.output, fp.string.slice(outcome.outputText));
	if (!outcome.ok) {
		if (fp.string.size(outcome.errorText) > 0)
			cast(void) fp.io.print(fp.io.Console.error, "creek: ", fp.string.slice(outcome.errorText), "\n");
		return 1;
	}
	if (parsed.headerStats)
		printHeaderStats(outcome);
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
