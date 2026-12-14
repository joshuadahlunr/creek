/// The `creek` executable: a C23 superset compiler frontend built in-process on DOIR.
///
///     creek [--std=c23|--std=creek] [--emit-doir] [-I dir]... [-D name[=val]]... file...
///                                   compile C23 (`.c`) or Creek (`.ck`) sources through DOIR
///     creek --help                  print usage summary
module main;

static import creek.driver;
static import fp.io;
static import fp.string;

@nogc nothrow:

private enum usageText =
	"Usage: creek [--std=c23|--std=creek] [--emit-doir] [-I dir]... [-D name[=val]]... file...\n"
	~ "Creek compiler frontend (scaffolding; compilation pipeline not yet implemented).\n";

/// Runs the `creek` CLI entrypoint and prints usage or dialect status.
///
/// Params:
///     argc = Number of command-line arguments.
///     argv = Null-terminated command-line argument strings.
///
/// Returns:
///     Zero on `--help`, or non-zero while the compilation pipeline is unimplemented.
extern(C) int main(int argc, const(char)** argv) {
	if (argc <= 1) {
		cast(void) fp.io.print(fp.io.Console.error, usageText);
		return 1;
	}
	foreach (i; 1 .. argc) {
		const argument = fp.string.slice(argv[i]);
		if (argument == "--help" || argument == "-h") {
			cast(void) fp.io.print(usageText);
			return 0;
		}
	}
	const firstPath = fp.string.slice(argv[1]);
	const dialect = creek.driver.dialectForPath(firstPath);
	const label = dialect == creek.driver.Dialect.creek ? "creek" : "c23";
	cast(void) fp.io.print(fp.io.Console.error, "creek: frontend pipeline not yet implemented (", label, " mode for ", firstPath, ")\n");
	return 1;
}
