/// Runs every module's unittests, since `-betterC` has no built-in runner of its own.
/// Progress goes to unbuffered `stderr`, so a test that hangs or aborts still shows how far the run got.
module runner;

private alias modules = imported!"std.meta".AliasSeq!(
	"creek.components.source",
	"creek.comptime_eval",
	"creek.driver",
	"creek.emit_attr",
	"creek.emit_compiles",
	"creek.emit_comptime",
	"creek.emit_cxx",
	"creek.emit_error",
	"creek.emit_expr",
	"creek.emit_init",
	"creek.emit_interop",
	"creek.emit_lambda",
	"creek.emit_ns",
	"creek.emit_operator",
	"creek.emit_overload",
	"creek.emit_state",
	"creek.emit_stmt",
	"creek.emit_switch",
	"creek.emit_types",
	"creek.frontend",
	"creek.header_codec",
	"creek.headers",
	"creek.preprocess",
	"creek.preprocess_expr",
	"creek.preprocess_macro",
	"creek.syntax.grammar",
	"creek.types",
);

private int runEveryTest() {
	cast(void) imported!"fp.testing".runTests!modules("creek");
	return 0;
}

// `tools/coverage.py` builds plain D, since `-cov` registers its counters through druntime, which needs druntime's own `main`.
version(CreekCoverage) {
	// Stops druntime running every test itself before `main`, which would run them twice.
	shared static this() {
		static import core.runtime;
		core.runtime.Runtime.extendedModuleUnitTester = () => core.runtime.UnitTestResult(0, 0, true, false);
	}

	int main() { return runEveryTest(); }
} else
	extern(C) int main() { return runEveryTest(); }
