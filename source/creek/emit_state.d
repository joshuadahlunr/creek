/// Shared-store DOIR emitter state, scoped C23 symbol tables, lazy `extern` materialization, and `doir/creek.doir` mounting (`CK-Store`, `CK-Library`).
module creek.emit_state;

static import creek.emit_ns;
static import creek.syntax.grammar;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.comptime;
static import doir.core.limits;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Embedded `doir/creek.doir` lowering library source text.
enum string creekDoirSource = import("creek.doir");

/// Maximum lexical scope nesting depth inside a translation unit.
enum size_t maxScopeDepth = 128;

/// Maximum CST/IR recursion depth permitted during lowering.
enum size_t maxEmitDepth = 256;

/// Target artifact mode controlling symbol visibility, `libc` binding, and entry wrapper emission.
enum EmitMode : ubyte {
	executable, /// Standalone dynamic ELF executable with `libc.so.6` bindings and `_start -> main -> exit`.
	objectFile, /// Relocatable ELF `.o` object with `Flags.Export` on external definitions and plain `I-Extern` imports.
	headerModule, /// Promoted header DOIR module (`creek_mod_*` namespace) exporting types, constants, and prototypes.
}

/// Kind of a value or callable symbol stored in a Creek lexical scope.
enum SymbolKind : ubyte {
	localSlot, /// Stack-allocated local variable or parameter (`pointer(T)` slot in active function).
	globalSlot, /// File-scope defined static storage (`pointer(T)` allocated via `std.static.allocate`).
	externGlobal, /// External global object (`extern FILE *stdout;`, valueless `pointer(T)`).
	functionDecl, /// C function prototype or definition.
	enumConstant, /// Compile-time C enumerator integer constant.
	comptimeConstant, /// Promoted Tier-1 macro, `constexpr`, or `comptime` constant.
	comptimeParam, /// Unbound `comptime` scalar parameter inside a DOIR-specialized function (`N`).
	typeParam, /// Unbound `comptime type` / `auto type` parameter inside a DOIR-specialized function (`T`).
	typeConstructor, /// Creek `comptime type` function constructing concrete types (`Vec(T)`).
	doirSymbol, /// Raw DOIR declaration exposed from `language "doir" { ... }` or `import`.
}

/// One typed C23 rvalue or lvalue produced while lowering an expression into DOIR.
struct EmittedValue {
	doir.core.strings.StringId doirName = doir.core.strings.unnamed; /// Interned DOIR SSA binding name.
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical C23 type of the value (or pointed-to type for lvalues).
	bool isLvalue = false; /// True when `doirName` holds the runtime address `pointer(typeId)` of an addressable lvalue.
	bool isVoid = false; /// True when the expression yields C `void`.
	bool valid = false; /// True when lowering succeeded.
	bool isVolatile = false; /// True when loading or storing this lvalue uses volatile semantics.
	bool isAtomic = false; /// True when loading or storing this lvalue uses atomic semantics.
	bool isBitfield = false; /// True when this lvalue refers to a packed bitfield inside a backing storage unit.
	uint bitOffset = 0; /// Starting bit offset inside `bitfieldStorageType` when `isBitfield` is true.
	uint bitWidth = 0; /// Bitfield width in bits when `isBitfield` is true.
	creek.types.TypeId bitfieldStorageType = creek.types.invalidType; /// Backing integer storage type when `isBitfield` is true.
	bool isComptimeValue = false; /// True when `doirName` holds a pure comptime DOIR aggregate value (extracted via `std.meta.field_of`).
}

/// One symbol binding inside a lexical scope.
struct SymbolEntry {
	fp.string.String name; /// C source identifier; owned.
	fp.string.String linkName; /// Optional GNU `__asm__` linker symbol override (empty = `name`); owned.
	fp.string.String doirName; /// DOIR binding name (or qualified `creek_mod_*.sym`); owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical C23 type of this symbol.
	long constantValue = 0; /// Integer value for `enumConstant` / `comptimeConstant`.
	double floatConstantValue = 0.0; /// Floating-point value for `comptimeConstant` when `hasFloatConstant`.
	creek.types.TypeId comptimeTypeVal = creek.types.invalidType; /// Concrete `TypeId` for `comptime type` aliases.
	creek.types.TypeId methodRecordType = creek.types.invalidType; /// Owning record `TypeId` when annotated with `[[creek::method(TYPE)]]`.
	creek.types.PointerQualifiers methodQuals = creek.types.PointerQualifiers.none; /// Receiver CV qualifiers copied from 1st runtime param of `[[creek::method(TYPE)]]`.
	size_t ownerNamespace = 0; /// Owning Creek namespace index (`0` = global root).
	ecrs.registry.EntityId templateNode = ecrs.registry.invalidEntity; /// CST `function_definition` entity for `typeConstructor` functions.
	SymbolKind kind = SymbolKind.localSlot; /// Storage and linkage category.
	creek.types.AttrSpecInfo attrSpec; /// `[[creek::attribute(...)]]` metadata when this function is an active hook or type transformer.
	ecrs.registry.EntityId moduleBlock = ecrs.registry.invalidEntity; /// Owning header DOIR namespace block, or `invalidEntity` for TU root.
	doir.core.strings.StringId vlaSizeName = doir.core.strings.unnamed; /// Runtime byte-size SSA binding for VLA local arrays.
	bool isUnsignedConstant = false; /// True when `constantValue` is unsigned.
	bool hasFloatConstant = false; /// True when `floatConstantValue` holds a folded floating-point comptime value.
	bool isStatic = false; /// True when declared `static` (internal linkage).
	bool isUnmangled = false; /// True when annotated with `[[creek::unmangled]]`.
	bool hasCustomLinkName = false; /// True when annotated with `[[creek::link_name("...")]]`.
	bool isDefined = false; /// True once a function body or global definition has been emitted.
	bool doirMaterialized = false; /// True once its DOIR declaration has been emitted.
	bool isVolatile = false; /// True when declared with `volatile`.
	bool isAtomic = false; /// True when declared with `_Atomic`.
	bool isThreadLocal = false; /// True when declared with `thread_local` / `_Thread_local`.
	bool isVla = false; /// True when this local slot holds a variable-length array base pointer.
	bool hasConstexprValue = false; /// True when this `constexpr` object also has a folded compile-time integer value.
}

/// One typedef binding (`name -> TypeId`) inside a lexical scope.
struct TypedefEntry {
	fp.string.String name; /// Typedef identifier; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Underlying canonical C23 type.
	creek.types.PointerQualifiers qualifiers = creek.types.PointerQualifiers.none; /// Carried `volatile`/`_Atomic` qualifiers.
}

/// One struct/union/enum tag binding (`tag -> TypeId`) inside a lexical scope.
struct TagEntry {
	fp.string.String name; /// Tag identifier; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical record or enum underlying type.
}

/// Snapshot of one lexical scope's id and active `defer` count (`CK-DeferJump`).
struct ScopeDeferSnap {
	uint scopeId = 0; /// Unique monotonic id of the lexical scope frame.
	size_t deferCount = 0; /// Number of `defer` registrations active in that scope at snapshot time.
}

/// One `namespace alias = target;` binding inside a scope or namespace.
struct NamespaceAlias {
	fp.string.String aliasName; /// Local alias identifier; owned.
	size_t targetNamespace = 0; /// Target namespace index in `EmitState.namespaces`.
}

/// One `using a::b::sym;` single-name import binding inside a scope or namespace.
struct UsingBinding {
	fp.string.String name; /// Imported leaf identifier; owned.
	size_t targetNamespace = 0; /// Owning namespace index in `EmitState.namespaces`.
}

/// One Creek namespace (`namespace a::b { ... }`, `CK-Namespace`, `R-Merge`, or virtual `doir::` / imported `.doir` passthrough).
struct NamespaceEntry {
	fp.string.String name; /// Leaf segment identifier (empty for global root `0`); owned.
	fp.string.String fullPath; /// Canonical `::`-joined path (empty for global root `0`); owned.
	fp.string.String doirPath; /// Dot-joined DOIR namespace path (empty for global root `0` or root `doir::`); owned.
	size_t parentIndex = 0; /// Parent namespace index (`0` for root and top-level namespaces).
	ecrs.registry.EntityId doirBlock = ecrs.registry.invalidEntity; /// DOIR `namespace` block entity.
	fp.dynarray.DynamicArray!SymbolEntry symbols; /// Declared symbols inside this namespace; owned.
	fp.dynarray.DynamicArray!TypedefEntry typedefs; /// Typedefs and `using Alias = Type` inside this namespace; owned.
	fp.dynarray.DynamicArray!TagEntry tags; /// Struct/union/enum tags inside this namespace; owned.
	fp.dynarray.DynamicArray!NamespaceAlias aliases; /// Namespace aliases declared in this namespace; owned.
	fp.dynarray.DynamicArray!size_t usedNamespaces; /// `using namespace` directives in this namespace; owned.
	fp.dynarray.DynamicArray!UsingBinding usingBindings; /// `using a::b::x;` declarations in this namespace; owned.
	bool isDoirPassthrough = false; /// True for built-in `doir::` and `import "mod.doir"` namespaces mapping `::` directly to DOIR `.` paths.
}

/// One lowered `unittest` or `comptime unittest` entry recorded for `creek test` execution (`CK-Unittest`).
struct UnittestRecord {
	fp.string.String displayName; /// Human-readable test name; owned.
	fp.string.String runnerDoirName; /// Zero-arg DOIR runner function returning failure count (`""` for `comptime unittest`); owned.
	bool isComptime = false; /// True for `comptime unittest` evaluated during DOIR comptime.
}

/// One lexical scope frame (file scope at depth 0, block/function scopes above).
struct ScopeFrame {
	fp.dynarray.DynamicArray!SymbolEntry symbols; /// Value and function bindings; owned.
	fp.dynarray.DynamicArray!TypedefEntry typedefs; /// Typedef bindings; owned.
	fp.dynarray.DynamicArray!TagEntry tags; /// Struct/union/enum tags; owned.
	fp.dynarray.DynamicArray!NamespaceAlias nsAliases; /// Local `namespace a = b;` bindings; owned.
	fp.dynarray.DynamicArray!size_t usedNamespaces; /// Local `using namespace a;` imports; owned.
	fp.dynarray.DynamicArray!UsingBinding usingBindings; /// Local `using a::b::x;` imports; owned.
	uint scopeId = 0; /// Unique monotonic identifier for this scope instance.
	size_t deferCount = 0; /// Number of `defer` statements registered in this lexical scope.
}

/// Category of an automatically promoted header macro stored for DOIR replay (`PP-MacroPromote`).
enum PromotedExportKind : ubyte {
	intConstant, /// Tier 1 integer constant (`export NAME : T = val`).
	floatConstant, /// Tier 1 floating constant (`export NAME : T = val`).
	stringConstant, /// Tier 1 string literal constant (`export NAME : std.c_string = "..."`).
	nullPointer, /// Tier 1 null pointer constant (`export NAME : std.byte_pointer = std.pointers.null()`).
	typeAlias, /// Tier 2 type alias (`export NAME : alias = T`).
	constCastFn, /// Tier 3 numeric constant wrapper macro (`INT32_C`, `UINT64_C`, etc.).
	exprMacroFn, /// Tier 3 pure expression function-like macro (`SQUARE(x)`, `MAX(a, b)`).
	runtimeAccessor, /// Tier 4 0-arg runtime accessor macro (`errno` -> `(*__errno_location())`).
	typeQueryFn, /// Tier 4 `comptime type`-taking macro (`SIZEOF_T(T)` / `ALIGNOF_T(T)`).
}

/// One promoted Tier 1–4 header macro export recorded on `HeaderExports` so on-disk caches can reconstruct `creek_mod_*` cleanly.
struct PromotedExport {
	fp.string.String name; /// Exported DOIR identifier; owned.
	fp.string.String textValue; /// String bytes, macro expression source, or `"alignof"`/`"sizeof"` tag; owned.
	fp.dynarray.DynamicArray!(fp.string.String) macroParams; /// Macro parameter names for Tier 3/4 functions; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical C23 type (value, alias target, or return type).
	long signedValue = 0; /// Integer bit pattern for `intConstant`.
	double floatValue = 0.0; /// Double value for `floatConstant`.
	PromotedExportKind kind = PromotedExportKind.intConstant; /// Promotion tier and form.
	bool isUnsigned = false; /// True for unsigned `intConstant`.
}

/// One Creek namespace's exported typedefs, tags, and symbols captured inside `HeaderExports` (`PP-Headers`, `CK-Namespace`).
struct ExportedNamespace {
	fp.string.String fullPath; /// Qualified Creek namespace path (e.g. `"attrlib"` or `"a::b"`); owned.
	fp.dynarray.DynamicArray!TypedefEntry typedefs; /// Exported typedefs in this namespace; owned.
	fp.dynarray.DynamicArray!TagEntry tags; /// Exported struct/union/enum tags in this namespace; owned.
	fp.dynarray.DynamicArray!SymbolEntry symbols; /// Exported non-static symbols in this namespace; owned.
}

/// Export summary attached to a promoted header entity in the shared ECRS store (`PP-Headers`).
struct HeaderExports {
	fp.dynarray.DynamicArray!TypedefEntry typedefs; /// Exported typedefs; owned.
	fp.dynarray.DynamicArray!TagEntry tags; /// Exported struct/union/enum tags; owned.
	fp.dynarray.DynamicArray!SymbolEntry symbols; /// Exported functions, extern globals, enums, and promoted constants; owned.
	fp.dynarray.DynamicArray!PromotedExport promotedExports; /// Promoted Tier 1–4 DOIR exports for on-disk cache replay; owned.
	fp.dynarray.DynamicArray!ExportedNamespace namespaces; /// Exported user-defined Creek namespaces and their contents; owned.
}

/// Cached `(recordId, fieldIndex) -> std.meta.entity` DOIR binding name.
struct FieldEntityCache {
	creek.types.TypeId recordId = creek.types.invalidType; /// Record type id.
	size_t fieldIndex = 0; /// Field index inside `recordId`.
	doir.core.strings.StringId doirName = doir.core.strings.unnamed; /// Interned `std.meta.entity` name at root scope.
}

/// Control-flow construct category stored on `EmitState.loopStack`.
enum LoopKind : ubyte {
	statementLoop, /// Plain void `for`, `while`, or `do ... while` loop.
	switchStmt, /// C23 `switch` statement (`break` only; `continue` skips past it).
	breakValueLoop, /// Expression loop yielding a value via `break [label:] expr;` (`CK-LoopBreak`).
	collectFixedLoop, /// Value-collecting loop filling a fixed `T[N]` stack array (`CK-LoopCollect`).
	collectDynamicLoop, /// Value-collecting loop growing a heap `T *` buffer (`CK-LoopCollect`, `CK-LoopEscape`).
	valueBlock, /// Labeled or freestanding expression block supporting early `break [label:] expr;` (`CK-Block`).
}

/// Active loop, `switch`, or breakable block jump targets for `break` and `continue` lowering.
struct LoopTargets {
	doir.core.strings.StringId breakLabel = doir.core.strings.unnamed; /// Target label for `break`.
	doir.core.strings.StringId continueLabel = doir.core.strings.unnamed; /// Target label for `continue` (or iteration-yield label for collecting loops).
	fp.string.String labelName; /// Optional Creek loop/block label (`outer:`), empty when unlabeled; owned.
	doir.core.strings.StringId resultSlot = doir.core.strings.unnamed; /// Stack slot `pointer(resultType)` storing yielded `break`/`continue` values.
	creek.types.TypeId resultType = creek.types.invalidType; /// Yielded value type (element type for collecting loops).
	LoopKind kind = LoopKind.statementLoop; /// Enclosing control-flow construct category.
	bool hasValueResult = false; /// True when `resultSlot` receives non-void values.
}

/// Named function-local `goto` label binding (`label:` -> DOIR `std.label` id).
struct NamedLabel {
	fp.string.String name; /// C label identifier; owned.
	doir.core.strings.StringId doirLabel = doir.core.strings.unnamed; /// Interned DOIR label name.
	fp.dynarray.DynamicArray!ScopeDeferSnap scopeChain; /// Enclosing scope defer counts when placed (`CK-DeferJump`); owned.
	uint deferBodyId = 0; /// Active `defer` body id when placed (`0` outside `defer`).
	uint dynamicLoopId = 0; /// Active dynamic collecting loop id when placed (`0` outside dynamic loops).
	bool placed = false; /// True once `std.place_label` has been emitted for this label.
}

/// Recorded `goto` jump site validated against its target `NamedLabel` at function exit (`CK-DeferJump`, `CK-DeferEscape`, `CK-LoopEscape`).
struct PendingGoto {
	fp.string.String targetName; /// Target C label identifier; owned.
	fp.dynarray.DynamicArray!ScopeDeferSnap scopeChain; /// Enclosing scope defer counts at the `goto` site; owned.
	uint deferBodyId = 0; /// Active `defer` body id at the `goto` site (`0` outside `defer`).
	uint dynamicLoopId = 0; /// Active dynamic collecting loop id at the `goto` site (`0` outside dynamic loops).
}

/// Mapping from a `case` / `default` CST `label` entity to its pre-assigned DOIR label inside an active `switch`.
struct SwitchCaseBinding {
	ecrs.registry.EntityId labelNode = ecrs.registry.invalidEntity; /// CST `label` entity inside the switch body.
	doir.core.strings.StringId doirLabel = doir.core.strings.unnamed; /// Interned DOIR label name placed at this case.
}

/// Memoized instantiation of a `comptime type` constructor function (`Vec(int) -> TypeId`, `TF-Local`).
struct TypeCtorInstance {
	fp.string.String ctorName; /// Constructor function identifier; owned.
	fp.dynarray.DynamicArray!(creek.types.TypeId) argTypes; /// Type argument `TypeId`s (`invalidType` for value args); owned.
	fp.dynarray.DynamicArray!long argValues; /// Integer value arguments parallel to `argTypes`; owned.
	creek.types.TypeId resultType = creek.types.invalidType; /// Memoized resulting canonical `TypeId`.
}

/// Active `switch` statement pre-scanned label map.
struct SwitchFrame {
	fp.dynarray.DynamicArray!SwitchCaseBinding bindings; /// Case and default label bindings for this switch; owned.
	size_t entryScopeDepth = 0; /// `state.scopes` length on entry to the `switch` body (`CK-DeferJump`).
}

/// Mutable state driving CST-to-DOIR lowering inside the shared ECRS store.
/// Release with `scope(exit) free(state)`.
struct EmitState {
	ecrs.context.Context* store = null; /// Shared ECRS store; borrowed.
	doir.core.strings.Strings* strings = null; /// Shared DOIR string interner; borrowed.
	const(creek.syntax.grammar.CreekGrammar)* grammar = null; /// Compiled `libparse` grammar; borrowed.
	creek.types.TypeTable* types = null; /// Session-wide canonical C23 type table; borrowed.
	ecrs.registry.EntityId cstRoot = ecrs.registry.invalidEntity; /// Active `libparse` CST root entity.
	ecrs.registry.EntityId activeFunctionEntity = ecrs.registry.invalidEntity; /// Root-level DOIR function block currently under construction.
	doir.core.builders.BlockBuilder rootBlock; /// TU root block (or header module namespace block).
	doir.core.builders.BlockBuilder typesBlock; /// Top-level TU root block receiving canonical `_c_*` DOIR types.
	doir.core.builders.BlockBuilder activeBlock; /// Currently active block receiving statements.
	fp.dynarray.DynamicArray!ScopeFrame scopes; /// Lexical scope stack (index 0 = file scope); owned.
	fp.dynarray.DynamicArray!NamespaceEntry namespaces; /// Creek namespace table (index 0 = global root); owned.
	size_t currentNamespace = 0; /// Active namespace index while lowering inside `namespace a::b { ... }`.
	fp.dynarray.DynamicArray!FieldEntityCache fieldEntities; /// Cached `std.meta.entity_of` declarations; owned.
	fp.dynarray.DynamicArray!LoopTargets loopStack; /// Enclosing loop/switch break and continue labels; owned.
	fp.dynarray.DynamicArray!NamedLabel gotoLabels; /// Active function's `goto` label table; owned.
	fp.dynarray.DynamicArray!PendingGoto pendingGotos; /// Active function's `goto` sites checked at function exit; owned.
	fp.dynarray.DynamicArray!SwitchFrame switchStack; /// Active enclosing `switch` label tables; owned.
	fp.dynarray.DynamicArray!(fp.string.String) extraLibraries; /// Extra `-l` dynamic library names (beyond `libc.so.6`); owned.
	fp.dynarray.DynamicArray!(fp.string.String) definedAcrossUnits; /// External-linkage symbols defined by any TU in a multi-TU link; owned.
	fp.dynarray.DynamicArray!(fp.string.String) materializedExterns; /// Root-level external symbols already emitted into `rootBlock`; owned.
	fp.dynarray.DynamicArray!TypeCtorInstance typeCtorInstances; /// Memoized `comptime type` constructor instantiations; owned.
	fp.dynarray.DynamicArray!UnittestRecord unittests; /// Registered `unittest` / `comptime unittest` cases when `includeUnittests` is true; owned.
	doir.core.positions.Positions* positions = null; /// Shared DOIR position table for `language "doir" { ... }` parsing; borrowed.
	void* headerCachePtr = null; /// Opaque pointer to active `creek.headers.HeaderModuleCache` for macro-free `import <hdr.h>`; borrowed.
	const(char[])[] includeDirs; /// User `-I` include directories forwarded for `import <hdr.h>` / `import "hdr.h"`.
	const(char)[] currentSourcePath; /// Display path of the translation unit currently being lowered.
	fp.string.String preludeDir; /// Discovered DOIR prelude directory for mid-frontend `creek.comptime_eval`; owned.
	fp.string.String moduleRoot; /// Optional `--module-root` directory forwarded to `creek.comptime_eval`; owned.
	fp.string.String modulePrefix; /// Qualified DOIR namespace prefix when emitting a promoted header module; owned.
	fp.string.String errorMessage; /// First lowering error message; owned.
	creek.types.TypeId currentReturnType = creek.types.invalidType; /// Return type of the function currently being lowered.
	size_t tuIndex = 0; /// 0-based translation unit index during multi-TU compilation.
	size_t tuCount = 1; /// Total translation units compiled into `rootBlock`.
	size_t deferLoopFloor = 0; /// `loopStack` depth upon entering the innermost active `defer` body (`CK-DeferEscape`).
	size_t comptimeScopeFloor = 0; /// `scopes` depth upon entering `comptime { ... }` / `comptime expr`.
	uint nextTempId = 1; /// Monotonic counter for generated DOIR temporary names.
	uint nextScopeId = 1; /// Monotonic counter assigning unique ids to lexical `ScopeFrame`s.
	uint nextDeferId = 1; /// Monotonic counter assigning unique ids to `defer` bodies.
	uint activeDeferId = 0; /// Current `defer` body id (`0` outside any `defer`).
	uint nextDynamicLoopId = 1; /// Monotonic counter assigning unique ids to dynamic value-collecting loops.
	uint activeDynamicLoopId = 0; /// Current dynamic collecting loop id (`0` outside dynamic collecting loops).
	EmitMode mode = EmitMode.executable; /// Active target artifact mode.
	doir.core.comptime.ComptimeHost comptimeHost = doir.core.comptime.ComptimeHost.auto_; /// Active DOIR comptime host (`auto_`, `jit`, or `mizu`).
	bool includeUnittests = false; /// True during `creek test` builds (`CK-Unittest`); false omits all `unittest` blocks.
	bool inFunction = false; /// True while lowering a function body.
	bool inParameterizedFn = false; /// True while lowering a DOIR-specialized parameterized function body (`C-Specialize`).
	bool inComptimeExpr = false; /// True while lowering an expression inside a comptime-only context.
	bool emitPureComptime = false; /// True while emitting pure comptime DOIR values without `std.comptime_to_runtime`.
	bool blockTerminated = false; /// True after emitting a terminator (`return` / `jump_to`) in the current straight-line run.
	bool hasLibcHandle = false; /// True once `creek_libc` (`libc.so.6`) has been emitted at root scope.
	bool sawMain = false; /// True when `main` is defined in the translation unit.
	bool mainTakesArgs = false; /// True when `main` declares `(int argc, char **argv)`.
	bool unresolvedType = false; /// True when a candidate header referenced an undefined type (triggers textual fallback).
	bool bindHeaderExternsToLibc = false; /// True when a promoted header module targets an executable linking `libc.so.6`.
	bool forbidExternMaterialization = false; /// True while speculatively lowering a pure Tier 3 expression macro.
	bool failed = false; /// True when a fatal lowering or allocation error occurred.
}


// --- lifecycle ---------------------------------------------------------------

/// Initializes `state` over the shared ECRS `store`, DOIR `strings`, `grammar`, and session `types`.
/// Returns false on allocation refusal.
///
/// Params:
///   state = Emitter state to initialize.
///   store = Shared ECRS context.
///   strings = Shared DOIR string table.
///   grammar = Compiled Creek `libparse` grammar.
///   types = Session-wide C23 type table.
///   rootBlock = Target DOIR root block (or header namespace block).
///   mode = Target output mode (`executable`, `objectFile`, or `headerModule`).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(validateInvariants(state));
/// ---
bool initializeEmitState(ref EmitState state, ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref const creek.syntax.grammar.CreekGrammar grammar, ref creek.types.TypeTable types, doir.core.builders.BlockBuilder rootBlock, EmitMode mode) @trusted {
	assert(creek.types.validateInvariants(types), "type table must be valid");
	assert(rootBlock.block != ecrs.registry.invalidEntity, "root block must exist");

	free(state);
	state.store = &store;
	state.strings = &strings;
	state.grammar = &grammar;
	state.types = &types;
	state.rootBlock = rootBlock;
	state.typesBlock = rootBlock;
	state.activeBlock = rootBlock;
	state.mode = mode;
	NamespaceEntry rootNs;
	rootNs.doirBlock = rootBlock.block;
	NamespaceEntry doirNs;
	const doirName = fp.string.clone("doir");
	const doirFull = fp.string.clone("doir");
	if (doirName.isNull || doirFull.isNull) {
		if (!doirName.isNull) { auto owned = cast(fp.string.String) doirName.get; fp.string.free(owned); }
		if (!doirFull.isNull) { auto owned = cast(fp.string.String) doirFull.get; fp.string.free(owned); }
		free(state);
		return false;
	}
	doirNs.name = cast(fp.string.String) doirName.get;
	doirNs.fullPath = cast(fp.string.String) doirFull.get;
	doirNs.isDoirPassthrough = true;
	if (!fp.dynarray.pushBack(state.namespaces, rootNs) || !fp.dynarray.pushBack(state.namespaces, doirNs) || !pushScope(state) || !registerBuiltinCreekNamespaces(state)) {
		free(state);
		return false;
	}
	assert(validateInvariants(state), "initialized emit state satisfies invariants");
	return true;
}

private bool registerBuiltinCreekNamespaces(ref EmitState state) {
	immutable creekIdx = addBuiltinNamespace(state, 0, "creek", "creek");
	if (creekIdx == fp.pointer.notFound) return false;
	immutable targetIdx = addBuiltinNamespace(state, creekIdx, "target", "creek::target");
	immutable policyIdx = addBuiltinNamespace(state, creekIdx, "attr_policy", "creek::attr_policy");
	if (targetIdx == fp.pointer.notFound || policyIdx == fp.pointer.notFound) return false;
	immutable uintId = creek.types.builtinType(*state.types, creek.types.TypeKind.uint_);

	static immutable struct NamedConst { string name; uint value; }
	static immutable NamedConst[13] targetConsts = [
		NamedConst("function", cast(uint) creek.types.AttrTarget.function_),
		NamedConst("type", cast(uint) creek.types.AttrTarget.type_),
		NamedConst("field", cast(uint) creek.types.AttrTarget.field),
		NamedConst("enumerator", cast(uint) creek.types.AttrTarget.enumerator),
		NamedConst("variable", cast(uint) creek.types.AttrTarget.variable),
		NamedConst("param", cast(uint) creek.types.AttrTarget.param),
		NamedConst("type_alias", cast(uint) creek.types.AttrTarget.typeAlias),
		NamedConst("statement", cast(uint) creek.types.AttrTarget.statement),
		NamedConst("block", cast(uint) creek.types.AttrTarget.block),
		NamedConst("ns", cast(uint) creek.types.AttrTarget.ns),
		NamedConst("test", cast(uint) creek.types.AttrTarget.test),
		NamedConst("type_use", cast(uint) creek.types.AttrTarget.typeUse),
		NamedConst("any", cast(uint) creek.types.AttrTarget.any),
	];
	foreach (item; targetConsts)
		if (!addBuiltinUintConst(state, targetIdx, item.name, item.value, uintId)) return false;

	static immutable NamedConst[3] policyConsts = [
		NamedConst("unique", cast(uint) creek.types.AttrPolicy.unique),
		NamedConst("last_wins", cast(uint) creek.types.AttrPolicy.lastWins),
		NamedConst("repeatable", cast(uint) creek.types.AttrPolicy.repeatable),
	];
	foreach (item; policyConsts)
		if (!addBuiltinUintConst(state, policyIdx, item.name, item.value, uintId)) return false;
	return true;
}

private size_t addBuiltinNamespace(ref EmitState state, size_t parentIdx, const(char)[] leaf, const(char)[] fullPath) {
	NamespaceEntry entry;
	const leafCopy = fp.string.clone(leaf);
	const fullCopy = fp.string.clone(fullPath);
	if (leafCopy.isNull || fullCopy.isNull) {
		if (!leafCopy.isNull) { auto owned = cast(fp.string.String) leafCopy.get; fp.string.free(owned); }
		if (!fullCopy.isNull) { auto owned = cast(fp.string.String) fullCopy.get; fp.string.free(owned); }
		return fp.pointer.notFound;
	}
	entry.name = cast(fp.string.String) leafCopy.get;
	entry.fullPath = cast(fp.string.String) fullCopy.get;
	entry.parentIndex = parentIdx;
	entry.doirBlock = state.rootBlock.block;
	immutable index = fp.dynarray.size(state.namespaces);
	if (!fp.dynarray.pushBack(state.namespaces, entry)) {
		freeNamespaceEntry(entry);
		return fp.pointer.notFound;
	}
	return index;
}

private bool addBuiltinUintConst(ref EmitState state, size_t nsIdx, const(char)[] name, uint constantValue, creek.types.TypeId uintId) {
	SymbolEntry sym;
	const nameCopy = fp.string.clone(name);
	if (nameCopy.isNull) return false;
	sym.name = cast(fp.string.String) nameCopy.get;
	sym.typeId = uintId;
	sym.kind = SymbolKind.comptimeConstant;
	sym.constantValue = cast(long) constantValue;
	sym.isUnsignedConstant = true;
	sym.ownerNamespace = nsIdx;
	sym.doirMaterialized = true;
	return registerSymbolInto(state, state.namespaces[nsIdx].symbols, sym) !is null;
}

/// Returns the DOIR `BlockBuilder` receiving top-level declarations for the active namespace (`state.rootBlock` at global root).
///
/// Params:
///   state = Emitter state.
///
/// Returns: Active declaration `BlockBuilder`.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(targetDeclBlock(state).block == root.block);
/// ---
doir.core.builders.BlockBuilder targetDeclBlock(ref EmitState state) @trusted {
	if (state.currentNamespace != 0 && state.currentNamespace < fp.dynarray.size(state.namespaces)) {
		immutable nsBlock = state.namespaces[state.currentNamespace].doirBlock;
		if (nsBlock != ecrs.registry.invalidEntity)
			return doir.core.builders.BlockBuilder(state.store, nsBlock);
	}
	return state.rootBlock;
}

/// Releases all owned buffers and scope frames inside `state`.
///
/// Params:
///   state = Emitter state to release.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// EmitState state;
/// free(state);
/// assert(fp.dynarray.size(state.scopes) == 0);
/// ---
void free(ref EmitState state) {
	foreach (ref frame; fp.dynarray.slice(state.scopes))
		freeScopeFrame(frame);
	fp.dynarray.free(state.scopes);
	foreach (ref entry; fp.dynarray.slice(state.namespaces))
		freeNamespaceEntry(entry);
	fp.dynarray.free(state.namespaces);
	fp.dynarray.free(state.fieldEntities);
	foreach (ref frame; fp.dynarray.slice(state.loopStack))
		fp.string.free(frame.labelName);
	fp.dynarray.free(state.loopStack);
	clearGotoLabels(state);
	foreach (ref frame; fp.dynarray.slice(state.switchStack))
		fp.dynarray.free(frame.bindings);
	fp.dynarray.free(state.switchStack);
	foreach (ref lib; fp.dynarray.slice(state.extraLibraries))
		fp.string.free(lib);
	fp.dynarray.free(state.extraLibraries);
	foreach (ref sym; fp.dynarray.slice(state.definedAcrossUnits))
		fp.string.free(sym);
	fp.dynarray.free(state.definedAcrossUnits);
	foreach (ref sym; fp.dynarray.slice(state.materializedExterns))
		fp.string.free(sym);
	fp.dynarray.free(state.materializedExterns);
	foreach (ref inst; fp.dynarray.slice(state.typeCtorInstances)) {
		fp.string.free(inst.ctorName);
		fp.dynarray.free(inst.argTypes);
		fp.dynarray.free(inst.argValues);
	}
	fp.dynarray.free(state.typeCtorInstances);
	foreach (ref item; fp.dynarray.slice(state.unittests)) {
		fp.string.free(item.displayName);
		fp.string.free(item.runnerDoirName);
	}
	fp.dynarray.free(state.unittests);
	fp.string.free(state.preludeDir);
	fp.string.free(state.moduleRoot);
	fp.string.free(state.modulePrefix);
	fp.string.free(state.errorMessage);
	state = EmitState.init;
}

/// Releases owned strings inside one `HeaderExports` component.
///
/// Params:
///   exports = Header exports component to release.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// HeaderExports exports;
/// freeHeaderExports(exports);
/// assert(fp.dynarray.size(exports.symbols) == 0);
/// ---
void freeHeaderExports(ref HeaderExports exports) {
	foreach (ref item; fp.dynarray.slice(exports.typedefs))
		fp.string.free(item.name);
	fp.dynarray.free(exports.typedefs);
	foreach (ref item; fp.dynarray.slice(exports.tags))
		fp.string.free(item.name);
	fp.dynarray.free(exports.tags);
	foreach (ref item; fp.dynarray.slice(exports.symbols))
		freeSymbolEntry(item);
	fp.dynarray.free(exports.symbols);
	foreach (ref item; fp.dynarray.slice(exports.promotedExports)) {
		fp.string.free(item.name);
		fp.string.free(item.textValue);
		foreach (ref paramName; fp.dynarray.slice(item.macroParams))
			fp.string.free(paramName);
		fp.dynarray.free(item.macroParams);
	}
	fp.dynarray.free(exports.promotedExports);
	foreach (ref nsItem; fp.dynarray.slice(exports.namespaces)) {
		fp.string.free(nsItem.fullPath);
		foreach (ref td; fp.dynarray.slice(nsItem.typedefs)) fp.string.free(td.name);
		fp.dynarray.free(nsItem.typedefs);
		foreach (ref tg; fp.dynarray.slice(nsItem.tags)) fp.string.free(tg.name);
		fp.dynarray.free(nsItem.tags);
		foreach (ref sy; fp.dynarray.slice(nsItem.symbols)) freeSymbolEntry(sy);
		fp.dynarray.free(nsItem.symbols);
	}
	fp.dynarray.free(exports.namespaces);
	exports = HeaderExports.init;
}

/// Releases every `HeaderExports` component stored inside `store`.
///
/// Params:
///   store = Shared ECRS context.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// freeAllHeaderExports(store);
/// ---
void freeAllHeaderExports(ref ecrs.context.Context store) @trusted {
	foreach (entity; ecrs.context.entities(store)) {
		if (auto exports = ecrs.context.findForWriting!HeaderExports(store, entity))
			freeHeaderExports(*exports);
	}
}


// --- scope and symbol management ---------------------------------------------

/// Pushes a new nested lexical scope frame onto `state.scopes`.
///
/// Params:
///   state = Emitter state.
///
/// Returns: True on success, or false on scope depth overflow or allocation refusal.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// popScope(state);
/// ---
bool pushScope(ref EmitState state) {
	if (fp.dynarray.size(state.scopes) >= maxScopeDepth)
		return failEmit(state, "lexical scope nesting limit exceeded");
	ScopeFrame frame;
	frame.scopeId = state.nextScopeId++;
	return fp.dynarray.pushBack(state.scopes, frame);
}

/// Resets lexical scopes for the next translation unit `unitIndex` while preserving shared DOIR root state.
///
/// Params:
///   state = Emitter state.
///   unitIndex = 0-based index of the translation unit being entered.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(resetUnitScope(state, 1));
/// assert(state.tuIndex == 1);
/// ---
bool resetUnitScope(ref EmitState state, size_t unitIndex) {
	foreach (ref frame; fp.dynarray.slice(state.scopes))
		freeScopeFrame(frame);
	fp.dynarray.clear(state.scopes);
	state.tuIndex = unitIndex;
	state.currentNamespace = 0;
	state.activeBlock = state.rootBlock;
	state.inFunction = false;
	state.blockTerminated = false;
	return pushScope(state);
}

/// Records `name` as an external-linkage symbol defined by one of the translation units in a multi-TU build.
///
/// Params:
///   state = Emitter state.
///   name = External C symbol name.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(registerCrossUnitDef(state, "helper_api"));
/// assert(isDefinedAcrossUnits(state, "helper_api"));
/// ---
bool registerCrossUnitDef(ref EmitState state, const(char)[] name) {
	if (isDefinedAcrossUnits(state, name)) return true;
	const copy = fp.string.clone(name);
	if (copy.isNull) return failEmit(state, "out of memory recording cross-unit symbol");
	if (!fp.dynarray.pushBack(state.definedAcrossUnits, cast(fp.string.String) copy.get)) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
		return failEmit(state, "out of memory storing cross-unit symbol");
	}
	return true;
}

/// Returns true when `name` has an external-linkage definition in one of the translation units being linked together.
///
/// Params:
///   state = Emitter state.
///   name = External C symbol name.
///
/// Returns: True if defined across translation units.
///
/// Examples:
/// ---
/// EmitState state;
/// assert(!isDefinedAcrossUnits(state, "missing"));
/// ---
bool isDefinedAcrossUnits(ref const EmitState state, const(char)[] name) {
	foreach (ref entry; fp.dynarray.slice(state.definedAcrossUnits))
		if (fp.string.slice(entry) == name) return true;
	return false;
}

/// Pops and frees the innermost lexical scope frame on `state.scopes`.
///
/// Params:
///   state = Emitter state.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// popScope(state);
/// assert(fp.dynarray.size(state.scopes) == 0);
/// ---
void popScope(ref EmitState state) {
	immutable depth = fp.dynarray.size(state.scopes);
	assert(depth > 0, "cannot pop an empty scope stack");
	freeScopeFrame(state.scopes[depth - 1]);
	fp.dynarray.removeAt(state.scopes, depth - 1);
}

/// Binds typedef `name` to `typeId` and optional `qualifiers` in the innermost lexical scope.
///
/// Params:
///   state = Emitter state.
///   name = Typedef name.
///   typeId = Canonical C23 type id.
///   qualifiers = Carried `volatile` / `_Atomic` qualifiers on the typedef.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.types;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(registerTypedef(state, "my_int", creek.types.TypeId(7)));
/// assert(lookupTypedef(state, "my_int") == creek.types.TypeId(7));
/// ---
bool registerTypedef(ref EmitState state, const(char)[] name, creek.types.TypeId typeId, creek.types.PointerQualifiers qualifiers = creek.types.PointerQualifiers.none) {
	assert(fp.dynarray.size(state.scopes) > 0, "scope stack non-empty");
	if (fp.dynarray.size(state.scopes) == 1 && state.currentNamespace != 0 && state.currentNamespace < fp.dynarray.size(state.namespaces))
		return registerTypedefInto(state, state.namespaces[state.currentNamespace].typedefs, name, typeId, qualifiers);
	return registerTypedefInto(state, state.scopes[fp.dynarray.size(state.scopes) - 1].typedefs, name, typeId, qualifiers);
}

private bool registerTypedefInto(ref EmitState state, ref fp.dynarray.DynamicArray!TypedefEntry list, const(char)[] name, creek.types.TypeId typeId, creek.types.PointerQualifiers qualifiers) {
	foreach (ref item; fp.dynarray.slice(list)) {
		if (fp.string.slice(item.name) == name) {
			item.typeId = typeId;
			item.qualifiers = qualifiers;
			return true;
		}
	}
	const copy = fp.string.clone(name);
	if (copy.isNull) return failEmit(state, "out of memory registering typedef");
	if (!fp.dynarray.pushBack(list, TypedefEntry(cast(fp.string.String) copy.get, typeId, qualifiers))) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
		return failEmit(state, "out of memory storing typedef");
	}
	return true;
}

/// Looks up typedef `name` from innermost scope outward, returning `invalidType` if not a typedef.
///
/// Params:
///   state = Emitter state.
///   name = Identifier to query.
///
/// Returns: Matching `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.types;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(lookupTypedef(state, "missing") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupTypedef(ref const EmitState state, const(char)[] name) {
	if (fp.string.contains(name, "::"))
		return creek.emit_ns.lookupQualifiedTypedef(state, name);
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		const frame = &fp.dynarray.slice(state.scopes)[index - 1];
		foreach (ref item; fp.dynarray.slice(frame.typedefs))
			if (fp.string.slice(item.name) == name) return item.typeId;
		if (fp.dynarray.size(frame.usingBindings) > 0 || fp.dynarray.size(frame.usedNamespaces) > 0) {
			immutable viaUsing = creek.emit_ns.lookupFrameUsingTypedef(state, *frame, name);
			if (viaUsing != creek.types.invalidType) return viaUsing;
		}
	}
	if (fp.dynarray.size(state.namespaces) > 1)
		return creek.emit_ns.lookupNamespaceTypedef(state, name);
	return creek.types.invalidType;
}

/// Looks up carried `volatile`/`_Atomic` qualifiers for typedef `name` from innermost scope outward.
///
/// Params:
///   state = Emitter state.
///   name = Typedef identifier.
///
/// Returns: Stored `PointerQualifiers`, or `PointerQualifiers.none`.
///
/// Examples:
/// ---
/// static import creek.types;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(lookupTypedefQualifiers(state, "missing") == creek.types.PointerQualifiers.none);
/// ---
creek.types.PointerQualifiers lookupTypedefQualifiers(ref const EmitState state, const(char)[] name) {
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		const frame = &fp.dynarray.slice(state.scopes)[index - 1];
		foreach (ref item; fp.dynarray.slice(frame.typedefs))
			if (fp.string.slice(item.name) == name) return item.qualifiers;
	}
	return creek.types.PointerQualifiers.none;
}

/// Binds struct/union/enum tag `name` to `typeId` in the innermost scope.
///
/// Params:
///   state = Emitter state.
///   name = Tag identifier.
///   typeId = Canonical record or enum type id.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.types;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(registerTag(state, "Pair", creek.types.TypeId(16)));
/// assert(lookupTag(state, "Pair") == creek.types.TypeId(16));
/// ---
bool registerTag(ref EmitState state, const(char)[] name, creek.types.TypeId typeId) {
	assert(fp.dynarray.size(state.scopes) > 0, "scope stack non-empty");
	if (fp.dynarray.size(state.scopes) == 1 && state.currentNamespace != 0 && state.currentNamespace < fp.dynarray.size(state.namespaces))
		return registerTagInto(state, state.namespaces[state.currentNamespace].tags, name, typeId);
	return registerTagInto(state, state.scopes[fp.dynarray.size(state.scopes) - 1].tags, name, typeId);
}

private bool registerTagInto(ref EmitState state, ref fp.dynarray.DynamicArray!TagEntry list, const(char)[] name, creek.types.TypeId typeId) {
	foreach (ref item; fp.dynarray.slice(list)) {
		if (fp.string.slice(item.name) == name) {
			item.typeId = typeId;
			return true;
		}
	}
	const copy = fp.string.clone(name);
	if (copy.isNull) return failEmit(state, "out of memory registering tag");
	if (!fp.dynarray.pushBack(list, TagEntry(cast(fp.string.String) copy.get, typeId))) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
		return failEmit(state, "out of memory storing tag");
	}
	return true;
}

/// Looks up struct/union/enum tag `name` from innermost scope outward.
///
/// Params:
///   state = Emitter state.
///   name = Tag name.
///
/// Returns: Matching `TypeId`, or `creek.types.invalidType`.
///
/// Examples:
/// ---
/// static import creek.types;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(lookupTag(state, "None") == creek.types.invalidType);
/// ---
creek.types.TypeId lookupTag(ref const EmitState state, const(char)[] name) {
	if (fp.string.contains(name, "::"))
		return creek.emit_ns.lookupQualifiedTag(state, name);
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		const frame = &fp.dynarray.slice(state.scopes)[index - 1];
		foreach (ref item; fp.dynarray.slice(frame.tags))
			if (fp.string.slice(item.name) == name) return item.typeId;
		if (fp.dynarray.size(frame.usingBindings) > 0 || fp.dynarray.size(frame.usedNamespaces) > 0) {
			immutable viaUsing = creek.emit_ns.lookupFrameUsingTag(state, *frame, name);
			if (viaUsing != creek.types.invalidType) return viaUsing;
		}
	}
	if (fp.dynarray.size(state.namespaces) > 1)
		return creek.emit_ns.lookupNamespaceTag(state, name);
	return creek.types.invalidType;
}

/// Inserts or updates a symbol in the innermost scope (taking ownership of `entry` on success, freeing on failure).
///
/// Params:
///   state = Emitter state.
///   entry = Symbol descriptor to register.
///
/// Returns: Borrowed pointer to the stored `SymbolEntry`, or null on failure.
///
/// Examples:
/// ---
/// static import fp.string;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// SymbolEntry entry;
/// entry.name = fp.string.clone("x").get;
/// assert(registerSymbol(state, entry) !is null);
/// ---
SymbolEntry* registerSymbol(ref EmitState state, ref SymbolEntry entry) {
	assert(fp.dynarray.size(state.scopes) > 0, "scope stack non-empty");
	if (fp.dynarray.size(state.scopes) == 1 && state.currentNamespace != 0 && state.currentNamespace < fp.dynarray.size(state.namespaces)) {
		entry.ownerNamespace = state.currentNamespace;
		return registerSymbolInto(state, state.namespaces[state.currentNamespace].symbols, entry);
	}
	return registerSymbolInto(state, state.scopes[fp.dynarray.size(state.scopes) - 1].symbols, entry);
}

private SymbolEntry* registerSymbolInto(ref EmitState state, ref fp.dynarray.DynamicArray!SymbolEntry list, ref SymbolEntry entry) {
	const nameSlice = fp.string.slice(entry.name);
	foreach (index, ref existing; fp.dynarray.slice(list)) {
		if (fp.string.slice(existing.name) == nameSlice) {
			if (existing.doirMaterialized && !entry.doirMaterialized && !entry.isDefined) {
				freeSymbolEntry(entry);
				return &list[index];
			}
			freeSymbolEntry(existing);
			list[index] = entry;
			entry = SymbolEntry.init;
			return &list[index];
		}
	}
	if (!fp.dynarray.pushBack(list, entry)) {
		freeSymbolEntry(entry);
		cast(void) failEmit(state, "out of memory registering symbol");
		return null;
	}
	entry = SymbolEntry.init;
	return &list[fp.dynarray.size(list) - 1];
}

/// Looks up value or function symbol `name` from innermost scope outward.
///
/// Params:
///   state = Emitter state.
///   name = Symbol identifier.
///
/// Returns: Mutable borrowed pointer to the matching `SymbolEntry`, or null if undeclared.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(lookupSymbol(state, "unknown") is null);
/// ---
SymbolEntry* lookupSymbol(ref EmitState state, const(char)[] name) {
	if (fp.string.contains(name, "::"))
		return creek.emit_ns.lookupQualifiedSymbol(state, name);
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		auto frame = &state.scopes[index - 1];
		foreach (symIndex, ref item; fp.dynarray.slice(frame.symbols))
			if (fp.string.slice(item.name) == name) return &frame.symbols[symIndex];
		if (fp.dynarray.size(frame.usingBindings) > 0 || fp.dynarray.size(frame.usedNamespaces) > 0) {
			auto viaUsing = creek.emit_ns.lookupFrameUsingSymbol(state, *frame, name);
			if (viaUsing !is null || state.failed) return viaUsing;
		}
		if (index == 1 && state.currentNamespace != 0) {
			auto inNs = creek.emit_ns.lookupNamespaceSymbol(state, name);
			if (inNs !is null || state.failed) return inNs;
		}
	}
	if (fp.dynarray.size(state.namespaces) > 1 && state.currentNamespace == 0)
		return creek.emit_ns.lookupNamespaceSymbol(state, name);
	return null;
}

/// Returns the 0-based scope frame depth where `name` is declared, or `fp.pointer.notFound` if undeclared.
///
/// Params:
///   state = Emitter state.
///   name = Symbol identifier.
///
/// Returns: Scope depth index (`0` = file scope), or `fp.pointer.notFound`.
///
/// Examples:
/// ---
/// static import fp.pointer;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(lookupSymbolScopeDepth(state, "unknown") == fp.pointer.notFound);
/// ---
size_t lookupSymbolScopeDepth(ref const EmitState state, const(char)[] name) {
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		const frame = &fp.dynarray.slice(state.scopes)[index - 1];
		foreach (ref item; fp.dynarray.slice(frame.symbols))
			if (fp.string.slice(item.name) == name) return index - 1;
	}
	return fp.pointer.notFound;
}

/// Imports every typedef, tag, and symbol from a promoted header's `HeaderExports` into `state`'s file scope (deduping identical `extern` symbols).
///
/// Params:
///   state = Destination emitter state.
///   exports = Export summary of the promoted header module.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// HeaderExports empty;
/// assert(importHeaderExports(state, empty));
/// ---
bool importHeaderExports(ref EmitState state, ref const HeaderExports exports) {
	foreach (ref item; fp.dynarray.slice(exports.typedefs))
		if (!registerTypedef(state, fp.string.slice(item.name), item.typeId, item.qualifiers)) return false;
	foreach (ref item; fp.dynarray.slice(exports.tags))
		if (!registerTag(state, fp.string.slice(item.name), item.typeId)) return false;
	foreach (ref item; fp.dynarray.slice(exports.symbols)) {
		if (lookupSymbol(state, fp.string.slice(item.name)) !is null) continue;
		SymbolEntry copy;
		if (!cloneSymbolEntry(item, copy)) return failEmit(state, "out of memory importing header symbol");
		if (registerSymbol(state, copy) is null) return false;
	}
	return importExportedNamespaces(state, fp.dynarray.slice(exports.namespaces), 0);
}

/// Imports every typedef, tag, and symbol from a promoted header's `HeaderExports` into Creek namespace `targetNs` (`CK-Import`).
///
/// Params:
///   state = Destination emitter state.
///   exports = Export summary of the promoted header module.
///   targetNs = Destination namespace index in `state.namespaces`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// HeaderExports empty;
/// assert(importHeaderExportsIntoNamespace(state, empty, 0));
/// ---
bool importHeaderExportsIntoNamespace(ref EmitState state, ref const HeaderExports exports, size_t targetNs) {
	if (targetNs == 0 || targetNs >= fp.dynarray.size(state.namespaces))
		return importHeaderExports(state, exports);
	auto nsEntry = &state.namespaces[targetNs];
	foreach (ref item; fp.dynarray.slice(exports.typedefs))
		if (!registerTypedefInto(state, nsEntry.typedefs, fp.string.slice(item.name), item.typeId, item.qualifiers))
			return false;
	foreach (ref item; fp.dynarray.slice(exports.tags))
		if (!registerTagInto(state, nsEntry.tags, fp.string.slice(item.name), item.typeId))
			return false;
	foreach (ref item; fp.dynarray.slice(exports.symbols)) {
		SymbolEntry copy;
		if (!cloneSymbolEntry(item, copy)) return failEmit(state, "out of memory importing header symbol into namespace");
		if (registerSymbolInto(state, nsEntry.symbols, copy) is null) return false;
	}
	return importExportedNamespaces(state, fp.dynarray.slice(exports.namespaces), targetNs);
}

/// Captures all file-scope typedefs, tags, and symbols from `state` into `exports`.
///
/// Params:
///   state = Header emitter state at end of header lowering.
///   exports = Destination `HeaderExports` structure.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// HeaderExports exports;
/// scope(exit) freeHeaderExports(exports);
/// assert(captureFileExports(state, exports));
/// ---
bool captureFileExports(ref const EmitState state, ref HeaderExports exports) {
	assert(fp.dynarray.size(state.scopes) > 0, "file scope exists");
	const fileScope = &fp.dynarray.slice(state.scopes)[0];
	foreach (ref item; fp.dynarray.slice(fileScope.typedefs)) {
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull || !fp.dynarray.pushBack(exports.typedefs, TypedefEntry(cast(fp.string.String) copy.get, item.typeId, item.qualifiers))) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (ref item; fp.dynarray.slice(fileScope.tags)) {
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull || !fp.dynarray.pushBack(exports.tags, TagEntry(cast(fp.string.String) copy.get, item.typeId))) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (ref item; fp.dynarray.slice(fileScope.symbols)) {
		if (item.isStatic) continue;
		SymbolEntry copy;
		if (!cloneSymbolEntry(item, copy) || !fp.dynarray.pushBack(exports.symbols, copy)) {
			freeSymbolEntry(copy);
			return false;
		}
	}
	return captureNamespaceExports(state, exports);
}

private bool isBuiltinOrPassthroughNs(ref const EmitState state, size_t nsIndex) {
	const list = fp.dynarray.slice(state.namespaces);
	size_t cursor = nsIndex;
	size_t steps = 0;
	while (cursor > 0 && cursor < list.length && steps < 64) {
		if (list[cursor].isDoirPassthrough) return true;
		if (list[cursor].parentIndex == 0) {
			const rootName = fp.string.slice(list[cursor].name);
			return rootName == "creek" || rootName == "doir";
		}
		cursor = list[cursor].parentIndex;
		++steps;
	}
	return true;
}

private bool captureNamespaceExports(ref const EmitState state, ref HeaderExports exports) {
	const list = fp.dynarray.slice(state.namespaces);
	foreach (nsIndex; 1 .. list.length) {
		if (isBuiltinOrPassthroughNs(state, nsIndex)) continue;
		const nsEntry = &list[nsIndex];
		if (fp.string.size(nsEntry.fullPath) == 0) continue;
		ExportedNamespace exported;
		const pathCopy = fp.string.clone(fp.string.slice(nsEntry.fullPath));
		if (pathCopy.isNull) return false;
		exported.fullPath = cast(fp.string.String) pathCopy.get;
		if (!cloneNamespaceItems(*nsEntry, exported) || !fp.dynarray.pushBack(exports.namespaces, exported)) {
			freeExportedNamespace(exported);
			return false;
		}
	}
	return true;
}

private bool cloneNamespaceItems(ref const NamespaceEntry sourceNs, ref ExportedNamespace output) {
	foreach (ref item; fp.dynarray.slice(sourceNs.typedefs)) {
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull || !fp.dynarray.pushBack(output.typedefs, TypedefEntry(cast(fp.string.String) copy.get, item.typeId, item.qualifiers))) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (ref item; fp.dynarray.slice(sourceNs.tags)) {
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull || !fp.dynarray.pushBack(output.tags, TagEntry(cast(fp.string.String) copy.get, item.typeId))) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (ref item; fp.dynarray.slice(sourceNs.symbols)) {
		if (item.isStatic) continue;
		SymbolEntry copy;
		if (!cloneSymbolEntry(item, copy) || !fp.dynarray.pushBack(output.symbols, copy)) {
			freeSymbolEntry(copy);
			return false;
		}
	}
	return true;
}

private void freeExportedNamespace(ref ExportedNamespace item) {
	fp.string.free(item.fullPath);
	foreach (ref td; fp.dynarray.slice(item.typedefs)) fp.string.free(td.name);
	fp.dynarray.free(item.typedefs);
	foreach (ref tg; fp.dynarray.slice(item.tags)) fp.string.free(tg.name);
	fp.dynarray.free(item.tags);
	foreach (ref sy; fp.dynarray.slice(item.symbols)) freeSymbolEntry(sy);
	fp.dynarray.free(item.symbols);
	item = ExportedNamespace.init;
}

private bool importExportedNamespaces(ref EmitState state, const(ExportedNamespace)[] list, size_t baseNs) {
	foreach (ref item; list) {
		immutable destNs = ensureImportedNamespacePath(state, baseNs, fp.string.slice(item.fullPath));
		if (destNs == fp.pointer.notFound) return false;
		auto nsEntry = &state.namespaces[destNs];
		foreach (ref td; fp.dynarray.slice(item.typedefs))
			if (!registerTypedefInto(state, nsEntry.typedefs, fp.string.slice(td.name), td.typeId, td.qualifiers))
				return false;
		foreach (ref tg; fp.dynarray.slice(item.tags))
			if (!registerTagInto(state, nsEntry.tags, fp.string.slice(tg.name), tg.typeId))
				return false;
		foreach (ref sy; fp.dynarray.slice(item.symbols)) {
			SymbolEntry copy;
			if (!cloneSymbolEntry(sy, copy)) return failEmit(state, "out of memory importing namespaced header symbol");
			copy.ownerNamespace = destNs;
			if (registerSymbolInto(state, nsEntry.symbols, copy) is null) return false;
		}
	}
	return true;
}

private size_t ensureImportedNamespacePath(ref EmitState state, size_t baseNs, const(char)[] fullPath) {
	size_t cursor = baseNs;
	size_t pos = 0;
	while (pos < fullPath.length) {
		size_t sepPos = pos;
		while (sepPos + 1 < fullPath.length && !(fullPath[sepPos] == ':' && fullPath[sepPos + 1] == ':'))
			++sepPos;
		immutable end = (sepPos + 1 < fullPath.length && fullPath[sepPos] == ':' && fullPath[sepPos + 1] == ':') ? sepPos : fullPath.length;
		const segment = fullPath[pos .. end];
		if (segment.length > 0) {
			cursor = findOrAddImportedNamespace(state, cursor, segment);
			if (cursor == fp.pointer.notFound) return fp.pointer.notFound;
		}
		pos = end < fullPath.length ? end + 2 : fullPath.length;
	}
	return cursor;
}

private size_t findOrAddImportedNamespace(ref EmitState state, size_t parentIdx, const(char)[] segment) {
	foreach (index, ref existing; fp.dynarray.slice(state.namespaces)) {
		if (index != 0 && existing.parentIndex == parentIdx && fp.string.slice(existing.name) == segment)
			return index;
	}
	fp.string.String fullJoined;
	if (parentIdx == 0) {
		const copy = fp.string.clone(segment);
		if (copy.isNull) return fp.pointer.notFound;
		fullJoined = cast(fp.string.String) copy.get;
	} else {
		const joined = fp.string.joined(fp.string.slice(state.namespaces[parentIdx].fullPath), "::", segment);
		if (joined.isNull) return fp.pointer.notFound;
		fullJoined = cast(fp.string.String) joined.get;
	}
	scope(exit) fp.string.free(fullJoined);
	return addBuiltinNamespace(state, parentIdx, segment, fp.string.slice(fullJoined));
}


// --- DOIR IR emission helpers ------------------------------------------------

/// Records the first lowering error message and marks `state.failed = true`.
///
/// Params:
///   state = Emitter state.
///   message = Diagnostic text.
///
/// Returns: Always returns `false` for convenient early-return idioms.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(!failEmit(state, "boom"));
/// assert(state.failed);
/// ---
bool failEmit(ref EmitState state, const(char)[] message) {
	state.failed = true;
	if (fp.string.size(state.errorMessage) == 0) {
		const copy = fp.string.clone(message);
		if (!copy.isNull) state.errorMessage = cast(fp.string.String) copy.get;
	}
	return false;
}

/// Generates a unique interned DOIR identifier starting with `prefix`.
///
/// Params:
///   state = Emitter state.
///   prefix = Identifier prefix (such as `"_t"` or `"_lbl"`).
///
/// Returns: Interned `StringId`, or `doir.core.strings.refused` on refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(freshName(state, "_t") != doir.core.strings.refused);
/// ---
doir.core.strings.StringId freshName(ref EmitState state, const(char)[] prefix) {
	fp.string.String buffer;
	scope(exit) fp.string.free(buffer);
	if (!fp.string.concatenate(buffer, prefix) || !fp.string.numbers.appendUnsigned(buffer, state.nextTempId++))
		return doir.core.strings.refused;
	return doir.core.strings.intern(*state.strings, fp.string.slice(buffer));
}

/// Parses embedded `doir/creek.doir` into `state.store` and mounts its `creek` namespace at the front of `state.rootBlock`.
///
/// Params:
///   state = Emitter state.
///   positions = DOIR lexical position table.
///
/// Returns: True on success, or false on parse or allocation failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(mountCreekLibrary(state, positions));
/// ---
bool mountCreekLibrary(ref EmitState state, ref doir.core.positions.Positions positions) @trusted {
	const parsed = doir.core.parse.parse(*state.store, *state.strings, positions, creekDoirSource);
	if (parsed.isNull || parsed.get.errors != 0)
		return failEmit(state, "failed parsing embedded doir/creek.doir library");
	immutable parsedRoot = parsed.get.root;
	auto parsedBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, parsedRoot);
	if (parsedBlock is null) return failEmit(state, "embedded creek.doir produced empty root");
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) children;
	scope(exit) fp.dynarray.free(children);
	foreach (child; fp.dynarray.slice(parsedBlock.related))
		if (!fp.dynarray.pushBack(children, child)) return failEmit(state, "out of memory mounting creek.doir");
	foreach (child; fp.dynarray.slice(children)) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*state.store, child, doir.core.components.ast.Parent([state.rootBlock.block])))
			return failEmit(state, "out of memory reparenting creek.doir");
		if (!fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.store, state.rootBlock.block).related, child))
			return failEmit(state, "out of memory appending creek.doir");
	}
	cast(void) ecrs.context.removeEntity(*state.store, parsedRoot);
	return true;
}

/// Ensures `creek_libc` (`libc.so.6`) is emitted once at `state.rootBlock` in `executable` mode.
///
/// Params:
///   state = Emitter state.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(ensureLibcLibrary(state));
/// ---
bool ensureLibcLibrary(ref EmitState state) {
	if (state.hasLibcHandle || state.mode != EmitMode.executable) return true;
	immutable litName = doir.core.strings.intern(*state.strings, "_creek_libc_path");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
	immutable libcText = doir.core.strings.intern(*state.strings, "libc.so.6");
	if (doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(libcText)) == ecrs.registry.invalidEntity)
		return failEmit(state, "out of memory emitting libc path");

	immutable libName = doir.core.strings.intern(*state.strings, "_creek_libc");
	immutable libType = doir.core.strings.intern(*state.strings, "std.library");
	immutable loadCallee = doir.core.strings.intern(*state.strings, "std.load_library");
	immutable doir.core.strings.StringId[1] arguments = [litName];
	if (doir.core.builders.pushCall(state.rootBlock, libName, libType, loadCallee, arguments[]) == ecrs.registry.invalidEntity)
		return failEmit(state, "out of memory emitting std.load_library");
	state.hasLibcHandle = true;
	return true;
}

/// Lazily materializes an `extern` function or `extern` global declaration into DOIR when first referenced.
///
/// Params:
///   state = Emitter state.
///   symbol = Target symbol entry to materialize.
///
/// Returns: True on success, or false on failure or allocation refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.objectFile));
/// SymbolEntry entry;
/// entry.name = fp.string.clone("puts").get;
/// entry.doirName = fp.string.clone("puts").get;
/// entry.kind = SymbolKind.functionDecl;
/// immutable creek.types.TypeId[1] parameterTypes = [creek.types.makePointer(types, creek.types.builtinType(types, creek.types.TypeKind.char_))];
/// entry.typeId = creek.types.makeFunction(types, creek.types.builtinType(types, creek.types.TypeKind.int_), parameterTypes[], creek.types.VariadicKind.fixed);
/// assert(materializeExternSymbol(state, entry));
/// assert(entry.doirMaterialized);
/// freeSymbolEntry(entry);
/// ---
bool materializeExternSymbol(ref EmitState state, ref SymbolEntry symbol) {
	if (symbol.doirMaterialized) return true;
	if (symbol.kind != SymbolKind.functionDecl && symbol.kind != SymbolKind.externGlobal)
		return true;
	if (state.forbidExternMaterialization)
		return failEmit(state, "external symbol disallowed in pure expression macro");
	if (state.mode == EmitMode.executable && !ensureLibcLibrary(state)) return false;

	immutable targetType = symbol.kind == SymbolKind.externGlobal
		? creek.types.makePointer(*state.types, symbol.typeId)
		: symbol.typeId;
	immutable doirTypeName = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	if (doirTypeName == doir.core.strings.refused) return failEmit(state, "out of memory emitting extern type");

	immutable inNamespace = symbol.moduleBlock == ecrs.registry.invalidEntity
		&& symbol.ownerNamespace != 0
		&& symbol.ownerNamespace < fp.dynarray.size(state.namespaces);
	auto targetBlock = symbol.moduleBlock != ecrs.registry.invalidEntity
		? doir.core.builders.BlockBuilder(state.store, symbol.moduleBlock)
		: (inNamespace
			? doir.core.builders.BlockBuilder(state.store, state.namespaces[symbol.ownerNamespace].doirBlock)
			: state.rootBlock);
	const localNameText = (symbol.moduleBlock != ecrs.registry.invalidEntity || inNamespace)
		? fp.string.slice(symbol.name)
		: (fp.string.size(symbol.doirName) > 0 ? fp.string.slice(symbol.doirName) : fp.string.slice(symbol.name));
	const dedupKey = fp.string.size(symbol.doirName) > 0 ? fp.string.slice(symbol.doirName) : fp.string.slice(symbol.name);
	if (symbol.moduleBlock == ecrs.registry.invalidEntity) {
		if (isDefinedAcrossUnits(state, dedupKey) || isMaterializedExtern(state, dedupKey)) {
			symbol.doirMaterialized = true;
			return true;
		}
		if (!recordMaterializedExtern(state, dedupKey)) return false;
	}
	immutable symId = doir.core.strings.intern(*state.strings, localNameText);
	immutable declEntity = doir.core.builders.pushValueless(targetBlock, symId, doirTypeName);
	if (declEntity == ecrs.registry.invalidEntity)
		return failEmit(state, "out of memory emitting extern declaration");
	if ((symbol.moduleBlock != ecrs.registry.invalidEntity || inNamespace)
		&& !doir.core.builders.addFlags(*state.store, declEntity, doir.core.components.ast.Flags.Export))
		return failEmit(state, "out of memory marking export flag on extern declaration");

	if (!attachExternMetadata(state, targetBlock, symbol, symId, doirTypeName, localNameText, dedupKey, inNamespace))
		return false;
	symbol.doirMaterialized = true;
	return true;
}

private bool recordMaterializedExtern(ref EmitState state, const(char)[] dedupKey) {
	const copy = fp.string.clone(dedupKey);
	if (copy.isNull || !fp.dynarray.pushBack(state.materializedExterns, cast(fp.string.String) copy.get)) {
		if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
		return failEmit(state, "out of memory recording materialized extern");
	}
	return true;
}

private bool attachExternMetadata(ref EmitState state, doir.core.builders.BlockBuilder targetBlock, ref const SymbolEntry symbol, doir.core.strings.StringId symId, doir.core.strings.StringId doirTypeName, const(char)[] localNameText, const(char)[] dedupKey, bool inNamespace) {
	if (symbol.kind == SymbolKind.externGlobal && symbol.isThreadLocal) {
		immutable tlsCallee = doir.core.strings.intern(*state.strings, "std.static.thread_local");
		immutable doir.core.strings.StringId[1] tlsArgs = [symId];
		if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, doirTypeName, tlsCallee, tlsArgs[]) == ecrs.registry.invalidEntity)
			return failEmit(state, "out of memory marking extern thread_local");
	}
	if (fp.string.size(symbol.linkName) > 0 && fp.string.slice(symbol.linkName) != localNameText) {
		immutable linkLitName = freshName(state, "_c_sym_");
		immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
		immutable linkTextId = doir.core.strings.intern(*state.strings, fp.string.slice(symbol.linkName));
		if (doir.core.builders.pushConstant(targetBlock, linkLitName, cstrType, doir.core.components.ast.bytesConstant(linkTextId)) == ecrs.registry.invalidEntity)
			return failEmit(state, "out of memory emitting symbol rename literal");
		immutable renameCallee = doir.core.strings.intern(*state.strings, "std.functions.set_symbol_name");
		immutable doir.core.strings.StringId[2] renameArgs = [symId, linkLitName];
		if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, doirTypeName, renameCallee, renameArgs[]) == ecrs.registry.invalidEntity)
			return failEmit(state, "out of memory emitting set_symbol_name");
	} else if (symbol.moduleBlock == ecrs.registry.invalidEntity && !symbol.isUnmangled
		&& (inNamespace || symbol.methodRecordType != creek.types.invalidType)) {
		creek.emit_ns.DeclAttrInfo synthAttrs;
		immutable qualRef = doir.core.strings.intern(*state.strings, dedupKey);
		immutable entKind = symbol.kind == SymbolKind.externGlobal
			? creek.emit_ns.MangleEntityKind.variable_
			: creek.emit_ns.MangleEntityKind.function_;
		if (!creek.emit_ns.applyCxxSymbolMangling(state, qualRef, doirTypeName, fp.string.slice(symbol.name), symbol.typeId, symbol.ownerNamespace, symbol.methodRecordType, symbol.methodQuals, synthAttrs, entKind))
			return false;
	}
	if (state.mode == EmitMode.executable || (state.mode == EmitMode.headerModule && state.bindHeaderExternsToLibc)) {
		immutable libId = doir.core.strings.intern(*state.strings, "_creek_libc");
		immutable loadHook = symbol.kind == SymbolKind.externGlobal
			? doir.core.strings.intern(*state.strings, "std.static.load_from_library")
			: doir.core.strings.intern(*state.strings, "std.functions.load_from_library");
		immutable doir.core.strings.StringId[2] loadArgs = [libId, symId];
		if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, doirTypeName, loadHook, loadArgs[]) == ecrs.registry.invalidEntity)
			return failEmit(state, "out of memory emitting load_from_library");
	}
	return true;
}

/// Sign selector for integer literal emission.
enum SignKind : ubyte {
	positive, /// Non-negative integer literal.
	negative, /// Negative integer literal (`negativeIntegerConstant`).
}

/// Emits a comptime integer constant and crosses it into a runtime SSA value inside `state.activeBlock`.
///
/// Params:
///   state = Emitter state.
///   typeId = Canonical C23 integer type.
///   magnitude = Unsigned magnitude of the literal.
///   sign = Whether the literal carries a unary minus sign.
///
/// Returns: Interned DOIR SSA binding name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(emitRuntimeInteger(state, creek.types.builtinType(types, creek.types.TypeKind.int_), 7, SignKind.positive) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitRuntimeInteger(ref EmitState state, creek.types.TypeId typeId, ulong magnitude, SignKind sign) {
	immutable doirType = creek.types.ensureDoirType(*state.types, typeId, state.typesBlock, *state.strings);
	if (doirType == doir.core.strings.refused) return doir.core.strings.refused;
	immutable compName = freshName(state, "_ci_");
	immutable constantValue = sign == SignKind.negative
		? doir.core.components.ast.negativeIntegerConstant(magnitude)
		: doir.core.components.ast.integerConstant(magnitude);
	if (doir.core.builders.pushConstant(state.activeBlock, compName, doirType, constantValue) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	if (state.emitPureComptime) return compName;
	immutable runName = freshName(state, "_ri_");
	immutable cross = doir.core.strings.intern(*state.strings, "std.comptime_to_runtime");
	immutable doir.core.strings.StringId[1] arguments = [compName];
	if (doir.core.builders.pushCall(state.activeBlock, runName, doirType, cross, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return runName;
}

/// Emits a comptime floating-point constant and crosses it into a runtime SSA value inside `state.activeBlock`.
///
/// Params:
///   state = Emitter state.
///   typeId = Canonical C23 floating-point type (`float_`, `double_`, or `ldouble`).
///   value = IEEE-754 double value.
///   rawLiteral = Optional stripped decimal text for exact 80-bit `f80` parsing.
///
/// Returns: Interned DOIR SSA binding name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(emitRuntimeFloat(state, creek.types.builtinType(types, creek.types.TypeKind.double_), 1.5) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitRuntimeFloat(ref EmitState state, creek.types.TypeId typeId, double value, const(char)[] rawLiteral = null) {
	immutable doirType = creek.types.ensureDoirType(*state.types, typeId, state.typesBlock, *state.strings);
	if (doirType == doir.core.strings.refused) return doir.core.strings.refused;
	immutable compName = freshName(state, "_cf_");
	immutable rawId = rawLiteral.length > 0 ? doir.core.strings.intern(*state.strings, rawLiteral) : doir.core.strings.unnamed;
	if (doir.core.builders.pushConstant(state.activeBlock, compName, doirType, doir.core.components.ast.floatConstant(value, rawId)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	if (state.emitPureComptime) return compName;
	immutable runName = freshName(state, "_rf_");
	immutable cross = doir.core.strings.intern(*state.strings, "std.comptime_to_runtime");
	immutable doir.core.strings.StringId[1] arguments = [compName];
	if (doir.core.builders.pushCall(state.activeBlock, runName, doirType, cross, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return runName;
}

/// Emits a read-only C string literal at `state.rootBlock` and crosses its pointer into `state.activeBlock`.
///
/// Params:
///   state = Emitter state.
///   decodedText = Decoded UTF-8 bytes of the string literal (without quotes or NUL).
///
/// Returns: Interned runtime `std.byte_pointer` binding name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(emitRuntimeString(state, "hello\n") != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitRuntimeString(ref EmitState state, const(char)[] decodedText) {
	immutable litName = freshName(state, "_c_slit_");
	immutable slotName = freshName(state, "_c_sptr_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.c_string");
	immutable bytePtrType = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable textId = doir.core.strings.intern(*state.strings, decodedText);
	if (doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(textId)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable allocRo = doir.core.strings.intern(*state.strings, "std.static.allocate_read_only");
	immutable doir.core.strings.StringId[1] roArgs = [litName];
	if (doir.core.builders.pushCall(state.rootBlock, slotName, bytePtrType, allocRo, roArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	if (!state.inFunction || state.emitPureComptime) return slotName;
	immutable runName = freshName(state, "_rs_");
	immutable cross = doir.core.strings.intern(*state.strings, "std.comptime_to_runtime");
	immutable doir.core.strings.StringId[1] crossArgs = [slotName];
	if (doir.core.builders.pushCall(state.activeBlock, runName, bytePtrType, cross, crossArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return runName;
}

// bounded: 2 steps, at most one pointer-to-u64 hop before scalar conversion
/// Converts a runtime SSA value `sourceName` from `fromType` to `toType` following ISO C23 scalar/pointer conversion rules.
///
/// Params:
///   state = Emitter state.
///   sourceName = Interned DOIR SSA binding holding the input value.
///   fromType = Source canonical C23 type.
///   toType = Destination canonical C23 type.
///
/// Returns: Interned DOIR SSA binding of type `toType`, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable emitted = emitRuntimeInteger(state, intId, 3, SignKind.positive);
/// assert(emitConvert(state, emitted, intId, intId) == emitted);
/// ---
doir.core.strings.StringId emitConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType) {
	if (fromType == toType) return sourceName;
	immutable fromKind = creek.types.typeOf(*state.types, fromType).kind;
	immutable toKind = creek.types.typeOf(*state.types, toType).kind;
	if (toKind == creek.types.TypeKind.void_) return sourceName;

	immutable destDoirType = emitTypeName(state, toType);
	if (destDoirType == doir.core.strings.refused) return doir.core.strings.refused;

	if (fromKind == creek.types.TypeKind.doirType || toKind == creek.types.TypeKind.doirType)
		return emitDoirTypeConvert(state, sourceName, fromType, toType, destDoirType);
	if (fromKind == creek.types.TypeKind.typeParam || toKind == creek.types.TypeKind.typeParam)
		return emitUnaryCall(state, destDoirType, "creek.ops.poly_convert", sourceName);
	if (creek.types.isComplexKind(fromKind) || creek.types.isComplexKind(toKind))
		return emitComplexConvert(state, sourceName, fromType, toType);
	if (toKind == creek.types.TypeKind.bool_) {
		immutable flag = emitToU1(state, sourceName, fromType);
		if (flag == doir.core.strings.refused) return doir.core.strings.refused;
		return emitUnaryCall(state, destDoirType, "std.numbers.widen", flag);
	}
	if (fromKind == creek.types.TypeKind.pointer && toKind == creek.types.TypeKind.pointer)
		return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
	if (fromKind == creek.types.TypeKind.record && toKind == creek.types.TypeKind.record)
		return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
	if (fromKind == creek.types.TypeKind.array && toKind == creek.types.TypeKind.pointer)
		return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
	if (creek.types.isFloatKind(fromKind) || creek.types.isFloatKind(toKind))
		return emitUnaryCall(state, destDoirType, "std.numbers.float_convert", sourceName);
	if (fromKind == creek.types.TypeKind.pointer && creek.types.isIntegerKind(toKind)) {
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable asU64 = emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_ulong"), "std.reinterpret_bits", sourceName);
		return emitConvert(state, asU64, u64Id, toType);
	}
	if (creek.types.isIntegerKind(fromKind) && toKind == creek.types.TypeKind.pointer) {
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable asU64 = emitConvert(state, sourceName, fromType, u64Id);
		return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", asU64);
	}
	immutable fromBits = creek.types.scalarBits(fromKind);
	immutable toBits = creek.types.scalarBits(toKind);
	if (fromBits == toBits) return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
	if (fromBits < toBits) return emitUnaryCall(state, destDoirType, "std.numbers.widen", sourceName);
	return emitUnaryCall(state, destDoirType, "std.numbers.truncate", sourceName);
}

private doir.core.strings.StringId emitDoirTypeConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, doir.core.strings.StringId destDoirType) {
	const fromInfo = creek.types.typeOf(*state.types, fromType);
	const toInfo = creek.types.typeOf(*state.types, toType);
	if (fromInfo.kind == creek.types.TypeKind.doirType && toInfo.kind == creek.types.TypeKind.doirType)
		return fp.string.slice(fromInfo.doirName) == fp.string.slice(toInfo.doirName)
			? sourceName
			: emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
	if (fromInfo.kind == creek.types.TypeKind.doirType && creek.types.isIntegerKind(toInfo.kind)) {
		const fromDoir = fp.string.slice(fromInfo.doirName);
		if (fromDoir == "std.numbers.u1" || fromDoir == "machine.u1")
			return emitUnaryCall(state, destDoirType, "std.numbers.widen", sourceName);
		immutable toBits = creek.types.scalarBits(toInfo.kind);
		if (fromDoir == "std.pointer_sized" || fromDoir == "compiler.u64" || fromDoir == "compiler.pointer_sized" || fromDoir == "std.numbers.u64" || fromDoir == "std.numbers.i64") {
			if (toBits == 64) return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
			if (toBits < 64) return emitUnaryCall(state, destDoirType, "std.numbers.truncate", sourceName);
			return emitUnaryCall(state, destDoirType, "std.numbers.widen", sourceName);
		}
		return sourceName;
	}
	if (toInfo.kind == creek.types.TypeKind.doirType && creek.types.isIntegerKind(fromInfo.kind)) {
		const toDoir = fp.string.slice(toInfo.doirName);
		if (toDoir == "std.numbers.u1" || toDoir == "machine.u1")
			return emitToU1(state, sourceName, fromType);
		immutable fromBits = creek.types.scalarBits(fromInfo.kind);
		if (toDoir == "std.pointer_sized" || toDoir == "compiler.u64" || toDoir == "compiler.pointer_sized" || toDoir == "std.numbers.u64" || toDoir == "std.numbers.i64") {
			if (fromBits == 64) return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
			if (fromBits < 64) return emitUnaryCall(state, destDoirType, "std.numbers.widen", sourceName);
			return emitUnaryCall(state, destDoirType, "std.numbers.truncate", sourceName);
		}
		return sourceName;
	}
	return sourceName;
}

/// Converts a C scalar `sourceName` of type `typeId` into a DOIR `std.numbers.u1` truthiness flag (`val != 0`).
///
/// Params:
///   state = Emitter state.
///   sourceName = Interned runtime SSA value.
///   typeId = Scalar C23 type of `sourceName`.
///
/// Returns: Interned `std.numbers.u1` binding name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable emitted = emitRuntimeInteger(state, intId, 1, SignKind.positive);
/// assert(emitToU1(state, emitted, intId) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitToU1(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId typeId) {
	immutable u1Type = doir.core.strings.intern(*state.strings, "std.numbers.u1");
	immutable kind = creek.types.typeOf(*state.types, typeId).kind;
	if (kind == creek.types.TypeKind.doirType) {
		const dName = fp.string.slice(creek.types.typeOf(*state.types, typeId).doirName);
		if (dName == "std.numbers.u1" || dName == "machine.u1") return sourceName;
		if (dName == "std.pointer_sized" || dName == "compiler.u64" || dName == "compiler.pointer_sized")
			return emitUnaryCall(state, u1Type, "creek.ops.int_to_u1", sourceName);
		return sourceName;
	}
	if (creek.types.isComplexKind(kind)) {
		immutable elemType = creek.types.complexElementType(*state.types, typeId);
		immutable elemDoir = creek.types.ensureDoirType(*state.types, elemType, state.typesBlock, *state.strings);
		const realFn = complexOpName(kind, "real");
		const imagFn = complexOpName(kind, "imag");
		immutable rePart = emitUnaryCall(state, elemDoir, realFn, sourceName);
		immutable imPart = emitUnaryCall(state, elemDoir, imagFn, sourceName);
		immutable reBool = emitUnaryCall(state, u1Type, "creek.ops.float_to_u1", rePart);
		immutable imBool = emitUnaryCall(state, u1Type, "creek.ops.float_to_u1", imPart);
		return emitBinaryCall(state, u1Type, "std.logical_or", reBool, imBool);
	}
	if (state.emitPureComptime) {
		if (creek.types.isFloatKind(kind)) {
			immutable zeroF = emitRuntimeFloat(state, typeId, 0.0);
			return emitBinaryCall(state, u1Type, "std.float.is_not_equal", sourceName, zeroF);
		}
		immutable zeroI = emitRuntimeInteger(state, typeId, 0UL, SignKind.positive);
		return emitBinaryCall(state, u1Type, "std.integer.is_not_equal", sourceName, zeroI);
	}
	if (kind == creek.types.TypeKind.typeParam)
		return emitUnaryCall(state, u1Type, "creek.ops.poly_to_u1", sourceName);
	if (kind == creek.types.TypeKind.pointer)
		return emitUnaryCall(state, u1Type, "creek.ops.ptr_to_u1", sourceName);
	if (creek.types.isFloatKind(kind))
		return emitUnaryCall(state, u1Type, "creek.ops.float_to_u1", sourceName);
	return emitUnaryCall(state, u1Type, "creek.ops.int_to_u1", sourceName);
}

// bounded: `64`, emitting a DOIR type name either locally (when parameterized over `T`) or at root `typesBlock`
/// Returns the interned DOIR type name for `typeId`, emitting composite types depending on a `typeParam` into `state.activeBlock` so `T` stays in scope.
///
/// Params:
///   state = Emitter state.
///   typeId = Canonical C23/Creek type id.
///   depth = Recursion depth counter.
///
/// Returns: Interned DOIR type name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(emitTypeName(state, creek.types.builtinType(types, creek.types.TypeKind.int_)) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitTypeName(ref EmitState state, creek.types.TypeId typeId, size_t depth = 0) {
	if (depth >= 64) return doir.core.strings.refused;
	if (!creek.types.containsTypeParam(*state.types, typeId))
		return creek.types.ensureDoirType(*state.types, typeId, state.typesBlock, *state.strings);
	const entry = &creek.types.typeOf(*state.types, typeId);
	if (entry.kind == creek.types.TypeKind.typeParam)
		return doir.core.strings.intern(*state.strings, fp.string.slice(entry.doirName));
	immutable typeKeyword = doir.core.strings.intern(*state.strings, "type");
	if (entry.kind == creek.types.TypeKind.pointer) {
		immutable innerName = emitTypeName(state, entry.inner, depth + 1);
		if (innerName == doir.core.strings.refused) return doir.core.strings.refused;
		immutable localName = freshName(state, "_tp_ptr_");
		immutable doir.core.strings.StringId[1] arguments = [innerName];
		if (doir.core.builders.pushCall(state.activeBlock, localName, typeKeyword, doir.core.strings.intern(*state.strings, "std.types.pointer"), arguments[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return localName;
	}
	if (entry.kind == creek.types.TypeKind.array) {
		immutable innerName = emitTypeName(state, entry.inner, depth + 1);
		if (innerName == doir.core.strings.refused) return doir.core.strings.refused;
		immutable lenConst = freshName(state, "_tp_len_");
		immutable ptrSized = doir.core.strings.intern(*state.strings, "std.pointer_sized");
		if (doir.core.builders.pushConstant(state.activeBlock, lenConst, ptrSized, doir.core.components.ast.integerConstant(cast(ulong) entry.arraySize)) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		immutable localName = freshName(state, "_tp_arr_");
		immutable doir.core.strings.StringId[2] arguments = [innerName, lenConst];
		if (doir.core.builders.pushCall(state.activeBlock, localName, typeKeyword, doir.core.strings.intern(*state.strings, "std.types.array"), arguments[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return localName;
	}
	return creek.types.ensureDoirType(*state.types, typeId, state.typesBlock, *state.strings);
}

/// Ensures a `std.meta.entity_of(RecordType.fieldName)` declaration exists at root scope for `(recordId, fieldIndex)`.
///
/// Params:
///   state = Emitter state.
///   recordId = Complete record type id.
///   fieldIndex = 0-based field index inside `recordId`.
///
/// Returns: Interned `std.meta.entity` name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// immutable rec = creek.types.createRecord(types, creek.types.RecordKind.struct_, "S");
/// assert(creek.types.addRecordField(types, rec, "a", creek.types.builtinType(types, creek.types.TypeKind.int_)));
/// creek.types.markRecordComplete(types, rec);
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(ensureFieldEntity(state, rec, 0) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId ensureFieldEntity(ref EmitState state, creek.types.TypeId recordId, size_t fieldIndex) {
	foreach (ref cached; fp.dynarray.slice(state.fieldEntities))
		if (cached.recordId == recordId && cached.fieldIndex == fieldIndex) return cached.doirName;

	immutable recDoirName = creek.types.ensureDoirType(*state.types, recordId, state.typesBlock, *state.strings);
	if (recDoirName == doir.core.strings.refused) return doir.core.strings.refused;
	const fieldName = fp.string.slice(creek.types.typeOf(*state.types, recordId).fields[fieldIndex].name);
	const qualified = fp.string.joined(doir.core.strings.text(*state.strings, recDoirName), ".", fieldName);
	if (qualified.isNull) return doir.core.strings.refused;
	auto ownedQualified = cast(fp.string.String) qualified.get;
	scope(exit) fp.string.free(ownedQualified);

	immutable handleName = freshName(state, "_c_fld_");
	immutable entityType = doir.core.strings.intern(*state.strings, "std.meta.entity");
	immutable entityOfCallee = doir.core.strings.intern(*state.strings, "std.meta.entity_of");
	immutable qualifiedId = doir.core.strings.intern(*state.strings, fp.string.slice(ownedQualified));
	immutable doir.core.strings.StringId[1] arguments = [qualifiedId];
	if (doir.core.builders.pushCall(state.typesBlock, handleName, entityType, entityOfCallee, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	if (!fp.dynarray.pushBack(state.fieldEntities, FieldEntityCache(recordId, fieldIndex, handleName)))
		return doir.core.strings.refused;
	return handleName;
}

/// Looks up or lazily registers a function-local `goto` label `name` and returns its DOIR label id.
///
/// Params:
///   state = Emitter state.
///   name = C statement label identifier.
///
/// Returns: Interned DOIR label name, or `doir.core.strings.refused` on refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// immutable first = getOrCreateGotoLabel(state, "done");
/// assert(first != doir.core.strings.refused);
/// assert(getOrCreateGotoLabel(state, "done") == first);
/// ---
doir.core.strings.StringId getOrCreateGotoLabel(ref EmitState state, const(char)[] name) {
	foreach (ref existing; fp.dynarray.slice(state.gotoLabels))
		if (fp.string.slice(existing.name) == name) return existing.doirLabel;
	immutable labelId = freshName(state, "_goto_");
	if (labelId == doir.core.strings.refused) return doir.core.strings.refused;
	const copy = fp.string.clone(name);
	if (copy.isNull) return doir.core.strings.refused;
	auto owned = cast(fp.string.String) copy.get;
	NamedLabel entry;
	entry.name = owned;
	entry.doirLabel = labelId;
	if (!fp.dynarray.pushBack(state.gotoLabels, entry)) {
		fp.string.free(owned);
		return doir.core.strings.refused;
	}
	return labelId;
}

/// Pushes a loop, `switch`, or breakable block entry onto `state.loopStack` with optional `labelName`.
///
/// Params:
///   state = Emitter state.
///   target = Jump target configuration (`labelName` is cloned from `labelText`).
///   labelText = Optional Creek label text (empty when unlabeled).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// EmitState state;
/// scope(exit) free(state);
/// LoopTargets target;
/// target.kind = LoopKind.statementLoop;
/// assert(pushLoopTarget(state, target, "outer"));
/// popLoopTarget(state);
/// ---
bool pushLoopTarget(ref EmitState state, LoopTargets target, const(char)[] labelText = null) {
	target.labelName = fp.string.String.init;
	if (labelText.length > 0) {
		const copy = fp.string.clone(labelText);
		if (copy.isNull) return failEmit(state, "out of memory cloning loop label");
		target.labelName = cast(fp.string.String) copy.get;
	}
	if (!fp.dynarray.pushBack(state.loopStack, target)) {
		fp.string.free(target.labelName);
		return failEmit(state, "out of memory pushing loop target");
	}
	return true;
}

/// Pops and frees the innermost entry on `state.loopStack`.
///
/// Params:
///   state = Emitter state.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// LoopTargets target;
/// assert(pushLoopTarget(state, target, "blk"));
/// popLoopTarget(state);
/// ---
void popLoopTarget(ref EmitState state) {
	immutable depth = fp.dynarray.size(state.loopStack);
	assert(depth > 0, "cannot pop empty loop stack");
	fp.string.free(state.loopStack[depth - 1].labelName);
	fp.dynarray.removeAt(state.loopStack, depth - 1);
}

/// Marks `goto` label `name` as placed at the current scope, recording its defer and dynamic-loop context (`CK-DeferJump`).
///
/// Params:
///   state = Emitter state.
///   name = C statement label identifier.
///
/// Returns: True on success, or false on duplicate label or allocation refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// assert(getOrCreateGotoLabel(state, "done") != doir.core.strings.refused);
/// assert(markGotoLabelPlaced(state, "done"));
/// ---
bool markGotoLabelPlaced(ref EmitState state, const(char)[] name) {
	foreach (ref existing; fp.dynarray.slice(state.gotoLabels)) {
		if (fp.string.slice(existing.name) != name) continue;
		if (existing.placed) return failEmit(state, "duplicate `goto` label in function");
		existing.placed = true;
		existing.deferBodyId = state.activeDeferId;
		existing.dynamicLoopId = state.activeDynamicLoopId;
		return snapshotScopeDeferChain(state, existing.scopeChain);
	}
	return failEmit(state, "internal error: goto label missing");
}

/// Records a `goto` statement targeting `name` for defer and dynamic-loop validation at function exit (`CK-DeferJump`, `CK-DeferEscape`, `CK-LoopEscape`).
///
/// Params:
///   state = Emitter state.
///   name = Target C statement label identifier.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(recordGotoJump(state, "done"));
/// ---
bool recordGotoJump(ref EmitState state, const(char)[] name) {
	PendingGoto jump;
	const copy = fp.string.clone(name);
	if (copy.isNull) return failEmit(state, "out of memory recording goto jump");
	jump.targetName = cast(fp.string.String) copy.get;
	jump.deferBodyId = state.activeDeferId;
	jump.dynamicLoopId = state.activeDynamicLoopId;
	if (!snapshotScopeDeferChain(state, jump.scopeChain) || !fp.dynarray.pushBack(state.pendingGotos, jump)) {
		fp.string.free(jump.targetName);
		fp.dynarray.free(jump.scopeChain);
		return failEmit(state, "out of memory storing goto jump");
	}
	return true;
}

/// Validates every recorded `goto` in the active function against its placed target label (`CK-DeferJump`, `CK-DeferEscape`, `CK-LoopEscape`).
///
/// Params:
///   state = Emitter state at end of a function body.
///
/// Returns: True when every `goto` is valid, or false with diagnostic set on `state`.
///
/// Examples:
/// ---
/// EmitState state;
/// assert(validateFunctionGotos(state));
/// ---
bool validateFunctionGotos(ref EmitState state) {
	foreach (ref jump; fp.dynarray.slice(state.pendingGotos)) {
		const targetName = fp.string.slice(jump.targetName);
		const(NamedLabel)* target = null;
		foreach (ref candidate; fp.dynarray.slice(state.gotoLabels)) {
			if (fp.string.slice(candidate.name) == targetName) {
				target = &candidate;
				break;
			}
		}
		if (target is null || !target.placed)
			return failEmit(state, "`goto` targets an undeclared label");
		if (jump.deferBodyId != 0 && jump.deferBodyId != target.deferBodyId)
			return failEmit(state, "`goto` cannot escape a `defer` body (CK-DeferEscape)");
		if (jump.deferBodyId == 0 && target.deferBodyId != 0)
			return failEmit(state, "`goto` cannot jump into a `defer` body (CK-DeferJump)");
		if (jump.dynamicLoopId != target.dynamicLoopId)
			return failEmit(state, "`goto` cannot enter or exit a dynamic value-collecting loop (CK-LoopEscape)");
		if (!validateGotoDeferScopes(jump, *target))
			return failEmit(state, "`goto` cannot jump past a `defer` registration (CK-DeferJump)");
	}
	return true;
}

/// Returns true when any scope at or inside the innermost `switch` has an active `defer` registration (`CK-DeferJump`).
///
/// Params:
///   state = Emitter state.
///
/// Returns: True if placing a `case` or `default` here would jump past a `defer`.
///
/// Examples:
/// ---
/// EmitState state;
/// assert(!switchHasActiveDefer(state));
/// ---
bool switchHasActiveDefer(ref const EmitState state) {
	immutable swDepth = fp.dynarray.size(state.switchStack);
	if (swDepth == 0) return false;
	immutable start = state.switchStack[swDepth - 1].entryScopeDepth;
	const frames = fp.dynarray.slice(state.scopes);
	foreach (index; start .. frames.length)
		if (frames[index].deferCount > 0) return true;
	return false;
}

/// Releases and clears all `goto` labels and pending `goto` checks accumulated for the current function body.
///
/// Params:
///   state = Emitter state.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// EmitState state;
/// clearGotoLabels(state);
/// assert(fp.dynarray.size(state.gotoLabels) == 0);
/// ---
void clearGotoLabels(ref EmitState state) {
	foreach (ref entry; fp.dynarray.slice(state.gotoLabels)) {
		fp.string.free(entry.name);
		fp.dynarray.free(entry.scopeChain);
	}
	fp.dynarray.clear(state.gotoLabels);
	foreach (ref jump; fp.dynarray.slice(state.pendingGotos)) {
		fp.string.free(jump.targetName);
		fp.dynarray.free(jump.scopeChain);
	}
	fp.dynarray.clear(state.pendingGotos);
}

/// Finds the pre-assigned DOIR label for a `case` or `default` CST `label` entity in the innermost active `switch`.
///
/// Params:
///   state = Emitter state.
///   labelNode = CST `label` entity.
///
/// Returns: Interned DOIR label name, or `doir.core.strings.refused` if not registered.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.registry;
/// EmitState state;
/// assert(lookupSwitchLabel(state, ecrs.registry.invalidEntity) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId lookupSwitchLabel(ref const EmitState state, ecrs.registry.EntityId labelNode) {
	immutable depth = fp.dynarray.size(state.switchStack);
	if (depth == 0) return doir.core.strings.refused;
	foreach (ref binding; fp.dynarray.slice(state.switchStack[depth - 1].bindings))
		if (binding.labelNode == labelNode) return binding.doirLabel;
	return doir.core.strings.refused;
}

/// Takes the runtime function pointer address of `fnDoirName` (`FP-Address` via `std.functions.address`).
///
/// Params:
///   state = Emitter state.
///   fnDoirName = Interned DOIR function symbol name.
///   fnType = Canonical C23 function `TypeId`.
///
/// Returns: `EmittedValue` holding the runtime function pointer, or invalid on refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// immutable fnType = creek.types.makeFunction(types, creek.types.builtinType(types, creek.types.TypeKind.int_), null, creek.types.VariadicKind.fixed);
/// immutable addressVal = emitFunctionAddress(state, doir.core.strings.intern(strings, "f"), fnType);
/// assert(addressVal.valid);
/// ---
EmittedValue emitFunctionAddress(ref EmitState state, doir.core.strings.StringId fnDoirName, creek.types.TypeId fnType) {
	immutable ptrType = creek.types.makePointer(*state.types, fnType);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, ptrType, state.typesBlock, *state.strings);
	if (ptrDoir == doir.core.strings.refused) return EmittedValue.init;
	immutable compAddr = emitUnaryCall(state, ptrDoir, "std.functions.address", fnDoirName);
	if (compAddr == doir.core.strings.refused) return EmittedValue.init;
	if (!state.inFunction) return EmittedValue(compAddr, ptrType, false, false, true);
	immutable runAddr = emitUnaryCall(state, ptrDoir, "std.comptime_to_runtime", compAddr);
	return EmittedValue(runAddr, ptrType, false, false, runAddr != doir.core.strings.refused);
}

/// Emits a one-argument DOIR call into `state.activeBlock` returning a fresh SSA name.
///
/// Params:
///   state = Emitter state.
///   resultType = Interned DOIR result type name.
///   callee = DOIR callee path string.
///   argument = Single argument SSA name.
///
/// Returns: Fresh interned SSA result name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// immutable intType = doir.core.strings.intern(strings, "creek.types.c_int");
/// immutable emitted = emitRuntimeInteger(state, creek.types.builtinType(types, creek.types.TypeKind.int_), 5, SignKind.positive);
/// assert(emitUnaryCall(state, intType, "std.integer.negate", emitted) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitUnaryCall(ref EmitState state, doir.core.strings.StringId resultType, const(char)[] callee, doir.core.strings.StringId argument) {
	immutable name = freshName(state, "_t_");
	immutable calleeId = doir.core.strings.intern(*state.strings, callee);
	immutable doir.core.strings.StringId[1] arguments = [argument];
	if (doir.core.builders.pushCall(state.activeBlock, name, resultType, calleeId, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return name;
}

/// Emits a two-argument DOIR call into `state.activeBlock` returning a fresh SSA name.
///
/// Params:
///   state = Emitter state.
///   resultType = Interned DOIR result type name.
///   callee = DOIR callee path string.
///   first = First argument SSA name.
///   second = Second argument SSA name.
///
/// Returns: Fresh interned SSA result name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable intType = doir.core.strings.intern(strings, "creek.types.c_int");
/// immutable left = emitRuntimeInteger(state, intId, 1, SignKind.positive);
/// immutable right = emitRuntimeInteger(state, intId, 2, SignKind.positive);
/// assert(emitBinaryCall(state, intType, "std.integer.add", left, right) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitBinaryCall(ref EmitState state, doir.core.strings.StringId resultType, const(char)[] callee, doir.core.strings.StringId first, doir.core.strings.StringId second) {
	immutable name = freshName(state, "_t_");
	immutable calleeId = doir.core.strings.intern(*state.strings, callee);
	immutable doir.core.strings.StringId[2] arguments = [first, second];
	if (doir.core.builders.pushCall(state.activeBlock, name, resultType, calleeId, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return name;
}

/// Emits a three-argument DOIR call into `state.activeBlock` returning a fresh SSA name.
///
/// Params:
///   state = Emitter state.
///   resultType = Interned DOIR result type name.
///   callee = DOIR callee path string.
///   first = First argument SSA name.
///   second = Second argument SSA name.
///   third = Third argument SSA name.
///
/// Returns: Fresh interned SSA result name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import creek.syntax.grammar;
/// static import creek.types;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// creek.syntax.grammar.CreekGrammar grammar;
/// scope(exit) creek.syntax.grammar.free(grammar);
/// assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// auto root = doir.core.builders.createRoot(store);
/// EmitState state;
/// scope(exit) free(state);
/// assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable intType = doir.core.strings.intern(strings, "creek.types.c_int");
/// immutable one = emitRuntimeInteger(state, intId, 1, SignKind.positive);
/// assert(emitTernaryCall(state, intType, "std.atomics.store", one, one, doir.core.strings.intern(strings, "std.atomics.sequentially_consistent")) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitTernaryCall(ref EmitState state, doir.core.strings.StringId resultType, const(char)[] callee, doir.core.strings.StringId first, doir.core.strings.StringId second, doir.core.strings.StringId third) {
	immutable name = freshName(state, "_t_");
	immutable calleeId = doir.core.strings.intern(*state.strings, callee);
	immutable doir.core.strings.StringId[3] arguments = [first, second, third];
	if (doir.core.builders.pushCall(state.activeBlock, name, resultType, calleeId, arguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return name;
}

/// Returns the `creek.ops.complex_*` helper name for `complexKind` (`complexFloat`, `complexDouble`, or `complexLdouble`) and `operation` (`"make"`, `"real"`, `"imag"`, `"add"`, `"sub"`, `"mul"`, `"div"`).
///
/// Params:
///   complexKind = Complex `TypeKind`.
///   operation = Operation tag (`"make"`, `"real"`, `"imag"`, `"add"`, `"sub"`, `"mul"`, or `"div"`).
///
/// Returns: Static DOIR callee name slice.
///
/// Examples:
/// ---
/// static import creek.types;
/// assert(complexOpName(creek.types.TypeKind.complexDouble, "add") == "creek.ops.complex_add_d");
/// ---
const(char)[] complexOpName(creek.types.TypeKind complexKind, const(char)[] operation) @safe {
	if (complexKind == creek.types.TypeKind.complexFloat) {
		if (operation == "make") return "creek.ops.complex_make_f";
		if (operation == "real") return "creek.ops.complex_real_f";
		if (operation == "imag") return "creek.ops.complex_imag_f";
		if (operation == "add") return "creek.ops.complex_add_f";
		if (operation == "sub") return "creek.ops.complex_sub_f";
		if (operation == "mul") return "creek.ops.complex_mul_f";
		return "creek.ops.complex_div_f";
	}
	if (complexKind == creek.types.TypeKind.complexLdouble) {
		if (operation == "make") return "creek.ops.complex_make_ld";
		if (operation == "real") return "creek.ops.complex_real_ld";
		if (operation == "imag") return "creek.ops.complex_imag_ld";
		if (operation == "add") return "creek.ops.complex_add_ld";
		if (operation == "sub") return "creek.ops.complex_sub_ld";
		if (operation == "mul") return "creek.ops.complex_mul_ld";
		return "creek.ops.complex_div_ld";
	}
	if (operation == "make") return "creek.ops.complex_make_d";
	if (operation == "real") return "creek.ops.complex_real_d";
	if (operation == "imag") return "creek.ops.complex_imag_d";
	if (operation == "add") return "creek.ops.complex_add_d";
	if (operation == "sub") return "creek.ops.complex_sub_d";
	if (operation == "mul") return "creek.ops.complex_mul_d";
	return "creek.ops.complex_div_d";
}

/// Splices all canonical type declarations collected in `typesBlock` into `rootBlock` immediately after the mounted `creek` namespace (preserving `M-Lexical` visibility of `std.types.union` and `std.types.set_alignment_bits` before every function body).
///
/// Params:
///   store = Shared ECRS context.
///   rootBlock = Destination TU root block entity.
///   typesBlock = Detached block entity holding synthesized `_c_*` types (removed after splicing).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = doir.core.builders.createRoot(store);
/// auto typesBlk = doir.core.builders.createRoot(store);
/// assert(spliceTypesIntoRoot(store, root.block, typesBlk.block));
/// ---
bool spliceTypesIntoRoot(ref ecrs.context.Context store, ecrs.registry.EntityId rootBlock, ecrs.registry.EntityId typesBlock) @trusted {
	if (typesBlock == ecrs.registry.invalidEntity || typesBlock == rootBlock) return true;
	auto srcBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, typesBlock);
	auto dstBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, rootBlock);
	if (srcBlock is null || dstBlock is null) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) typeItems;
	scope(exit) fp.dynarray.free(typeItems);
	foreach (child; fp.dynarray.slice(srcBlock.related))
		if (!fp.dynarray.pushBack(typeItems, child)) return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) rootItems;
	scope(exit) fp.dynarray.free(rootItems);
	foreach (child; fp.dynarray.slice(dstBlock.related))
		if (!fp.dynarray.pushBack(rootItems, child)) return false;

	auto dstWrite = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, rootBlock);
	fp.dynarray.clear(dstWrite.related);
	immutable prefixCount = fp.dynarray.size(rootItems) > 0 ? 1 : 0;
	foreach (index; 0 .. prefixCount)
		if (!fp.dynarray.pushBack(dstWrite.related, rootItems[index])) return false;
	foreach (child; fp.dynarray.slice(typeItems)) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, child, doir.core.components.ast.Parent([rootBlock])))
			return false;
		if (!fp.dynarray.pushBack(dstWrite.related, child)) return false;
	}
	foreach (index; prefixCount .. fp.dynarray.size(rootItems))
		if (!fp.dynarray.pushBack(dstWrite.related, rootItems[index])) return false;
	cast(void) ecrs.context.removeEntity(store, typesBlock);
	return true;
}

/// Assigns valid preorder `LexicalPosition` keys and `SourceSpan`s to every entity under `rootBlock` (`C-Order`, `M-Lexical`).
///
/// Params:
///   store = Shared ECRS context.
///   positions = DOIR order-key table.
///   rootBlock = Root block entity to walk.
///   sourceLength = Length of the source text associated with `rootBlock`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.positions;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// auto root = doir.core.builders.createRoot(store);
/// assert(assignTreePositions(store, positions, root.block, 0));
/// ---
bool assignTreePositions(ref ecrs.context.Context store, ref doir.core.positions.Positions positions, ecrs.registry.EntityId rootBlock, size_t sourceLength) @trusted {
	if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(store, rootBlock, doir.core.components.source.LexicalPosition(doir.core.positions.root)))
		return false;
	if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(store, rootBlock, doir.core.components.source.SourceSpan(0, cast(uint) sourceLength)))
		return false;
	return assignChildrenPositions(store, positions, rootBlock, doir.core.positions.root, 0);
}

/// Releases owned strings inside one `SymbolEntry`.
///
/// Params:
///   entry = Symbol entry to release.
///
/// Examples:
/// ---
/// SymbolEntry entry;
/// freeSymbolEntry(entry);
/// assert(!entry.doirMaterialized);
/// ---
void freeSymbolEntry(ref SymbolEntry entry) {
	fp.string.free(entry.name);
	fp.string.free(entry.linkName);
	fp.string.free(entry.doirName);
	entry = SymbolEntry.init;
}

/// Checks structural invariants of `state`.
///
/// Params:
///   state = Emitter state to inspect.
///
/// Returns: True when `state` is either empty or holds a valid store and at least one scope frame.
///
/// Examples:
/// ---
/// EmitState state;
/// assert(validateInvariants(state));
/// ---
bool validateInvariants(ref const EmitState state) {
	if (state.store is null) return fp.dynarray.size(state.scopes) == 0;
	return state.strings !is null && state.grammar !is null && state.types !is null && fp.dynarray.size(state.scopes) > 0;
}


// --- helpers -----------------------------------------------------------------

private doir.core.strings.StringId emitComplexConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType) {
	immutable fromKind = creek.types.typeOf(*state.types, fromType).kind;
	immutable toKind = creek.types.typeOf(*state.types, toType).kind;
	immutable destDoir = creek.types.ensureDoirType(*state.types, toType, state.typesBlock, *state.strings);
	if (destDoir == doir.core.strings.refused) return doir.core.strings.refused;

	if (toKind == creek.types.TypeKind.bool_) {
		immutable flag = emitToU1(state, sourceName, fromType);
		if (flag == doir.core.strings.refused) return doir.core.strings.refused;
		return emitUnaryCall(state, destDoir, "std.numbers.widen", flag);
	}
	if (creek.types.isComplexKind(fromKind) && !creek.types.isComplexKind(toKind)) {
		immutable srcElem = creek.types.complexElementType(*state.types, fromType);
		immutable srcElemDoir = creek.types.ensureDoirType(*state.types, srcElem, state.typesBlock, *state.strings);
		immutable rePart = emitUnaryCall(state, srcElemDoir, complexOpName(fromKind, "real"), sourceName);
		return emitConvert(state, rePart, srcElem, toType);
	}
	immutable dstElem = creek.types.complexElementType(*state.types, toType);
	if (!creek.types.isComplexKind(fromKind)) {
		immutable reConv = emitConvert(state, sourceName, fromType, dstElem);
		immutable imZero = emitRuntimeFloat(state, dstElem, 0.0);
		return emitBinaryCall(state, destDoir, complexOpName(toKind, "make"), reConv, imZero);
	}
	immutable srcElem = creek.types.complexElementType(*state.types, fromType);
	immutable srcElemDoir = creek.types.ensureDoirType(*state.types, srcElem, state.typesBlock, *state.strings);
	immutable rePart = emitUnaryCall(state, srcElemDoir, complexOpName(fromKind, "real"), sourceName);
	immutable imPart = emitUnaryCall(state, srcElemDoir, complexOpName(fromKind, "imag"), sourceName);
	immutable reConv = emitConvert(state, rePart, srcElem, dstElem);
	immutable imConv = emitConvert(state, imPart, srcElem, dstElem);
	return emitBinaryCall(state, destDoir, complexOpName(toKind, "make"), reConv, imConv);
}

private bool snapshotScopeDeferChain(ref const EmitState state, ref fp.dynarray.DynamicArray!ScopeDeferSnap output) {
	fp.dynarray.clear(output);
	foreach (ref frame; fp.dynarray.slice(state.scopes)) {
		if (!fp.dynarray.pushBack(output, ScopeDeferSnap(frame.scopeId, frame.deferCount)))
			return false;
	}
	return true;
}

private bool validateGotoDeferScopes(ref const PendingGoto jump, ref const NamedLabel target) {
	const srcChain = fp.dynarray.slice(jump.scopeChain);
	foreach (ref dstSnap; fp.dynarray.slice(target.scopeChain)) {
		bool foundShared = false;
		foreach (ref srcSnap; srcChain) {
			if (srcSnap.scopeId != dstSnap.scopeId) continue;
			foundShared = true;
			if (dstSnap.deferCount > srcSnap.deferCount) return false;
			break;
		}
		if (!foundShared && dstSnap.deferCount > 0) return false;
	}
	return true;
}

private bool isMaterializedExtern(ref const EmitState state, const(char)[] name) {
	foreach (ref entry; fp.dynarray.slice(state.materializedExterns))
		if (fp.string.slice(entry) == name) return true;
	return false;
}

private void freeScopeFrame(ref ScopeFrame frame) {
	foreach (ref item; fp.dynarray.slice(frame.symbols))
		freeSymbolEntry(item);
	fp.dynarray.free(frame.symbols);
	foreach (ref item; fp.dynarray.slice(frame.typedefs))
		fp.string.free(item.name);
	fp.dynarray.free(frame.typedefs);
	foreach (ref item; fp.dynarray.slice(frame.tags))
		fp.string.free(item.name);
	fp.dynarray.free(frame.tags);
	foreach (ref item; fp.dynarray.slice(frame.nsAliases))
		fp.string.free(item.aliasName);
	fp.dynarray.free(frame.nsAliases);
	fp.dynarray.free(frame.usedNamespaces);
	foreach (ref item; fp.dynarray.slice(frame.usingBindings))
		fp.string.free(item.name);
	fp.dynarray.free(frame.usingBindings);
}

private void freeNamespaceEntry(ref NamespaceEntry entry) {
	fp.string.free(entry.name);
	fp.string.free(entry.fullPath);
	fp.string.free(entry.doirPath);
	foreach (ref item; fp.dynarray.slice(entry.symbols))
		freeSymbolEntry(item);
	fp.dynarray.free(entry.symbols);
	foreach (ref item; fp.dynarray.slice(entry.typedefs))
		fp.string.free(item.name);
	fp.dynarray.free(entry.typedefs);
	foreach (ref item; fp.dynarray.slice(entry.tags))
		fp.string.free(item.name);
	fp.dynarray.free(entry.tags);
	foreach (ref item; fp.dynarray.slice(entry.aliases))
		fp.string.free(item.aliasName);
	fp.dynarray.free(entry.aliases);
	fp.dynarray.free(entry.usedNamespaces);
	foreach (ref item; fp.dynarray.slice(entry.usingBindings))
		fp.string.free(item.name);
	fp.dynarray.free(entry.usingBindings);
}

private bool cloneSymbolEntry(ref const SymbolEntry source, ref SymbolEntry destination) {
	destination = SymbolEntry.init;
	destination.typeId = source.typeId;
	destination.constantValue = source.constantValue;
	destination.kind = source.kind;
	destination.attrSpec = source.attrSpec;
	destination.moduleBlock = source.moduleBlock;
	destination.isUnsignedConstant = source.isUnsignedConstant;
	destination.isStatic = source.isStatic;
	destination.isDefined = source.isDefined;
	destination.doirMaterialized = source.doirMaterialized;
	destination.vlaSizeName = source.vlaSizeName;
	destination.isVolatile = source.isVolatile;
	destination.isAtomic = source.isAtomic;
	destination.isThreadLocal = source.isThreadLocal;
	destination.isVla = source.isVla;
	destination.hasConstexprValue = source.hasConstexprValue;
	const nameCopy = fp.string.clone(fp.string.slice(source.name));
	const linkCopy = fp.string.clone(fp.string.slice(source.linkName));
	const doirCopy = fp.string.clone(fp.string.slice(source.doirName));
	if (nameCopy.isNull || linkCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!linkCopy.isNull) { auto owned = cast(fp.string.String) linkCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return false;
	}
	destination.name = cast(fp.string.String) nameCopy.get;
	destination.linkName = cast(fp.string.String) linkCopy.get;
	destination.doirName = cast(fp.string.String) doirCopy.get;
	return true;
}

// bounded: `doir.core.limits.maxNesting`, DOIR AST block tree depth
private bool assignChildrenPositions(ref ecrs.context.Context store, ref doir.core.positions.Positions positions, ecrs.registry.EntityId blockEntity, doir.core.positions.Position parentPos, size_t depth) @trusted {
	if (depth > doir.core.limits.maxNesting) return false;
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	if (block is null) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) children;
	scope(exit) fp.dynarray.free(children);
	foreach (child; fp.dynarray.slice(block.related))
		if (!fp.dynarray.pushBack(children, child)) return false;

	doir.core.positions.Position lastPos = doir.core.positions.end;
	foreach (child; fp.dynarray.slice(children)) {
		immutable pos = doir.core.positions.between(positions, parentPos, lastPos, doir.core.positions.end);
		if (pos == doir.core.positions.refused) return false;
		lastPos = pos;
		if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(store, child, doir.core.components.source.LexicalPosition(pos)))
			return false;
		if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(store, child, doir.core.components.source.SourceSpan(0, 0)))
			return false;
		if (!assignChildrenPositions(store, positions, child, pos, depth + 1)) return false;
	}
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Mounting embedded `doir/creek.doir` and assigning preorder lexical positions succeeds inside the shared store.
	static import creek.driver;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.strictC23), "grammar loads");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "types initialize");
	auto root = doir.core.builders.createRoot(store);
	EmitState state;
	scope(exit) free(state);
	assert(initializeEmitState(state, store, strings, grammar, types, root, EmitMode.executable), "emit state initializes");
	assert(mountCreekLibrary(state, positions), "creek.doir mounts into root block");
	assert(assignTreePositions(store, positions, root.block, 0), "tree positions assign cleanly");
}
