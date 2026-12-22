/// Shared-store DOIR emitter state, scoped C23 symbol tables, lazy `extern` materialization, and `doir/creek.doir` mounting (`CK-Store`, `CK-Library`).
module creek.emit_state;

static import creek.components.source;
static import creek.driver;
static import creek.emit_bitint;
static import creek.emit_cxx;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_operator;
static import creek.syntax.grammar;
static import creek.types;
static import diagnose;
static import diagnose.render;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.comptime;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.hashtable;
static import fp.io.library;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import parse.cst;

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

/// Dispatch strategy requested by `[[creek::switch_policy("...")]]` (`CK-Law7`).
enum SwitchPolicyKind : ubyte {
	auto_ = 0, /// Default compiler heuristic (jump table for dense integer switches, linear otherwise).
	jumpTable = 1, /// Prefer `std.jump_table` lowering whenever the switch has integer arms.
	binarySearch = 2, /// Lower integer switch arms via a balanced binary-search decision tree.
	linear = 3, /// Force sequential compare-and-branch dispatch (also used for `"constant_time"` / `"size"`).
}

/// Kind of a value or callable symbol stored in a Creek lexical scope.
enum SymbolKind : ubyte {
	localSlot, /// Stack-allocated local variable or parameter (`pointer(T)` slot in active function).
	ssaValue, /// Pure DOIR SSA local binding (`register const T name = init;`, non-addressable, usable with `compiler.assembler.pin_register`).
	globalSlot, /// File-scope defined static storage (`pointer(T)` allocated via `std.static.allocate`).
	externGlobal, /// External global object (`extern FILE *stdout;`, valueless `pointer(T)`).
	functionDecl, /// C function prototype or definition.
	enumConstant, /// Compile-time C enumerator integer constant.
	comptimeConstant, /// Promoted Tier-1 macro, `constexpr`, or `comptime` constant.
	comptimeParam, /// Unbound `comptime` scalar parameter inside a DOIR-specialized function (`N`).
	typeParam, /// Unbound `comptime type` / `auto type` parameter inside a DOIR-specialized function (`T`).
	typeConstructor, /// Creek `comptime type` function constructing concrete types (`Vec(T)`).
	templateFunction, /// CST-cached Creek function specializing per concrete call-site arguments (`auto`-return generics and `comptime char[]`).
	overloadSet, /// Compile-time DOIR `std.functions.overload_set` grouping multiple callable signatures (`CK-Overload`, `TF-Overload`).
	doirSymbol, /// Raw DOIR declaration exposed from `language "doir" { ... }` or `import`.
	taggedVariantCtor, /// Variant constructor symbol inside an `enum union` type-namespace (`CK-EnumUnion`).
	reflectionField, /// Compile-time field reflection handle bound by `constexpr for (auto f : creek::fields(T))` (`CK-Reflect`).
	reflectionEnum, /// Compile-time enumerator/variant reflection handle bound by `constexpr for (auto e : creek::enumerators(E))` (`CK-Reflect`).
	reflectionParam, /// Compile-time parameter reflection handle bound by `constexpr for (auto p : creek::parameters(fn))` (`CK-Reflect`).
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
	bool isConst = false; /// True when this lvalue is `const` / `constant` and may not be mutated (`CK-Mutability`).
	bool bindsLocalStorage = false; /// True when this value is a `function_reference` pointing at local storage or a lambda temporary (`CK-LambdaEscape`).
	size_t comptimeStringLen = 0; /// Known byte length when `typeId` is `TypeKind.comptimeString` or string literal (`CK-Comptime`, `CK-Slice`).
	doir.core.strings.StringId vlaCountName = doir.core.strings.unnamed; /// Runtime element-count SSA binding (`size_t`) when value names a local VLA (`CK-Slice`).
	doir.core.strings.StringId vlaSizeName = doir.core.strings.unnamed; /// Runtime byte-size SSA binding when value names a VLA or sub-VLA row.
	doir.core.strings.StringId[8] vlaDimCounts = [doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed]; /// Remaining runtime dimension lengths for multi-dimensional VLAs.
	creek.types.TypeId vlaElemType = creek.types.invalidType; /// Leaf element `TypeId` of a multi-dimensional VLA.
	ubyte vlaDimCount = 0; /// Number of active dimensions in `vlaDimCounts` (`0` = not a VLA).
	bool isStringLiteral = false; /// True when produced directly by a string literal (eligible for `const char[]` slice coercion).
	bool isRawDoirReturn = false; /// True when produced by an unconstrained `creek::doir::*` call (skip Creek int/float cast; let DOIR verify destination type).
	creek.types.CxxSpecialKind cxxSpecialKind = creek.types.CxxSpecialKind.none; /// C++ constructor/destructor role when value names a function symbol.
	bool isNoreturn = false; /// True when value names a `[[noreturn]]` / `_Noreturn` function symbol.
	uint defaultSetIndex = 0; /// 1-based index into `EmitState.fnParamDefaultSets` when value names a function with default arguments (`0` = none).
	bool isNullPtrConst = false; /// True when produced by an integer constant expression `0`, `(void *)0`, or `nullptr` (C23 §6.3.2.3).
	bool isNodiscard = false; /// True when produced by calling a `[[nodiscard]]` function or returning a `[[nodiscard]]` type.
	size_t paramPointerSlot = fp.pointer.notFound; /// Parameter slot index when this value holds a pointer derived from a tracked non-`const` member receiver (`-Wsuggest-const`).
	size_t paramPointeeSlot = fp.pointer.notFound; /// Parameter slot index when this lvalue aliases storage inside a tracked non-`const` member receiver (`-Wsuggest-const`).
	bool isVectorLane = false; /// True when this lvalue refers to one lane `v[i]` of a `creek::Vector(T, N)` local.
	doir.core.strings.StringId vectorSlotName = doir.core.strings.unnamed; /// Backing `pointer(Vector(T, N))` slot when `isVectorLane` is true.
	doir.core.strings.StringId vectorLaneIndex = doir.core.strings.unnamed; /// Evaluated `std.pointer_sized` lane index when `isVectorLane` is true.
	creek.types.TypeId vectorTypeId = creek.types.invalidType; /// Owning `TypeKind.vector_` id when `isVectorLane` is true.
	bool isMovedRvalue = false; /// True when produced by `creek::move(&x)` for `[[creek::move_only]]` / `[[creek::cxx::non_trivial]]` ownership transfer.
}

/// One symbol binding inside a lexical scope.
struct SymbolEntry {
	fp.string.String name; /// C source identifier; owned.
	fp.string.String linkName; /// Optional GNU `__asm__` linker symbol override (empty = `name`); owned.
	fp.string.String doirName; /// DOIR binding name (or qualified `creek_mod_*.sym`); owned.
	fp.string.String rootDoirName; /// Unqualified root-block DOIR entity name (e.g. `_c_nsf_N` or `_c_ov_N`) for `add_overload`; owned.
	fp.string.String comptimeStringVal; /// Decoded bytes for `comptime char[]` bindings (`hasStringConstant`); owned.
	fp.string.String cxxTemplateAlias; /// Optional explicit C++ template name from `[[creek::cxx::template("Name")]]`; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical C23 type of this symbol.
	long constantValue = 0; /// Integer value for `enumConstant` / `comptimeConstant`.
	double floatConstantValue = 0.0; /// Floating-point value for `comptimeConstant` when `hasFloatConstant`.
	creek.types.TypeId comptimeTypeVal = creek.types.invalidType; /// Concrete `TypeId` for `comptime type` aliases.
	creek.types.TypeId methodRecordType = creek.types.invalidType; /// Owning record `TypeId` when annotated with `[[creek::cxx::method(TYPE)]]`.
	creek.types.PointerQualifiers methodQuals = creek.types.PointerQualifiers.none; /// Receiver CV qualifiers copied from 1st runtime param of `[[creek::cxx::method(TYPE)]]`.
	creek.types.RefKind methodRefKind = creek.types.RefKind.pointer; /// Receiver ref-qualifier (`&` / `&&`) copied from 1st runtime param.
	creek.types.CxxSpecialKind cxxSpecialKind = creek.types.CxxSpecialKind.none; /// C++ constructor/destructor role (`[[creek::cxx::*]]`).
	int cxxVirtualSlot = -1; /// Vtable slot index from `[[creek::cxx::virtual(slot)]]`, or `-1` when non-virtual.
	size_t ownerNamespace = 0; /// Owning Creek namespace index (`0` = global root).
	size_t overloadSetIndex = fp.pointer.notFound; /// Index into `EmitState.overloadSets` when `kind == SymbolKind.overloadSet`.
	size_t lambdaTemplateIndex = fp.pointer.notFound; /// Index into `EmitState.lambdaTemplates` when `isLambdaTemplate` is true (`CK-Lambda`).
	size_t captureFieldIndex = 0; /// Field index inside `captureRecordType` when `isLambdaCapture` is true.
	creek.types.TypeId captureRecordType = creek.types.invalidType; /// Enclosing lambda env record when `isLambdaCapture` is true.
	doir.core.strings.StringId captureSelfName = doir.core.strings.unnamed; /// Interned `self` parameter pointer name inside a lambda body.
	doir.core.strings.StringId boundReceiverName = doir.core.strings.unnamed; /// Bound closure/functor address when this overload-set member captures a receiver (`CK-Lambda`).
	creek.types.TypeId boundReceiverType = creek.types.invalidType; /// Receiver record type when `hasBoundReceiver` is true.
	creek.types.TypeId reflectionOwnerType = creek.types.invalidType; /// Owning record/enum/function `TypeId` for reflection loop bindings (`CK-Reflect`).
	size_t reflectionIndex = 0; /// Physical field/variant/parameter index for reflection loop bindings (`CK-Reflect`).
	size_t reflectionLogicalIndex = 0; /// Logical 0-based index for reflection loop bindings (`CK-Reflect`).
	ecrs.registry.EntityId templateNode = ecrs.registry.invalidEntity; /// CST `function_definition` entity for `typeConstructor` / `templateFunction`.
	ecrs.registry.EntityId templateCstRoot = ecrs.registry.invalidEntity; /// Owning CST root entity for `templateNode`.
	ecrs.registry.EntityId doirDefEntity = ecrs.registry.invalidEntity; /// Root-level DOIR function declaration entity (for retroactive overload promotion).
	ecrs.registry.EntityId doirAliasEntity = ecrs.registry.invalidEntity; /// Namespace/type-block `export name : alias = ...` entity (for retroactive overload promotion).
	ecrs.registry.EntityId doirSymNameEntity = ecrs.registry.invalidEntity; /// Optional `set_symbol_name` call entity referencing this function.
	SymbolKind kind = SymbolKind.localSlot; /// Storage and linkage category.
	creek.types.AttrSpecInfo attrSpec; /// `[[creek::attribute(...)]]` metadata when this function is an active hook or type transformer.
	ecrs.registry.EntityId moduleBlock = ecrs.registry.invalidEntity; /// Owning header DOIR namespace block, or `invalidEntity` for TU root.
	doir.core.strings.StringId vlaSizeName = doir.core.strings.unnamed; /// Runtime byte-size SSA binding for VLA local arrays.
	doir.core.strings.StringId vlaCountName = doir.core.strings.unnamed; /// Runtime element-count SSA binding (`size_t`) for VLA local arrays (`CK-Slice`).
	doir.core.strings.StringId[8] vlaDimCounts = [doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed, doir.core.strings.unnamed]; /// Per-dimension runtime lengths (`size_t`) for 1D..8D local VLAs.
	creek.types.TypeId vlaElemType = creek.types.invalidType; /// Leaf element `TypeId` of this VLA (e.g. `int` for `int a[n][m]`, or `int[4]` for `int a[n][4]`).
	ubyte vlaDimCount = 0; /// Number of active dimensions in `vlaDimCounts` (`0` = not a VLA).
	doir.core.strings.StringId lazyAddressSlot = doir.core.strings.unnamed; /// Lazily materialized read-only static slot when `&x` is taken on a Creek `constexpr` scalar.
	bool isUnsignedConstant = false; /// True when `constantValue` is unsigned.
	bool hasFloatConstant = false; /// True when `floatConstantValue` holds a folded floating-point comptime value.
	bool hasStringConstant = false; /// True when `comptimeStringVal` holds a compile-time `char[]` slice (`CK-Comptime`).
	bool hasAutoReturn = false; /// True when `templateFunction` deduces its return type from its body (`CK-AutoFn`).
	bool isStatic = false; /// True when declared `static` (internal linkage).
	bool isStaticMethod = false; /// True when annotated with `[[creek::cxx::static_method]]` (`CK-Linkage`).
	bool isUnmangled = false; /// True when annotated with `[[creek::unmangled]]`.
	bool hasCustomLinkName = false; /// True when annotated with `[[creek::link_name("...")]]`.
	bool isLvalueReturn = false; /// True when annotated with `[[creek::lvalue]]` (`CK-Operator`).
	bool isConversionOp = false; /// True when declared as a conversion operator `operator TargetType` (`CK-Operator`).
	bool isDefined = false; /// True once a function body or global definition has been emitted.
	bool doirMaterialized = false; /// True once its DOIR declaration has been emitted.
	bool wasReferenced = false; /// True when an overload-set prototype member was referenced by a call (`CK-Overload`).
	bool isVolatile = false; /// True when declared with `volatile`.
	bool isAtomic = false; /// True when declared with `_Atomic`.
	bool isConst = false; /// True when declared `const` or defaulted under `always_const` (`CK-Mutability`).
	bool isThreadLocal = false; /// True when declared with `thread_local` / `_Thread_local`.
	bool isVla = false; /// True when this local slot holds a variable-length array base pointer.
	bool hasConstexprValue = false; /// True when this `constexpr` object also has a folded compile-time integer value.
	bool isConstexprObject = false; /// True when this static/global slot was declared `constexpr` and frozen read-only.
	bool isLambdaCapture = false; /// True when this local symbol resolves through a lambda environment `self` field (`CK-Lambda`).
	bool isRefCapture = false; /// True when a lambda capture field holds a pointer to an outer lvalue (`[&y]`).
	bool isLambdaTemplate = false; /// True when this `templateFunction` specializes a generic `auto`-param lambda (`CK-Lambda`).
	bool isFnRefBindingLocal = false; /// True when this local `creek::FunctionReference` points at local storage or a lambda temporary (`CK-LambdaEscape`).
	bool sliceBacksLocal = false; /// True when this local slice variable points into local stack/VLA storage (`CK-Slice`).
	bool hasBoundReceiver = false; /// True when this overload-set member binds a closure/functor receiver (`CK-Lambda`).
	bool boundReceiverConst = false; /// True when `boundReceiverName` points to a `constant` receiver.
	bool isCxxVirtual = false; /// True when annotated with `[[creek::cxx::virtual(slot)]]`.
	bool isCxxNoexcept = false; /// True when annotated with `[[creek::cxx::noexcept]]`.
	bool isCxxTemplateFn = false; /// True when a `comptime type` function carries `[[creek::cxx::template]]`.
	bool isMaybeUnused = false; /// True when a local carries `[[maybe_unused]]` / `[[gnu::unused]]` (suppresses RAII missing-defer warning).
	bool isNoreturn = false; /// True when a function carries `[[noreturn]]`, `_Noreturn`, or `[[gnu::noreturn]]`.
	bool isExported = false; /// True when declared `export` / `_Export` (or inside an `export`ed namespace/type) (`CK-Export`).
	bool isInlineOnly = false; /// True for a C99 `inline` (non-`static`, non-`extern`) definition without an external declaration in the TU.
	bool hasExternalDecl = false; /// True when a non-`inline` or `extern inline` declaration of this function appeared in the TU.
	bool isNodiscard = false; /// True when a function carries `[[nodiscard]]` or `[[gnu::warn_unused_result]]`.
	bool isDeprecated = false; /// True when a declaration carries `[[deprecated]]` or `[[gnu::deprecated]]`.
	bool isAliasDecl = false; /// True when a declaration carries `[[gnu::alias(...)]]` (defined in-TU as a linker alias).
	bool isMemberParam = false; /// True for a non-`const` pointer parameter of a member function tracked by `-Wsuggest-const`.
	bool pointeeMutated = false; /// True once the pointee of this pointer parameter is mutated or escaped as non-`const` (`-Wsuggest-const`).
	bool isMoved = false; /// True after `creek::move(&x)` transfers a `[[creek::move_only]]` local until reassigned.
	doir.core.strings.StringId reflectionOwnerDoirName = doir.core.strings.unnamed; /// Owning function DOIR symbol name for `creek::parameters(fn)` `.entity`.
	uint defaultSetIndex = 0; /// 1-based index into `EmitState.fnParamDefaultSets` (`0` = no default arguments, `F-Default`).
}

/// One typedef binding (`name -> TypeId`) inside a lexical scope.
struct TypedefEntry {
	fp.string.String name; /// Typedef identifier; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Underlying canonical C23 type.
	creek.types.PointerQualifiers qualifiers = creek.types.PointerQualifiers.none; /// Carried `volatile`/`_Atomic` qualifiers.
	bool isExported = false; /// True when declared `export` / `_Export` (`CK-Export`).
}

/// One struct/union/enum tag binding (`tag -> TypeId`) inside a lexical scope.
struct TagEntry {
	fp.string.String name; /// Tag identifier; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Canonical record or enum underlying type.
	bool isExported = false; /// True when declared `export` / `_Export` (`CK-Export`).
}

/// Snapshot of one lexical scope's id and active `defer` / VLA counts (`CK-DeferJump`).
struct ScopeDeferSnap {
	uint scopeId = 0; /// Unique monotonic id of the lexical scope frame.
	size_t deferCount = 0; /// Number of `defer` registrations active in that scope at snapshot time.
	size_t vlaCount = 0; /// Number of active local VLA declarations in that scope at snapshot time.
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
	creek.types.TypeId ownerTypeId = creek.types.invalidType; /// Owning `struct`/`union`/`enum` type id for type-namespaces (`CK-TypeNamespace`), or `invalidType`.
	ecrs.registry.EntityId doirBlock = ecrs.registry.invalidEntity; /// DOIR `namespace` or aggregate `Block` entity.
	fp.dynarray.DynamicArray!SymbolEntry symbols; /// Declared symbols inside this namespace; owned.
	fp.dynarray.DynamicArray!TypedefEntry typedefs; /// Typedefs and `using Alias = Type` inside this namespace; owned.
	fp.dynarray.DynamicArray!TagEntry tags; /// Struct/union/enum tags inside this namespace; owned.
	fp.hashtable.HashTable!uint symbolIndex; /// Lazy name-to-slot hash index for `symbols`; owned.
	fp.hashtable.HashTable!uint typedefIndex; /// Lazy name-to-slot hash index for `typedefs`; owned.
	fp.hashtable.HashTable!uint tagIndex; /// Lazy name-to-slot hash index for `tags`; owned.
	fp.dynarray.DynamicArray!NamespaceAlias aliases; /// Namespace aliases declared in this namespace; owned.
	fp.dynarray.DynamicArray!UsingBinding usingBindings; /// `using a::b::x;` declarations in this namespace; owned.
	bool isDoirPassthrough = false; /// True for built-in `doir::` and `import "mod.doir"` namespaces mapping `::` directly to DOIR `.` paths.
	bool isExported = false; /// True when declared `export namespace` or `export struct`/`union`/`enum` (`CK-Export`).
}

/// One lowered `unittest` or `comptime unittest` entry recorded for `creek test` execution (`CK-Unittest`).
struct UnittestRecord {
	fp.string.String displayName; /// Human-readable test name; owned.
	fp.string.String runnerDoirName; /// Zero-arg DOIR runner function returning failure count (`""` for `comptime unittest`); owned.
	bool isComptime = false; /// True for `comptime unittest` evaluated during DOIR comptime.
}

/// One compile-time overload set (`creek::overload_set` or implicitly overloaded function group, `CK-Overload`).
struct OverloadSetEntry {
	fp.string.String name; /// Source identifier of this overload set (empty for anonymous inline `creek::overload_set(...)`); owned.
	fp.string.String doirName; /// DOIR `std.functions.overload_set` declaration name in `ownerBlock` (or `rootBlock`); owned.
	size_t ownerNamespace = 0; /// Owning Creek namespace or type-namespace (`0` = global or local).
	ecrs.registry.EntityId ownerBlock = ecrs.registry.invalidEntity; /// DOIR block hosting DOIR `std.functions.create_overload_set` / `add_overload` calls.
	ecrs.registry.EntityId doirSetEntity = ecrs.registry.invalidEntity; /// DOIR entity of `std.functions.create_overload_set()`.
	fp.dynarray.DynamicArray!SymbolEntry members; /// Ordered member functions belonging to this overload set; owned.
	bool isExplicit = false; /// True for explicit `creek::overload_set`; false for implicit same-name overloading.
}

/// One lexical scope frame (file scope at depth 0, block/function scopes above).
struct ScopeFrame {
	fp.dynarray.DynamicArray!SymbolEntry symbols; /// Value and function bindings; owned.
	fp.dynarray.DynamicArray!TypedefEntry typedefs; /// Typedef bindings; owned.
	fp.dynarray.DynamicArray!TagEntry tags; /// Struct/union/enum tags; owned.
	fp.hashtable.HashTable!uint symbolIndex; /// Lazy name-to-slot hash index for `symbols`; owned.
	fp.hashtable.HashTable!uint typedefIndex; /// Lazy name-to-slot hash index for `typedefs`; owned.
	fp.hashtable.HashTable!uint tagIndex; /// Lazy name-to-slot hash index for `tags`; owned.
	fp.dynarray.DynamicArray!NamespaceAlias nsAliases; /// Local `namespace a = b;` bindings; owned.
	fp.dynarray.DynamicArray!UsingBinding usingBindings; /// Local `using a::b::x;` imports; owned.
	uint scopeId = 0; /// Unique monotonic identifier for this scope instance.
	size_t deferCount = 0; /// Number of `defer` statements registered in this lexical scope.
	size_t vlaCount = 0; /// Number of local VLA declarations active in this lexical scope.
}

/// Category of an automatically promoted header macro stored for DOIR replay (`PP-MacroPromote`).
enum PromotedExportKind : ubyte {
	intConstant, /// Tier 1 integer constant (`export NAME : T = val`).
	floatConstant, /// Tier 1 floating constant (`export NAME : T = val`).
	stringConstant, /// Tier 1 string literal constant (`export NAME : std.null_terminated_string = "..."`).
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
	creek.types.TypeId ownerTypeId = creek.types.invalidType; /// Owning `struct`/`union`/`enum` type id for type-namespaces (`CK-TypeNamespace`), or `invalidType`.
	bool isDoirPassthrough = false; /// True when re-exported from `export import "mod.doir"`.
	fp.string.String doirPath; /// Qualified DOIR path for re-exported passthrough namespace; owned.
	fp.dynarray.DynamicArray!TypedefEntry typedefs; /// Exported typedefs in this namespace; owned.
	fp.dynarray.DynamicArray!TagEntry tags; /// Exported struct/union/enum tags in this namespace; owned.
	fp.dynarray.DynamicArray!SymbolEntry symbols; /// Exported non-static symbols in this namespace; owned.
}

/// Visibility filter used by `captureFileExports` (`PP-Headers` vs `CK-Export`).
enum ExportFilter : ubyte {
	allNonStatic = 0, /// Export every non-`static` file-scope declaration (C `#include` and `.h` header promotion).
	exportedOnly = 1, /// Export only `export`-marked declarations (`.ck` / `.hk` module imports).
}

/// Export summary attached to a promoted header or Creek module entity in the shared ECRS store (`PP-Headers`, `CK-Export`).
struct HeaderExports {
	fp.dynarray.DynamicArray!TypedefEntry typedefs; /// Exported typedefs; owned.
	fp.dynarray.DynamicArray!TagEntry tags; /// Exported struct/union/enum tags; owned.
	fp.dynarray.DynamicArray!SymbolEntry symbols; /// Exported functions, extern globals, enums, and promoted constants; owned.
	fp.dynarray.DynamicArray!PromotedExport promotedExports; /// Promoted Tier 1–4 DOIR exports for on-disk cache replay; owned.
	fp.dynarray.DynamicArray!ExportedNamespace namespaces; /// Exported user-defined Creek namespaces and their contents; owned.
	fp.dynarray.DynamicArray!OverloadSetEntry overloadSets; /// Exported overload sets referenced by `symbols` / `namespaces`; owned.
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
	patternSwitch, /// Creek `=>` `switch` (unlabeled `break` forbidden `CK-SwitchBreak`; labeled `break` & `continue` skip past it).
	valueBlock, /// Labeled expression block supporting early `break label expr` (`CK-Block`).
}

/// Active loop, `switch`, or breakable block jump targets for `break` and `continue` lowering.
struct LoopTargets {
	doir.core.strings.StringId breakLabel = doir.core.strings.unnamed; /// Target label for `break`.
	doir.core.strings.StringId continueLabel = doir.core.strings.unnamed; /// Target label for `continue` (or iteration-yield label for collecting loops).
	fp.string.String labelName; /// Optional Creek loop/block label (`outer:`), empty when unlabeled; owned.
	doir.core.strings.StringId resultSlot = doir.core.strings.unnamed; /// Stack slot `pointer(resultType)` storing yielded `break`/`continue` values.
	creek.types.TypeId resultType = creek.types.invalidType; /// Yielded value type (element type for collecting loops).
	LoopKind kind = LoopKind.statementLoop; /// Enclosing control-flow construct category.
	size_t entryScopeDepth = 0; /// `state.scopes` length when this loop/block was entered.
	bool hasValueResult = false; /// True when `resultSlot` receives non-void values.
}

/// Named function-local `goto` label binding (`label:` -> DOIR `std.label` id).
struct NamedLabel {
	fp.string.String name; /// C label identifier; owned.
	doir.core.strings.StringId doirLabel = doir.core.strings.unnamed; /// Interned DOIR label name.
	fp.dynarray.DynamicArray!ScopeDeferSnap scopeChain; /// Enclosing scope defer counts when placed (`CK-DeferJump`); owned.
	uint deferBodyId = 0; /// Active `defer` body id when placed (`0` outside `defer`).
	bool placed = false; /// True once `std.place_label` has been emitted for this label.
}

/// Recorded `goto` jump site validated against its target `NamedLabel` at function exit (`CK-DeferJump`, `CK-DeferEscape`).
struct PendingGoto {
	fp.string.String targetName; /// Target C label identifier; owned.
	fp.dynarray.DynamicArray!ScopeDeferSnap scopeChain; /// Enclosing scope defer counts at the `goto` site; owned.
	uint deferBodyId = 0; /// Active `defer` body id at the `goto` site (`0` outside `defer`).
}

/// Mapping from a `case` / `default` CST `label` entity to its pre-assigned DOIR label inside an active `switch`.
struct SwitchCaseBinding {
	ecrs.registry.EntityId labelNode = ecrs.registry.invalidEntity; /// CST `label` entity inside the switch body.
	doir.core.strings.StringId doirLabel = doir.core.strings.unnamed; /// Interned DOIR label name placed at this case.
}

/// Memoized instantiation of a `comptime type` constructor function (`Vec(int) -> TypeId`, `TF-Local`).
struct TypeCtorInstance {
	ecrs.registry.EntityId templateNode = ecrs.registry.invalidEntity; /// Source CST `function_definition` entity of the `constexpr type` constructor.
	fp.string.String ctorName; /// Constructor function identifier; owned.
	fp.dynarray.DynamicArray!(creek.types.TypeId) argTypes; /// Type argument `TypeId`s (`invalidType` for value args); owned.
	fp.dynarray.DynamicArray!long argValues; /// Integer value arguments parallel to `argTypes`; owned.
	creek.types.TypeId resultType = creek.types.invalidType; /// Memoized resulting canonical `TypeId`.
}

/// Memoized concrete specialization of a CST-cached Creek `templateFunction` (`CK-AutoFn`, `comptime char[]`).
struct TemplateFnInstance {
	ecrs.registry.EntityId templateNode = ecrs.registry.invalidEntity; /// Source CST `function_definition` entity.
	fp.string.String specKey; /// Canonical argument-tuple specialization key; owned.
	fp.string.String doirName; /// Emitted concrete DOIR function identifier; owned.
	creek.types.TypeId concreteFnType = creek.types.invalidType; /// Concrete specialized function `TypeId`.
}

/// Active `switch` statement pre-scanned label map.
struct SwitchFrame {
	fp.dynarray.DynamicArray!SwitchCaseBinding bindings; /// Case and default label bindings for this switch; owned.
	size_t entryScopeDepth = 0; /// `state.scopes` length on entry to the `switch` body (`CK-DeferJump`).
}

/// One captured variable descriptor retained for specializing generic `auto`-parameter lambdas (`CK-Lambda`).
struct LambdaCaptureDesc {
	fp.string.String name; /// Local capture identifier visible inside the lambda body; owned.
	creek.types.TypeId valueType = creek.types.invalidType; /// Value type (or pointee type when `isRef` is true).
	size_t fieldIndex = 0; /// Field index inside the synthesized lambda environment record.
	bool isRef = false; /// True for pointer-backed `[&y]` captures.
	bool isConst = false; /// True when the capture binding is `const` / `constant` inside the body.
}

/// Retained CST and capture context for a generic `auto`-parameter lambda (`CK-Lambda`).
struct LambdaTemplateInfo {
	ecrs.registry.EntityId lambdaNode = ecrs.registry.invalidEntity; /// Source `lambda_expression` CST entity.
	ecrs.registry.EntityId cstRoot = ecrs.registry.invalidEntity; /// Owning CST root entity.
	creek.types.TypeId envType = creek.types.invalidType; /// Synthesized closure environment record `TypeId`.
	creek.types.TypeId explicitReturnType = creek.types.invalidType; /// Explicit leading return type, or `invalidType` if deduced.
	fp.string.String selfName; /// Optional self-recursion name (`[] Ret self(...)`); owned.
	fp.dynarray.DynamicArray!LambdaCaptureDesc captures; /// Captured variable bindings in source order; owned.
	size_t ownerNamespace = 0; /// Enclosing namespace where the lambda was created.
	bool isMutable = false; /// True when receiver is `Env *` (mutating closure).
	bool isComptime = false; /// True when declared `constexpr [...]`.
}

/// Memoized canonical `creek::function_reference(Ret(Params...) [mutable])` record type (`CK-FnRef`).
struct FnRefCacheEntry {
	creek.types.TypeId fnSigType = creek.types.invalidType; /// Canonical `Ret(Params...)` `TypeKind.function_` signature.
	creek.types.TypeId recordType = creek.types.invalidType; /// Synthesized `{ env, thunk }` record `TypeId`.
	bool isMutable = false; /// True for the `mutable` variant (`void *env`).
}

/// Memoized stateless thunk synthesized to bind a callable to a `creek::function_reference` (`CK-FnRef`).
struct FnRefThunkEntry {
	fp.string.String key; /// Canonical `(sourceKind, sourceId, targetFnRefType)` deduplication key; owned.
	fp.string.String thunkDoirName; /// Emitted static DOIR thunk function identifier; owned.
}

/// Cached synthesized closure environment for one `(lambdaNode, cstRoot, fnInstanceId)` site so `auto` deduction, type inference, and emission share the exact same `TypeId` (`CK-Lambda`).
struct LambdaSiteCacheEntry {
	ecrs.registry.EntityId lambdaNode = ecrs.registry.invalidEntity; /// Source `lambda_expression` CST entity.
	ecrs.registry.EntityId cstRoot = ecrs.registry.invalidEntity; /// Owning CST root entity.
	uint fnInstanceId = 0; /// Enclosing function instantiation id (`0` at file scope).
	creek.types.TypeId envType = creek.types.invalidType; /// Synthesized closure environment record `TypeId`.
	fp.dynarray.DynamicArray!LambdaCaptureDesc captures; /// Ordered captures matching the fields of `envType`; owned.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) initExprNodes; /// Optional init-capture RHS CST nodes parallel to `captures` (`invalidEntity` when plain capture); owned.
	bool operatorEmitted = false; /// True once the concrete `operator()` body has been emitted into `rootBlock`.
}

/// Queued caller-side destructor call for a by-value `[[creek::cxx::non_trivial]]` call argument (`!machine.cxx_abi.callee_destroys_params`).
struct NonTrivialDtorCleanup {
	doir.core.strings.StringId slotPtr = doir.core.strings.unnamed; /// Pointer to the moved or spilled parameter storage slot.
	creek.types.TypeId recordType = creek.types.invalidType; /// Record `TypeId` whose `[[creek::cxx::destructor]]` runs after the call.
}

/// Enclosing function metadata saved while emitting a function body for C++ §5.1.7 / MSVC lambda mangling (`CK-Lambda`).
struct EnclosingFnInfo {
	fp.string.String cName; /// Unqualified C/Creek function name; owned.
	creek.types.TypeId fnType = creek.types.invalidType; /// Canonical function `TypeId`.
	size_t ownerNamespace = 0; /// Owning Creek namespace index.
	creek.types.TypeId methodRecord = creek.types.invalidType; /// Owning record type when member function, else `invalidType`.
	creek.types.PointerQualifiers selfQuals = creek.types.PointerQualifiers.none; /// Receiver CV qualifiers for member functions.
	bool isInline = false; /// True when enclosing function is declared `inline`.
	bool isStatic = false; /// True when enclosing function is declared `static`.
	bool isUnmangled = false; /// True when enclosing function has `[[creek::unmangled]]`.
}

/// Active tracked local variable of a `[[creek::cxx::destructor]]` type for explicit-RAII missing-`defer` warnings (`CK-CxxRaii`).
struct TrackedRaiiLocal {
	fp.string.String name; /// Local variable identifier; owned.
	creek.types.TypeId typeId = creek.types.invalidType; /// Record/array type requiring destruction.
	size_t scopeDepth = 0; /// Lexical `state.scopes` depth at declaration time.
	bool hasDeferDestroy = false; /// True once a `defer` in the declaring scope destroys this local.
	bool destroyedOnCurrentPath = false; /// True once explicitly destroyed on the current control-flow path.
	bool transferredOut = false; /// True on `return x`, move-out to `[[creek::cxx::rvalue_reference]]` / `creek::move`, or `[[maybe_unused]]`.
	bool warned = false; /// Prevents duplicate warnings for the same local variable.
}

/// One loaded `-l` dynamic library mapped to a root-level DOIR `std.library` handle.
struct ExtraLibHandle {
	fp.string.String soname; /// Shared object name or path passed to `std.load_library`; owned.
	fp.string.String doirHandleName; /// Root-level DOIR handle identifier (`_creek_lib_<N>`); owned.
	fp.io.library.Library* loadedHandle = null; /// Compile-time host handle used to probe symbol membership; owned.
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
	fp.dynarray.DynamicArray!(fp.string.String) libraryDirs; /// Extra `-L` dynamic library search directories; owned.
	fp.dynarray.DynamicArray!ExtraLibHandle extraLibHandles; /// Root-level DOIR `std.library` handles for `-l` libraries; owned.
	fp.io.library.Library* libcProbeHandle = null; /// Lazily opened compile-time `libc.so.6` handle for disambiguating `-l` symbols; owned.
	bool libcProbeTried = false; /// True once compile-time `libc.so.6` probing has been attempted.
	fp.dynarray.DynamicArray!(fp.string.String) definedAcrossUnits; /// External-linkage symbols defined by any TU in a multi-TU link; owned.
	fp.dynarray.DynamicArray!(fp.string.String) materializedExterns; /// Root-level external symbols already emitted into `rootBlock`; owned.
	fp.dynarray.DynamicArray!TypeCtorInstance typeCtorInstances; /// Memoized `comptime type` constructor instantiations; owned.
	fp.dynarray.DynamicArray!TemplateFnInstance templateFnInstances; /// Memoized concrete `templateFunction` specializations; owned.
	fp.dynarray.DynamicArray!OverloadSetEntry overloadSets; /// Explicit and implicitly promoted overload sets (`CK-Overload`); owned.
	fp.dynarray.DynamicArray!LambdaTemplateInfo lambdaTemplates; /// Generic `auto`-parameter lambda definitions (`CK-Lambda`); owned.
	fp.dynarray.DynamicArray!LambdaSiteCacheEntry lambdaSiteCache; /// Memoized closure env types per `(lambdaNode, scopeId)` (`CK-Lambda`); owned.
	fp.dynarray.DynamicArray!FnRefCacheEntry fnRefCache; /// Memoized `creek::function_reference` record types (`CK-FnRef`); owned.
	fp.dynarray.DynamicArray!FnRefThunkEntry fnRefThunks; /// Memoized stateless `creek::function_reference` thunks (`CK-FnRef`); owned.
	fp.dynarray.DynamicArray!UnittestRecord unittests; /// Registered `unittest` / `comptime unittest` cases when `includeUnittests` is true; owned.
	fp.dynarray.DynamicArray!TrackedRaiiLocal raiiLocals; /// Active locals requiring `[[creek::cxx::destructor]]` cleanup in current function (`CK-CxxRaii`); owned.
	fp.dynarray.DynamicArray!NonTrivialDtorCleanup pendingCallDtors; /// Queued caller-side `[[creek::cxx::non_trivial]]` parameter destructors for in-flight calls; owned.
	bool inDeferBody = false; /// True while lowering statements inside a `defer` body (`CK-CxxRaii`).
	bool suppressRaiiTempWarning = false; /// True when evaluating the direct initializer of a local variable or `return` expression (`CK-CxxRaii`).
	doir.core.strings.StringId currentCtorSelfParam = doir.core.strings.unnamed; /// Interned `self` parameter name when lowering a Creek-defined C++ constructor (returns `this` in `rax` for MSVC parity).
	bool hasPendingCxxTemplate = false; /// True while instantiating a parameterized `comptime type` body so Phase-1 `createRecord` captures canonical template provenance.
	bool pendingCxxTemplateExplicit = false; /// True when the pending template provenance comes from an explicit `[[creek::cxx::template]]` annotation.
	size_t pendingCxxTemplateNs = 0; /// Owning namespace of the pending `[[creek::cxx::template]]` function.
	fp.string.String pendingCxxTemplateName; /// C++ template stem name for the pending `[[creek::cxx::template]]` record; owned.
	fp.dynarray.DynamicArray!(creek.types.CxxTemplateArg) pendingCxxTemplateArgs; /// Concrete template arguments for the pending `[[creek::cxx::template]]` record; owned.
	creek.emit_cxx.CxxRecordAttrs pendingCxxRecordAttrs; /// Declaration-level `[[creek::cxx::class|non_trivial|vtable]]` forwarded into Phase-1 `resolveRecordSpecifier`.
	EnclosingFnInfo enclosingFn; /// Metadata of the enclosing function for C++ lambda closure mangling (`CK-Lambda`); owned.
	fp.string.String currentGlobalInitVar; /// Name of the global/namespace variable currently being initialized (for variable-init lambda mangling); owned.
	bool currentGlobalInitInline = false; /// True when `currentGlobalInitVar` is an inline/external variable eligible for C++ lambda mangling.
	size_t currentFnLambdaCount = 0; /// 0-based discriminator for lambdas inside the current function or global initializer (`CK-Lambda`).
	size_t currentFuncDepth = 0; /// Nesting depth of active functions/lambdas (`0` at file scope, `CK-LambdaEscape`).
	uint currentFnInstanceId = 0; /// Monotonic id shared by Pass-1 `auto` return deduction and Pass-2 emission of a function (`0` at file scope).
	uint nextFnInstanceId = 1; /// Next monotonic function instantiation id.
	bool inLambda = false; /// True while lowering inside a lambda body (`CK-LambdaEscape`).
	bool lastInitBindsLocal = false; /// Set by `emitLocalInitializer` when a `function_reference` local bound local storage (`CK-LambdaEscape`).
	doir.core.positions.Positions* positions = null; /// Shared DOIR position table for `language "doir" { ... }` parsing; borrowed.
	void* headerCachePtr = null; /// Opaque pointer to active `creek.headers.HeaderModuleCache` for macro-free `import <hdr.h>`; borrowed.
	const(char[])[] includeDirs; /// User `-I` include directories forwarded for `import <hdr.h>` / `import "hdr.h"`.
	const(char)[] currentSourcePath; /// Display path of the translation unit currently being lowered.
	ecrs.registry.EntityId currentUnitEntity = ecrs.registry.invalidEntity; /// Preprocessed unit entity carrying `OriginMap` for real file:line:col resolution.
	ecrs.registry.EntityId currentCstNode = ecrs.registry.invalidEntity; /// Active CST node currently being lowered for diagnostic and DWARF provenance.
	fp.string.String preludeDir; /// Discovered DOIR prelude directory for mid-frontend `creek.comptime_eval`; owned.
	fp.string.String moduleRoot; /// Optional `--module-root` directory forwarded to `creek.comptime_eval`; owned.
	fp.string.String targetName; /// Explicit DOIR target name (e.g. `"targets.x86_linux"`, `"targets.c11"`, `"targets.mizu"`); owned.
	fp.string.String modulePrefix; /// Qualified DOIR namespace prefix when emitting a promoted header module; owned.
	fp.string.String errorMessage; /// First lowering error message; owned.
	fp.string.String warningText; /// Accumulated non-fatal compiler warning lines (e.g. missing `defer` on RAII locals); owned.
	creek.types.TypeId currentReturnType = creek.types.invalidType; /// Return type of the function currently being lowered.
	creek.types.TypeId deducedReturnType = creek.types.invalidType; /// Unified return type accumulated during Pass-1 `auto` return deduction.
	bool deducingReturnType = false; /// True during sandboxed Pass-1 `auto` return-type deduction (`CK-AutoFn`).
	bool sawValueReturn = false; /// True when Pass-1 deduction saw at least one non-void return/tail expression.
	bool sawVoidReturn = false; /// True when Pass-1 deduction saw at least one bare `return;`.
	size_t tuIndex = 0; /// 0-based translation unit index during multi-TU compilation.
	size_t tuCount = 1; /// Total translation units compiled into `rootBlock`.
	size_t deferLoopFloor = 0; /// `loopStack` depth upon entering the innermost active `defer` body (`CK-DeferEscape`).
	size_t currentPackAlign = 0; /// Active `#pragma pack(N)` field alignment cap (`0` = default natural alignment).
	size_t comptimeScopeFloor = 0; /// `scopes` depth upon entering `comptime { ... }` / `comptime expr`.
	size_t lambdaScopeFloor = 0; /// `scopes` depth upon entering the innermost active lambda body (blocks outer `localSlot` lookup, `CK-LambdaEscape`).
	uint nextTempId = 1; /// Monotonic counter for generated DOIR temporary names.
	uint nextScopeId = 1; /// Monotonic counter assigning unique ids to lexical `ScopeFrame`s.
	uint nextDeferId = 1; /// Monotonic counter assigning unique ids to `defer` bodies.
	uint activeDeferId = 0; /// Current `defer` body id (`0` outside any `defer`).
	EmitMode mode = EmitMode.executable; /// Active target artifact mode.
	doir.core.comptime.ComptimeHost comptimeHost = doir.core.comptime.ComptimeHost.auto_; /// Active DOIR comptime host (`auto_`, `jit`, or `mizu`).
	double comptimeTimeout = 0; /// Seconds one DOIR comptime evaluation may run (`--comptime-timeout`), or `0` to guess them from `programBytes`.
	size_t programBytes; /// Bytes of preprocessed source and embedded stdlib lowered so far, which DOIR's guessed comptime time limit grows with.
	bool includeUnittests = false; /// True during `creek test` builds (`CK-Unittest`); false omits all `unittest` blocks.
	bool ndebugDefined = false; /// True when preprocessor macro `NDEBUG` is defined for the active translation unit (`creek::debug_assert`).
	bool inTypeBody = false; /// True while lowering direct members inside a `struct`/`union` body (`CK-TypeNamespace`).
	bool inExportedScope = false; /// True while lowering inside an `export`ed declaration, namespace, or type body (`CK-Export`).
	bool isCreekModule = false; /// True while lowering a `.ck` module imported via `import "mod.ck"` (`CK-Export`).
	bool inFunction = false; /// True while lowering a function body.
	bool inParameterizedFn = false; /// True while lowering a DOIR-specialized parameterized function body (`C-Specialize`).
	bool inComptimeExpr = false; /// True while lowering an expression inside a comptime-only context.
	bool emitPureComptime = false; /// True while emitting pure comptime DOIR values without `std.comptime_to_runtime`.
	bool blockTerminated = false; /// True after emitting a terminator (`return` / `jump_to`) in the current straight-line run.
	bool hasLibcHandle = false; /// True once `creek_libc` (`libc.so.6`) has been emitted at root scope.
	bool sawMain = false; /// True when `main` is defined in the translation unit.
	ubyte mainParamCount = 0; /// Number of parameters declared on `main` (`0`, `2`, or `3` for `main(argc, argv, envp)`).
	bool unresolvedType = false; /// True when a candidate header referenced an undefined type (triggers textual fallback).
	bool bindHeaderExternsToLibc = false; /// True when a promoted header module targets an executable linking `libc.so.6`.
	bool forbidExternMaterialization = false; /// True while speculatively lowering a pure Tier 3 expression macro.
	bool stdlibLoaded = false; /// True once embedded `doir/creek_stdlib.ck` (`creek::Option`, `creek::Result`) has been parsed and lowered.
	bool discardingExprValue = false; /// True while lowering the top-level expression of a discarded `expression_statement` (lets `doir::*` emit `_ : _ = ...`).
	bool allowDivergingOr = false; /// True at top-level statement, variable initializer, or assignment RHS where diverging `or` exits are permitted.
	creek.types.TypeId expectedTargetType = creek.types.invalidType; /// Expected destination `TypeId` for target-typed `.Variant` / `.ENUM` shorthand (`CK-EnumUnion`).
	ecrs.registry.EntityId stdlibCstRoot = ecrs.registry.invalidEntity; /// Root CST entity of the lazily loaded `creek_stdlib.ck` prelude.
	fp.dynarray.DynamicArray!(fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo)) fnParamDefaultSets; /// Owned parameter default tables indexed by `defaultSetIndex - 1` (`F-Default`).
	fp.dynarray.DynamicArray!(fp.string.String)* activeAutoTpNames = null; /// Active parameter `auto` placeholder list during `parameter_declaration` resolution; borrowed.
	doir.core.strings.StringId errDeferFailedSlot = doir.core.strings.unnamed; /// Function-level `bool` flag initialized to 0 and set to 1 only on `.Error`/`.None` return.
	doir.core.strings.StringId errDeferErrSlot = doir.core.strings.unnamed; /// Function-level `E` slot populated on `.Error` return for `error defer (auto e)`.
	doir.core.strings.StringId cxxAbiClassTypeInfoSym = doir.core.strings.unnamed; /// Lazily declared weak extern `&_ZTVN10__cxxabiv117__class_type_infoE[2]` for `_ZTI` slot 0.
	doir.core.strings.StringId cxxOperatorDeleteSym = doir.core.strings.unnamed; /// Lazily declared extern `_ZdlPv` (`operator delete(void*)`) for `D0` deleting destructors.
	creek.types.TypeId errDeferErrType = creek.types.invalidType; /// Error payload type `E` stored in `errDeferErrSlot`.
	size_t funcBodyScopeDepth = 0; /// `scopes` length of the active function body scope (`error defer` nesting tracking).
	size_t paramScopeDepth = fp.pointer.notFound; /// Scope index of the active function's parameter frame (`-Wsuggest-const`).
	creek.driver.WarningFlags warnings; /// Active compiler warning controls (`-Wall`, `-Werror`, `-Wsuggest-const`, etc.).
	bool freestanding = false; /// True under `-ffreestanding` (no `libc.so.6` handle or default `_start` wrapper).
	bool debugInfo = false; /// True under `-g` (selects DWARF target on the shared DOIR build base).
	bool usedRuntimePanic = false; /// True once runtime `creek::panic`/`creek::assert` emitted a call to `_creek_panic_dispatch`.
	bool hasCustomPanicHandler = false; /// True when the TU defines a `[[creek::panic_handler]]` function.
	bool customPanicHandlerIsNoreturn = false; /// True when the TU's `[[creek::panic_handler]]` is marked `[[noreturn]]`.
	bool importedOptimizeDoir = false; /// True once `std/optimize.doir` has been imported for `[[creek::optimize(...)]]`.
	bool allowHeaderStaticInlineSkip = false; /// True during explicit `import "hdr.h" as ns;` where `static inline` bodies are skipped rather than falling back textually.
	doir.core.strings.StringId customPanicHandlerDoirName = doir.core.strings.unnamed; /// DOIR binding name of the TU's `[[creek::panic_handler]]` function.
	SwitchPolicyKind pendingSwitchPolicy = SwitchPolicyKind.auto_; /// Statement-level `[[creek::switch_policy(...)]]` consumed by the next `switch`.
	bool pendingRecordMoveOnly = false; /// Declaration-level `[[creek::move_only]]` forwarded into record creation.
	bool failed = false; /// True when a fatal lowering or allocation error occurred.
	void* queryEngine = null; /// Borrowed `doir.query.QueryEngine*` shared between `comptime_eval` and final DOIR codegen.
	void* comptimeSession = null; /// Lazily opened persistent `doir.build` shared-base session for live in-store comptime evaluation; owned via `freeComptimeSession`.
	void function(void*) @nogc nothrow freeComptimeSession = null; /// Destructor releasing `comptimeSession` during `free(state)`.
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
	if (!fp.dynarray.pushBack(state.namespaces, rootNs) || !fp.dynarray.pushBack(state.namespaces, doirNs)) {
		freeNamespaceEntry(doirNs);
		free(state);
		return false;
	}
	if (!pushScope(state) || !registerBuiltinCreekNamespaces(state) || !registerCreekStdIntTypes(state)) {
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
	immutable policyIdx = addBuiltinNamespace(state, creekIdx, "attribute_policy", "creek::attribute_policy");
	immutable cxxIdx = addBuiltinNamespace(state, creekIdx, "cxx", "creek::cxx");
	if (targetIdx == fp.pointer.notFound || policyIdx == fp.pointer.notFound || cxxIdx == fp.pointer.notFound) return false;
	immutable uintId = creek.types.builtinType(*state.types, creek.types.TypeKind.uint_);

	static immutable struct NamedConst { string name; uint value; }
	static immutable NamedConst[13] targetConsts = [
		NamedConst("function", cast(uint) creek.types.AttrTarget.function_),
		NamedConst("type", cast(uint) creek.types.AttrTarget.type_),
		NamedConst("field", cast(uint) creek.types.AttrTarget.field),
		NamedConst("enumerator", cast(uint) creek.types.AttrTarget.enumerator),
		NamedConst("variable", cast(uint) creek.types.AttrTarget.variable),
		NamedConst("parameter", cast(uint) creek.types.AttrTarget.param),
		NamedConst("type_alias", cast(uint) creek.types.AttrTarget.typeAlias),
		NamedConst("statement", cast(uint) creek.types.AttrTarget.statement),
		NamedConst("block", cast(uint) creek.types.AttrTarget.block),
		NamedConst("namespace", cast(uint) creek.types.AttrTarget.ns),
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
	return registerSymbolInto(state, state.namespaces[nsIdx].symbols, state.namespaces[nsIdx].symbolIndex, sym) !is null;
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
	if (state.comptimeSession !is null && state.freeComptimeSession !is null) {
		state.freeComptimeSession(state.comptimeSession);
		state.comptimeSession = null;
		state.freeComptimeSession = null;
	}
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
	freeExtraLibrariesState(state);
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
	foreach (ref defSet; fp.dynarray.slice(state.fnParamDefaultSets))
		fp.dynarray.free(defSet);
	fp.dynarray.free(state.fnParamDefaultSets);
	foreach (ref inst; fp.dynarray.slice(state.templateFnInstances)) {
		fp.string.free(inst.specKey);
		fp.string.free(inst.doirName);
	}
	fp.dynarray.free(state.templateFnInstances);
	foreach (ref ovSet; fp.dynarray.slice(state.overloadSets)) {
		fp.string.free(ovSet.name);
		fp.string.free(ovSet.doirName);
		foreach (ref member; fp.dynarray.slice(ovSet.members))
			freeSymbolEntry(member);
		fp.dynarray.free(ovSet.members);
	}
	fp.dynarray.free(state.overloadSets);
	freeLambdaEmitCaches(state);
	foreach (ref item; fp.dynarray.slice(state.unittests)) {
		fp.string.free(item.displayName);
		fp.string.free(item.runnerDoirName);
	}
	fp.dynarray.free(state.unittests);
	fp.string.free(state.preludeDir);
	fp.string.free(state.moduleRoot);
	fp.string.free(state.targetName);
	fp.string.free(state.modulePrefix);
	fp.string.free(state.errorMessage);
	fp.string.free(state.warningText);
	foreach (ref item; fp.dynarray.slice(state.raiiLocals))
		fp.string.free(item.name);
	fp.dynarray.free(state.raiiLocals);
	fp.dynarray.free(state.pendingCallDtors);
	fp.string.free(state.pendingCxxTemplateName);
	fp.dynarray.free(state.pendingCxxTemplateArgs);
	state = EmitState.init;
}

private void freeExtraLibrariesState(ref EmitState state) @trusted {
	foreach (ref lib; fp.dynarray.slice(state.extraLibraries))
		fp.string.free(lib);
	fp.dynarray.free(state.extraLibraries);
	foreach (ref dir; fp.dynarray.slice(state.libraryDirs))
		fp.string.free(dir);
	fp.dynarray.free(state.libraryDirs);
	foreach (ref entry; fp.dynarray.slice(state.extraLibHandles))
		freeExtraLibHandle(entry);
	fp.dynarray.free(state.extraLibHandles);
	if (state.libcProbeHandle !is null) {
		cast(void) fp.io.library.close(state.libcProbeHandle);
		state.libcProbeHandle = null;
	}
}

private void freeLambdaEmitCaches(ref EmitState state) {
	foreach (ref tmpl; fp.dynarray.slice(state.lambdaTemplates)) {
		fp.string.free(tmpl.selfName);
		foreach (ref cap; fp.dynarray.slice(tmpl.captures))
			fp.string.free(cap.name);
		fp.dynarray.free(tmpl.captures);
	}
	fp.dynarray.free(state.lambdaTemplates);
	foreach (ref site; fp.dynarray.slice(state.lambdaSiteCache)) {
		foreach (ref cap; fp.dynarray.slice(site.captures))
			fp.string.free(cap.name);
		fp.dynarray.free(site.captures);
		fp.dynarray.free(site.initExprNodes);
	}
	fp.dynarray.free(state.lambdaSiteCache);
	fp.dynarray.free(state.fnRefCache);
	foreach (ref entry; fp.dynarray.slice(state.fnRefThunks)) {
		fp.string.free(entry.key);
		fp.string.free(entry.thunkDoirName);
	}
	fp.dynarray.free(state.fnRefThunks);
	fp.string.free(state.enclosingFn.cName);
	fp.string.free(state.currentGlobalInitVar);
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
	foreach (ref ovSet; fp.dynarray.slice(exports.overloadSets)) {
		fp.string.free(ovSet.name);
		fp.string.free(ovSet.doirName);
		foreach (ref mem; fp.dynarray.slice(ovSet.members)) freeSymbolEntry(mem);
		fp.dynarray.free(ovSet.members);
	}
	fp.dynarray.free(exports.overloadSets);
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

/// Reports whether Creek implicit function overloading is active (`true` in Creek dialect, `false` in strict C23).
///
/// Params:
///   state = Emitter state.
///
/// Returns: True when `state.grammar` is loaded in `Dialect.creek`.
///
/// Examples:
/// ---
/// EmitState state;
/// assert(!isCreekOverloadingEnabled(state));
/// ---
bool isCreekOverloadingEnabled(ref const EmitState state) {
	return state.grammar !is null && state.grammar.dialect == creek.driver.Dialect.creek;
}

/// Registers headerless C23 standard integer and size typedefs (`size_t`, `ptrdiff_t`, `int8_t`..`uint64_t`, `intptr_t`, `uintptr_t`) in Creek mode.
/// Identical to target `<stddef.h>` / `<stdint.h>` so explicit `#include` remains 100% compatible.
package bool registerCreekStdIntTypes(ref EmitState state) {
	if (state.grammar is null || state.grammar.dialect != creek.driver.Dialect.creek || state.types is null)
		return true;
	static immutable struct StdIntAlias { string name; creek.types.TypeKind kind; }
	static immutable StdIntAlias[12] aliases = [
		StdIntAlias("size_t", creek.types.TypeKind.ulong_),
		StdIntAlias("ptrdiff_t", creek.types.TypeKind.long_),
		StdIntAlias("int8_t", creek.types.TypeKind.schar),
		StdIntAlias("uint8_t", creek.types.TypeKind.uchar),
		StdIntAlias("int16_t", creek.types.TypeKind.short_),
		StdIntAlias("uint16_t", creek.types.TypeKind.ushort_),
		StdIntAlias("int32_t", creek.types.TypeKind.int_),
		StdIntAlias("uint32_t", creek.types.TypeKind.uint_),
		StdIntAlias("int64_t", creek.types.TypeKind.long_),
		StdIntAlias("uint64_t", creek.types.TypeKind.ulong_),
		StdIntAlias("intptr_t", creek.types.TypeKind.long_),
		StdIntAlias("uintptr_t", creek.types.TypeKind.ulong_),
	];
	foreach (item; aliases) {
		immutable tid = creek.types.builtinType(*state.types, item.kind);
		if (!registerTypedef(state, item.name, tid)) return false;
	}
	return true;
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
	clearGotoLabels(state);
	foreach (ref frame; fp.dynarray.slice(state.loopStack))
		fp.string.free(frame.labelName);
	fp.dynarray.clear(state.loopStack);
	foreach (ref frame; fp.dynarray.slice(state.switchStack))
		fp.dynarray.free(frame.bindings);
	fp.dynarray.clear(state.switchStack);
	foreach (ref item; fp.dynarray.slice(state.raiiLocals))
		fp.string.free(item.name);
	fp.dynarray.clear(state.raiiLocals);
	fp.dynarray.clear(state.pendingCallDtors);
	foreach (nsIndex; 1 .. fp.dynarray.size(state.namespaces)) {
		if (isBuiltinOrPassthroughNs(state, nsIndex)) continue;
		if (state.namespaces[nsIndex].ownerTypeId != creek.types.invalidType) continue;
		clearNamespaceBindings(state.namespaces[nsIndex]);
	}
	state.tuIndex = unitIndex;
	state.currentNamespace = 0;
	state.activeBlock = state.rootBlock;
	state.activeFunctionEntity = ecrs.registry.invalidEntity;
	state.inFunction = false;
	state.inTypeBody = false;
	state.inExportedScope = false;
	state.isCreekModule = false;
	state.cxxAbiClassTypeInfoSym = doir.core.strings.unnamed;
	state.cxxOperatorDeleteSym = doir.core.strings.unnamed;
	state.inDeferBody = false;
	state.inLambda = false;
	state.inComptimeExpr = false;
	state.emitPureComptime = false;
	state.blockTerminated = false;
	state.currentReturnType = creek.types.invalidType;
	state.expectedTargetType = creek.types.invalidType;
	state.currentFuncDepth = 0;
	state.lambdaScopeFloor = 0;
	state.deferLoopFloor = 0;
	state.comptimeScopeFloor = 0;
	state.errDeferFailedSlot = doir.core.strings.unnamed;
	state.errDeferErrSlot = doir.core.strings.unnamed;
	state.errDeferErrType = creek.types.invalidType;
	state.currentPackAlign = 0;
	state.funcBodyScopeDepth = 0;
	state.paramScopeDepth = fp.pointer.notFound;
	return pushScope(state) && registerCreekStdIntTypes(state);
}

private void clearNamespaceBindings(ref NamespaceEntry entry) {
	foreach (ref item; fp.dynarray.slice(entry.symbols)) freeSymbolEntry(item);
	fp.dynarray.clear(entry.symbols);
	fp.hashtable.free(entry.symbolIndex);
	foreach (ref item; fp.dynarray.slice(entry.typedefs)) fp.string.free(item.name);
	fp.dynarray.clear(entry.typedefs);
	fp.hashtable.free(entry.typedefIndex);
	foreach (ref item; fp.dynarray.slice(entry.tags)) fp.string.free(item.name);
	fp.dynarray.clear(entry.tags);
	fp.hashtable.free(entry.tagIndex);
	foreach (ref item; fp.dynarray.slice(entry.aliases)) fp.string.free(item.aliasName);
	fp.dynarray.clear(entry.aliases);
	foreach (ref item; fp.dynarray.slice(entry.usingBindings)) fp.string.free(item.name);
	fp.dynarray.clear(entry.usingBindings);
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

/// Returns true when declarations in the current position belong to `state.namespaces[state.currentNamespace]` rather than a lexical `ScopeFrame` (top-level namespaces and `struct`/`union` bodies, outside function bodies).
///
/// Params:
///   state = Emitter state.
///
/// Returns: True when `state.currentNamespace` receives declarations directly.
///
/// Examples:
/// ---
/// EmitState state;
/// assert(!isNamespaceDeclScope(state));
/// ---
bool isNamespaceDeclScope(ref const EmitState state) {
	return (fp.dynarray.size(state.scopes) == 1 || state.inTypeBody)
		&& !state.inFunction
		&& state.currentNamespace != 0
		&& state.currentNamespace < fp.dynarray.size(state.namespaces);
}

private enum size_t scopeHashThreshold = 16;

private struct NamedEntryView(T) {
	alias Slot = uint;
	alias Key = const(char)[];
	const(T)[] items;

	const(char)[] keyOf(ref const uint slot) const @nogc nothrow { return fp.string.slice(items[slot].name); }
	size_t hash(const(char)[] key) const @nogc nothrow { return cast(size_t) fp.algorithms.hashBytes(cast(const(ubyte)[]) key); }
	bool equal(const(char)[] first, const(char)[] second) const @nogc nothrow { return first == second; }
}

private void indexNamedTail(T)(const(T)[] items, ref fp.hashtable.HashTable!uint index) {
	immutable itemCount = items.length;
	if (itemCount < scopeHashThreshold) return;
	const view = NamedEntryView!T(items);
	if (index.isNull) {
		index = fp.hashtable.create!uint();
		if (index.isNull) return;
		foreach (slot; 0 .. itemCount)
			if (fp.hashtable.insert(view, index, cast(uint) slot) is null) {
				fp.hashtable.free(index);
				return;
			}
		return;
	}
	if (fp.hashtable.insert(view, index, cast(uint) (itemCount - 1)) is null)
		fp.hashtable.free(index);
}

/// Removes entries at indices `[savedLength .. $]` from `index` before their backing array is truncated (`CK-Compiles`).
package void removeIndexedTail(T)(const(T)[] items, ref fp.hashtable.HashTable!uint index, size_t savedLength) {
	if (index.isNull || items.length <= savedLength) return;
	const view = NamedEntryView!T(items);
	foreach (slot; savedLength .. items.length)
		fp.hashtable.remove(view, index, fp.string.slice(items[slot].name));
}

/// Looks up `name` inside `items` using `index` when populated or a short linear scan otherwise.
package size_t findNamedEntryIndex(T)(const(T)[] items, ref const fp.hashtable.HashTable!uint index, const(char)[] name) {
	if (items.length == 0) return fp.pointer.notFound;
	if (!index.isNull) {
		if (const found = fp.hashtable.find(NamedEntryView!T(items), index, name))
			return *found;
		return fp.pointer.notFound;
	}
	foreach (slot, ref item; items)
		if (fp.string.slice(item.name) == name) return slot;
	return fp.pointer.notFound;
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
	if (isNamespaceDeclScope(state))
		return registerTypedefInto(state, state.namespaces[state.currentNamespace].typedefs, state.namespaces[state.currentNamespace].typedefIndex, name, typeId, qualifiers);
	auto frame = &state.scopes[fp.dynarray.size(state.scopes) - 1];
	return registerTypedefInto(state, frame.typedefs, frame.typedefIndex, name, typeId, qualifiers);
}

private bool registerTypedefInto(ref EmitState state, ref fp.dynarray.DynamicArray!TypedefEntry list, ref fp.hashtable.HashTable!uint index, const(char)[] name, creek.types.TypeId typeId, creek.types.PointerQualifiers qualifiers) {
	immutable found = findNamedEntryIndex(fp.dynarray.slice(list), index, name);
	if (found != fp.pointer.notFound) {
		list[found].typeId = typeId;
		list[found].qualifiers = qualifiers;
		if (state.inExportedScope) list[found].isExported = true;
		return true;
	}
	const copy = fp.string.clone(name);
	if (copy.isNull) return failEmit(state, "out of memory registering typedef");
	if (!fp.dynarray.pushBack(list, TypedefEntry(cast(fp.string.String) copy.get, typeId, qualifiers, state.inExportedScope))) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
		return failEmit(state, "out of memory storing typedef");
	}
	indexNamedTail(fp.dynarray.slice(list), index);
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
creek.types.TypeId lookupTypedef(ref EmitState state, const(char)[] name) {
	if (fp.string.contains(name, "::"))
		return creek.emit_ns.lookupQualifiedTypedef(state, name);
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		if (index == 1 && state.currentNamespace != 0) {
			immutable inNs = creek.emit_ns.lookupNamespaceTypedef(state, name);
			if (inNs != creek.types.invalidType) return inNs;
		}
		const frame = &fp.dynarray.slice(state.scopes)[index - 1];
		immutable tdIdx = findNamedEntryIndex(fp.dynarray.slice(frame.typedefs), frame.typedefIndex, name);
		if (tdIdx != fp.pointer.notFound) return frame.typedefs[tdIdx].typeId;
		if (fp.dynarray.size(frame.usingBindings) > 0) {
			immutable viaUsing = creek.emit_ns.lookupFrameUsingTypedef(state, *frame, name);
			if (viaUsing != creek.types.invalidType) return viaUsing;
		}
	}
	if (fp.dynarray.size(state.namespaces) > 1 && state.currentNamespace == 0)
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
		immutable tdIdx = findNamedEntryIndex(fp.dynarray.slice(frame.typedefs), frame.typedefIndex, name);
		if (tdIdx != fp.pointer.notFound) return frame.typedefs[tdIdx].qualifiers;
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
	if (isNamespaceDeclScope(state))
		return registerTagInto(state, state.namespaces[state.currentNamespace].tags, state.namespaces[state.currentNamespace].tagIndex, name, typeId);
	auto frame = &state.scopes[fp.dynarray.size(state.scopes) - 1];
	return registerTagInto(state, frame.tags, frame.tagIndex, name, typeId);
}

private bool registerTagInto(ref EmitState state, ref fp.dynarray.DynamicArray!TagEntry list, ref fp.hashtable.HashTable!uint index, const(char)[] name, creek.types.TypeId typeId) {
	immutable found = findNamedEntryIndex(fp.dynarray.slice(list), index, name);
	if (found != fp.pointer.notFound) {
		list[found].typeId = typeId;
		if (state.inExportedScope) list[found].isExported = true;
		return true;
	}
	const copy = fp.string.clone(name);
	if (copy.isNull) return failEmit(state, "out of memory registering tag");
	if (!fp.dynarray.pushBack(list, TagEntry(cast(fp.string.String) copy.get, typeId, state.inExportedScope))) {
		auto owned = cast(fp.string.String) copy.get;
		fp.string.free(owned);
		return failEmit(state, "out of memory storing tag");
	}
	indexNamedTail(fp.dynarray.slice(list), index);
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
creek.types.TypeId lookupTag(ref EmitState state, const(char)[] name) {
	if (fp.string.contains(name, "::"))
		return creek.emit_ns.lookupQualifiedTag(state, name);
	immutable depth = fp.dynarray.size(state.scopes);
	for (size_t index = depth; index > 0; --index) {
		if (index == 1 && state.currentNamespace != 0) {
			immutable inNs = creek.emit_ns.lookupNamespaceTag(state, name);
			if (inNs != creek.types.invalidType) return inNs;
		}
		const frame = &fp.dynarray.slice(state.scopes)[index - 1];
		immutable tgIdx = findNamedEntryIndex(fp.dynarray.slice(frame.tags), frame.tagIndex, name);
		if (tgIdx != fp.pointer.notFound) return frame.tags[tgIdx].typeId;
		if (fp.dynarray.size(frame.usingBindings) > 0) {
			immutable viaUsing = creek.emit_ns.lookupFrameUsingTag(state, *frame, name);
			if (viaUsing != creek.types.invalidType) return viaUsing;
		}
	}
	if (fp.dynarray.size(state.namespaces) > 1 && state.currentNamespace == 0)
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
	if (state.inExportedScope && !entry.isStatic)
		entry.isExported = true;
	if (isNamespaceDeclScope(state)) {
		entry.ownerNamespace = state.currentNamespace;
		auto nsPtr = &state.namespaces[state.currentNamespace];
		return registerSymbolInto(state, nsPtr.symbols, nsPtr.symbolIndex, entry);
	}
	auto frame = &state.scopes[fp.dynarray.size(state.scopes) - 1];
	return registerSymbolInto(state, frame.symbols, frame.symbolIndex, entry);
}

/// Registers `entry` strictly in the innermost lexical scope frame (never in an enclosing namespace or type-namespace).
///
/// Params:
///   state = Emitter state.
///   entry = Symbol entry whose ownership transfers into the active lexical scope.
///
/// Returns: Pointer to the stored `SymbolEntry`, or `null` on allocation failure.
///
/// Examples:
/// ---
/// static import fp.string;
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// SymbolEntry entry;
/// entry.name = fp.string.clone("iter").get;
/// assert(registerLexicalSymbol(state, entry) !is null);
/// ---
SymbolEntry* registerLexicalSymbol(ref EmitState state, ref SymbolEntry entry) {
	assert(fp.dynarray.size(state.scopes) > 0, "scope stack non-empty");
	auto frame = &state.scopes[fp.dynarray.size(state.scopes) - 1];
	return registerSymbolInto(state, frame.symbols, frame.symbolIndex, entry);
}

private SymbolEntry* registerSymbolInto(ref EmitState state, ref fp.dynarray.DynamicArray!SymbolEntry list, ref fp.hashtable.HashTable!uint index, ref SymbolEntry entry) {
	const nameSlice = fp.string.slice(entry.name);
	immutable found = findNamedEntryIndex(fp.dynarray.slice(list), index, nameSlice);
	if (found != fp.pointer.notFound) {
		auto existing = &list[found];
		if (existing.isExported && !entry.isStatic)
			entry.isExported = true;
		if (existing.doirMaterialized && !entry.doirMaterialized && !entry.isDefined) {
			if (entry.isExported) existing.isExported = true;
			freeSymbolEntry(entry);
			return existing;
		}
		freeSymbolEntry(*existing);
		*existing = entry;
		entry = SymbolEntry.init;
		return existing;
	}
	if (!fp.dynarray.pushBack(list, entry)) {
		freeSymbolEntry(entry);
		cast(void) failEmit(state, "out of memory registering symbol");
		return null;
	}
	indexNamedTail(fp.dynarray.slice(list), index);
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
		if (index == 1 && state.currentNamespace != 0) {
			auto inNs = creek.emit_ns.lookupNamespaceSymbol(state, name);
			if (inNs !is null || state.failed) return inNs;
		}
		auto frame = &state.scopes[index - 1];
		immutable blockedLocalFrame = index > 1 && (index - 1) < state.lambdaScopeFloor;
		immutable symIdx = findNamedEntryIndex(fp.dynarray.slice(frame.symbols), frame.symbolIndex, name);
		if (symIdx != fp.pointer.notFound) {
			const kind = frame.symbols[symIdx].kind;
			if (!blockedLocalFrame || (kind != SymbolKind.localSlot && kind != SymbolKind.ssaValue))
				return &frame.symbols[symIdx];
		}
		if (fp.dynarray.size(frame.usingBindings) > 0) {
			auto viaUsing = creek.emit_ns.lookupFrameUsingSymbol(state, *frame, name);
			if (viaUsing !is null || state.failed) return viaUsing;
		}
	}
	if (fp.dynarray.size(state.namespaces) > 1 && state.currentNamespace == 0)
		return creek.emit_ns.lookupNamespaceSymbol(state, name);
	return null;
}

/// Looks up symbol `name` strictly at file scope (scope depth 0) for block-scope `extern` and prototype linkage.
///
/// Params:
///   state = Emitter state.
///   name = Unqualified C identifier.
///
/// Returns: Borrowed pointer to the file-scope `SymbolEntry`, or null if absent.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(pushScope(state));
/// assert(lookupFileScopeSymbol(state, "missing") is null);
/// ---
SymbolEntry* lookupFileScopeSymbol(ref EmitState state, const(char)[] name) {
	if (fp.dynarray.size(state.scopes) == 0) return null;
	if (state.currentNamespace != 0) {
		auto inNs = creek.emit_ns.lookupNamespaceSymbol(state, name);
		if (inNs !is null) return inNs;
	}
	auto frame = &state.scopes[0];
	immutable symIdx = findNamedEntryIndex(fp.dynarray.slice(frame.symbols), frame.symbolIndex, name);
	return symIdx != fp.pointer.notFound ? &frame.symbols[symIdx] : null;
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
		immutable blockedLocalFrame = index > 1 && (index - 1) < state.lambdaScopeFloor;
		immutable symIdx = findNamedEntryIndex(fp.dynarray.slice(frame.symbols), frame.symbolIndex, name);
		if (symIdx != fp.pointer.notFound) {
			const kind = frame.symbols[symIdx].kind;
			if (!blockedLocalFrame || (kind != SymbolKind.localSlot && kind != SymbolKind.ssaValue))
				return index - 1;
		}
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
		if (!remapImportedOverloadSet(state, exports, copy, 0)) { freeSymbolEntry(copy); return false; }
		if (registerSymbol(state, copy) is null) return false;
	}
	return importExportedNamespaces(state, exports, fp.dynarray.slice(exports.namespaces), 0);
}

/// Re-export policy for `importHeaderExportsIntoNamespace` (`import` vs `export import`).
enum ImportExportMode : ubyte {
	localOnly = 0, /// Imported for local module use only.
	reexport = 1, /// Re-exported to downstream importers (`export import`).
}

/// Imports every typedef, tag, and symbol from a promoted header's `HeaderExports` into Creek namespace `targetNs` (`CK-Import`).
///
/// Params:
///   state = Destination emitter state.
///   exports = Export summary of the promoted header module.
///   targetNs = Destination namespace index in `state.namespaces`.
///   exportMode = Whether imported declarations are re-exported (`export import`).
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
bool importHeaderExportsIntoNamespace(ref EmitState state, ref const HeaderExports exports, size_t targetNs, ImportExportMode exportMode = ImportExportMode.localOnly) {
	if (targetNs == 0 || targetNs >= fp.dynarray.size(state.namespaces))
		return importHeaderExports(state, exports);
	immutable markExported = exportMode == ImportExportMode.reexport;
	immutable savedExported = state.inExportedScope;
	state.inExportedScope = markExported;
	scope(exit) state.inExportedScope = savedExported;
	auto nsEntry = &state.namespaces[targetNs];
	if (markExported) nsEntry.isExported = true;
	foreach (ref item; fp.dynarray.slice(exports.typedefs))
		if (!registerTypedefInto(state, nsEntry.typedefs, nsEntry.typedefIndex, fp.string.slice(item.name), item.typeId, item.qualifiers))
			return false;
	foreach (ref item; fp.dynarray.slice(exports.tags))
		if (!registerTagInto(state, nsEntry.tags, nsEntry.tagIndex, fp.string.slice(item.name), item.typeId))
			return false;
	foreach (ref item; fp.dynarray.slice(exports.symbols)) {
		SymbolEntry copy;
		if (!cloneSymbolEntry(item, copy)) return failEmit(state, "out of memory importing header symbol into namespace");
		if (!remapImportedOverloadSet(state, exports, copy, targetNs, true, markExported)) { freeSymbolEntry(copy); return false; }
		copy.ownerNamespace = targetNs;
		copy.isExported = markExported;
		if (markExported) copy.isStatic = false;
		if (registerSymbolInto(state, nsEntry.symbols, nsEntry.symbolIndex, copy) is null) return false;
	}
	return importExportedNamespaces(state, exports, fp.dynarray.slice(exports.namespaces), targetNs, true, markExported);
}

/// Captures file-scope typedefs, tags, and symbols from `state` into `exports`, respecting `filter` (`PP-Headers`, `CK-Export`).
///
/// Params:
///   state = Header or module emitter state at end of lowering.
///   exports = Destination `HeaderExports` structure.
///   filter = Whether to capture all non-`static` items (`allNonStatic`) or only `export`ed items (`exportedOnly`).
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
bool captureFileExports(ref const EmitState state, ref HeaderExports exports, ExportFilter filter = ExportFilter.allNonStatic) {
	assert(fp.dynarray.size(state.scopes) > 0, "file scope exists");
	const fileScope = &fp.dynarray.slice(state.scopes)[0];
	foreach (ref item; fp.dynarray.slice(fileScope.typedefs)) {
		if (filter == ExportFilter.exportedOnly && !item.isExported) continue;
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull || !fp.dynarray.pushBack(exports.typedefs, TypedefEntry(cast(fp.string.String) copy.get, item.typeId, item.qualifiers, item.isExported))) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (ref item; fp.dynarray.slice(fileScope.tags)) {
		if (filter == ExportFilter.exportedOnly && !item.isExported) continue;
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull || !fp.dynarray.pushBack(exports.tags, TagEntry(cast(fp.string.String) copy.get, item.typeId, item.isExported))) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (ref item; fp.dynarray.slice(fileScope.symbols)) {
		if (item.isStatic) continue;
		if (filter == ExportFilter.exportedOnly && !item.isExported) continue;
		SymbolEntry copy;
		if (!cloneExportedSymbol(state, item, filter, exports, copy)) return false;
		if (!fp.dynarray.pushBack(exports.symbols, copy)) {
			freeSymbolEntry(copy);
			return false;
		}
	}
	return captureNamespaceExports(state, exports, filter);
}

private bool cloneExportedSymbol(ref const EmitState state, ref const SymbolEntry item, ExportFilter filter, ref HeaderExports exports, ref SymbolEntry copyOut) {
	if (!cloneSymbolEntry(item, copyOut)) {
		freeSymbolEntry(copyOut);
		return false;
	}
	if (copyOut.kind == SymbolKind.comptimeConstant || copyOut.kind == SymbolKind.enumConstant)
		fp.string.free(copyOut.doirName);
	if (copyOut.kind == SymbolKind.overloadSet && item.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
		immutable exportedIdx = cloneOverloadSetToExports(state.overloadSets[item.overloadSetIndex], filter, exports);
		if (exportedIdx == fp.pointer.notFound) {
			freeSymbolEntry(copyOut);
			return false;
		}
		copyOut.overloadSetIndex = exportedIdx;
	}
	return true;
}

private size_t cloneOverloadSetToExports(ref const OverloadSetEntry sourceSet, ExportFilter filter, ref HeaderExports exports) {
	OverloadSetEntry targetSet;
	const nameCopy = fp.string.clone(fp.string.slice(sourceSet.name));
	const doirCopy = fp.string.clone(fp.string.slice(sourceSet.doirName));
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return fp.pointer.notFound;
	}
	targetSet.name = cast(fp.string.String) nameCopy.get;
	targetSet.doirName = cast(fp.string.String) doirCopy.get;
	targetSet.ownerBlock = sourceSet.ownerBlock;
	targetSet.doirSetEntity = sourceSet.doirSetEntity;
	targetSet.isExplicit = sourceSet.isExplicit;
	foreach (ref member; fp.dynarray.slice(sourceSet.members)) {
		if (member.isStatic) continue;
		if (filter == ExportFilter.exportedOnly && !member.isExported) continue;
		SymbolEntry memberCopy;
		if (!cloneSymbolEntry(member, memberCopy) || !fp.dynarray.pushBack(targetSet.members, memberCopy)) {
			freeSymbolEntry(memberCopy);
			foreach (ref existing; fp.dynarray.slice(targetSet.members)) freeSymbolEntry(existing);
			fp.dynarray.free(targetSet.members);
			fp.string.free(targetSet.name);
			fp.string.free(targetSet.doirName);
			return fp.pointer.notFound;
		}
	}
	immutable index = fp.dynarray.size(exports.overloadSets);
	if (!fp.dynarray.pushBack(exports.overloadSets, targetSet)) {
		foreach (ref existing; fp.dynarray.slice(targetSet.members)) freeSymbolEntry(existing);
		fp.dynarray.free(targetSet.members);
		fp.string.free(targetSet.name);
		fp.string.free(targetSet.doirName);
		return fp.pointer.notFound;
	}
	return index;
}

private bool remapImportedOverloadSet(ref EmitState state, ref const HeaderExports exports, ref SymbolEntry copy, size_t ownerNs, bool overrideExport = false, bool markExported = false) {
	if (copy.kind != SymbolKind.overloadSet || copy.overloadSetIndex >= fp.dynarray.size(exports.overloadSets))
		return true;
	const sourceSet = &fp.dynarray.slice(exports.overloadSets)[copy.overloadSetIndex];
	OverloadSetEntry targetSet;
	const nameCopy = fp.string.clone(fp.string.slice(sourceSet.name));
	const doirCopy = fp.string.clone(fp.string.slice(sourceSet.doirName));
	if (nameCopy.isNull || doirCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return failEmit(state, "out of memory importing overload set");
	}
	targetSet.name = cast(fp.string.String) nameCopy.get;
	targetSet.doirName = cast(fp.string.String) doirCopy.get;
	targetSet.ownerNamespace = ownerNs;
	targetSet.ownerBlock = sourceSet.ownerBlock;
	targetSet.doirSetEntity = sourceSet.doirSetEntity;
	targetSet.isExplicit = sourceSet.isExplicit;
	foreach (ref member; fp.dynarray.slice(sourceSet.members)) {
		SymbolEntry memberCopy;
		if (!cloneSymbolEntry(member, memberCopy)) {
			freeSymbolEntry(memberCopy);
			foreach (ref existing; fp.dynarray.slice(targetSet.members)) freeSymbolEntry(existing);
			fp.dynarray.free(targetSet.members);
			fp.string.free(targetSet.name);
			fp.string.free(targetSet.doirName);
			return failEmit(state, "out of memory importing overload set member");
		}
		if (overrideExport) memberCopy.isExported = markExported;
		if (!fp.dynarray.pushBack(targetSet.members, memberCopy)) {
			freeSymbolEntry(memberCopy);
			foreach (ref existing; fp.dynarray.slice(targetSet.members)) freeSymbolEntry(existing);
			fp.dynarray.free(targetSet.members);
			fp.string.free(targetSet.name);
			fp.string.free(targetSet.doirName);
			return failEmit(state, "out of memory importing overload set member");
		}
	}
	immutable newIndex = fp.dynarray.size(state.overloadSets);
	if (!fp.dynarray.pushBack(state.overloadSets, targetSet)) {
		foreach (ref existing; fp.dynarray.slice(targetSet.members)) freeSymbolEntry(existing);
		fp.dynarray.free(targetSet.members);
		fp.string.free(targetSet.name);
		fp.string.free(targetSet.doirName);
		return failEmit(state, "out of memory storing imported overload set");
	}
	copy.overloadSetIndex = newIndex;
	return true;
}

private bool isBuiltinOrPassthroughNs(ref const EmitState state, size_t nsIndex) {
	const list = fp.dynarray.slice(state.namespaces);
	size_t cursor = nsIndex;
	size_t steps = 0;
	while (cursor > 0 && cursor < list.length && steps < 64) {
		if (list[cursor].parentIndex == 0) {
			const rootName = fp.string.slice(list[cursor].name);
			if (rootName == "creek" || rootName == "doir") return true;
		}
		if (list[cursor].isDoirPassthrough) return !list[cursor].isExported;
		if (list[cursor].parentIndex == 0) return false;
		cursor = list[cursor].parentIndex;
		++steps;
	}
	return true;
}

private bool recordHasUsingField(ref const creek.types.TypeTable types, creek.types.TypeId typeId) {
	if (typeId == creek.types.invalidType || creek.types.typeOf(types, typeId).kind != creek.types.TypeKind.record)
		return false;
	foreach (ref field; fp.dynarray.slice(creek.types.typeOf(types, typeId).fields))
		if (field.isUsing) return true;
	return false;
}

private bool captureNamespaceExports(ref const EmitState state, ref HeaderExports exports, ExportFilter filter) {
	const list = fp.dynarray.slice(state.namespaces);
	foreach (nsIndex; 1 .. list.length) {
		if (isBuiltinOrPassthroughNs(state, nsIndex)) continue;
		const nsEntry = &list[nsIndex];
		if (fp.string.size(nsEntry.fullPath) == 0) continue;
		if (nsEntry.ownerTypeId != creek.types.invalidType
			&& !recordHasUsingField(*state.types, nsEntry.ownerTypeId)
			&& !creek.types.typeOf(*state.types, nsEntry.ownerTypeId).isTaggedUnion
			&& fp.dynarray.size(nsEntry.symbols) == 0
			&& fp.dynarray.size(nsEntry.typedefs) <= 2
			&& fp.dynarray.size(nsEntry.tags) <= 2)
			continue;
		ExportedNamespace exported;
		const pathCopy = fp.string.clone(fp.string.slice(nsEntry.fullPath));
		if (pathCopy.isNull) return false;
		exported.fullPath = cast(fp.string.String) pathCopy.get;
		exported.ownerTypeId = nsEntry.ownerTypeId;
		exported.isDoirPassthrough = nsEntry.isDoirPassthrough;
		if (nsEntry.isDoirPassthrough && fp.string.size(nsEntry.doirPath) > 0) {
			const dpCopy = fp.string.clone(fp.string.slice(nsEntry.doirPath));
			if (dpCopy.isNull) { freeExportedNamespace(exported); return false; }
			exported.doirPath = cast(fp.string.String) dpCopy.get;
		}
		if (!cloneNamespaceItems(state, *nsEntry, filter, exports, exported)) {
			freeExportedNamespace(exported);
			return false;
		}
		if (filter == ExportFilter.exportedOnly && !nsEntry.isExported
			&& fp.dynarray.size(exported.typedefs) == 0 && fp.dynarray.size(exported.tags) == 0 && fp.dynarray.size(exported.symbols) == 0) {
			freeExportedNamespace(exported);
			continue;
		}
		if (!fp.dynarray.pushBack(exports.namespaces, exported)) {
			freeExportedNamespace(exported);
			return false;
		}
	}
	return true;
}

private bool cloneNamespaceItems(ref const EmitState state, ref const NamespaceEntry sourceNs, ExportFilter filter, ref HeaderExports exports, ref ExportedNamespace output) {
	foreach (ref item; fp.dynarray.slice(sourceNs.typedefs)) {
		if (filter == ExportFilter.exportedOnly && !item.isExported && !sourceNs.isExported) continue;
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull || !fp.dynarray.pushBack(output.typedefs, TypedefEntry(cast(fp.string.String) copy.get, item.typeId, item.qualifiers, item.isExported))) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (ref item; fp.dynarray.slice(sourceNs.tags)) {
		if (filter == ExportFilter.exportedOnly && !item.isExported && !sourceNs.isExported) continue;
		const copy = fp.string.clone(fp.string.slice(item.name));
		if (copy.isNull || !fp.dynarray.pushBack(output.tags, TagEntry(cast(fp.string.String) copy.get, item.typeId, item.isExported))) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			return false;
		}
	}
	foreach (ref item; fp.dynarray.slice(sourceNs.symbols)) {
		if (item.isStatic) continue;
		if (filter == ExportFilter.exportedOnly && !item.isExported && !(sourceNs.isExported && item.kind == SymbolKind.taggedVariantCtor)) continue;
		SymbolEntry copy;
		if (!cloneExportedSymbol(state, item, filter, exports, copy)) return false;
		if (!fp.dynarray.pushBack(output.symbols, copy)) {
			freeSymbolEntry(copy);
			return false;
		}
	}
	return true;
}

private void freeExportedNamespace(ref ExportedNamespace item) {
	fp.string.free(item.fullPath);
	fp.string.free(item.doirPath);
	foreach (ref td; fp.dynarray.slice(item.typedefs)) fp.string.free(td.name);
	fp.dynarray.free(item.typedefs);
	foreach (ref tg; fp.dynarray.slice(item.tags)) fp.string.free(tg.name);
	fp.dynarray.free(item.tags);
	foreach (ref sy; fp.dynarray.slice(item.symbols)) freeSymbolEntry(sy);
	fp.dynarray.free(item.symbols);
	item = ExportedNamespace.init;
}

private bool importExportedNamespaces(ref EmitState state, ref const HeaderExports exports, const(ExportedNamespace)[] list, size_t baseNs, bool overrideExport = false, bool markExported = false) {
	foreach (ref item; list) {
		immutable destNs = ensureImportedNamespacePath(state, baseNs, fp.string.slice(item.fullPath));
		if (destNs == fp.pointer.notFound) return false;
		auto nsEntry = &state.namespaces[destNs];
		if (overrideExport) nsEntry.isExported = markExported;
		if (item.isDoirPassthrough) {
			nsEntry.isDoirPassthrough = true;
			if (fp.string.size(item.doirPath) > 0) {
				fp.string.free(nsEntry.doirPath);
				const dpCopy = fp.string.clone(fp.string.slice(item.doirPath));
				if (dpCopy.isNull) return failEmit(state, "out of memory importing DOIR passthrough namespace");
				nsEntry.doirPath = cast(fp.string.String) dpCopy.get;
			}
		}
		if (item.ownerTypeId != creek.types.invalidType) {
			if (nsEntry.ownerTypeId == creek.types.invalidType)
				nsEntry.ownerTypeId = item.ownerTypeId;
			if (state.types !is null)
				creek.types.setTypeNamespace(*state.types, item.ownerTypeId, destNs);
		}
		foreach (ref td; fp.dynarray.slice(item.typedefs))
			if (!registerTypedefInto(state, nsEntry.typedefs, nsEntry.typedefIndex, fp.string.slice(td.name), td.typeId, td.qualifiers))
				return false;
		foreach (ref tg; fp.dynarray.slice(item.tags))
			if (!registerTagInto(state, nsEntry.tags, nsEntry.tagIndex, fp.string.slice(tg.name), tg.typeId))
				return false;
		foreach (ref sy; fp.dynarray.slice(item.symbols)) {
			SymbolEntry copy;
			if (!cloneSymbolEntry(sy, copy)) return failEmit(state, "out of memory importing namespaced header symbol");
			if (!remapImportedOverloadSet(state, exports, copy, destNs, overrideExport, markExported)) { freeSymbolEntry(copy); return false; }
			copy.ownerNamespace = destNs;
			if (overrideExport) copy.isExported = markExported;
			if (registerSymbolInto(state, nsEntry.symbols, nsEntry.symbolIndex, copy) is null) return false;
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
		fp.string.String rendered;
		if (renderDiagnosticWithOrigin(state, state.currentCstNode, diagnose.Kind.error, message, "", rendered)) {
			state.errorMessage = rendered;
		} else {
			const copy = fp.string.clone(message);
			if (!copy.isNull) state.errorMessage = cast(fp.string.String) copy.get;
		}
	}
	return false;
}

/// Resolved original source location mapped through `OriginMap` and `SourceFileOrigin`.
struct ResolvedOrigin {
	const(char)[] filePath; /// Original file path (borrowed from `SourceFileOrigin` or `currentSourcePath`).
	const(char)[] fileText; /// Full original file text (borrowed).
	size_t startByte = 0; /// Inclusive start byte offset in `fileText`.
	size_t endByte = 0; /// Exclusive end byte offset in `fileText`.
	diagnose.LineColumn startLc; /// 1-based line and column of `startByte`.
	diagnose.LineColumn endLc; /// 1-based line and column of `endByte`.
	ecrs.registry.EntityId macroCallSite = ecrs.registry.invalidEntity; /// Enclosing macro expansion site, or `invalidEntity`.
	bool valid = false; /// True when location fields are populated.
}

/// Resolves preprocessed byte range `[expandedStart, expandedEnd)` through `unitEntity`'s `OriginMap` into original file coordinates.
///
/// Params:
///   store = Shared ECRS context holding `OriginMap` and `SourceFileOrigin`.
///   unitEntity = Preprocessed translation-unit entity carrying `OriginMap`.
///   expandedStart = Inclusive start byte in preprocessed source.
///   expandedEnd = Exclusive end byte in preprocessed source.
///   fallbackPath = Fallback path used when no `OriginMap` covers `expandedStart`.
///   fallbackText = Fallback buffer text used with `fallbackPath`.
///
/// Returns: Resolved source location, or `ResolvedOrigin.init` when unresolvable.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// const loc = resolveOriginRange(store, ecrs.registry.invalidEntity, 0, 3, "a.c", "int x;");
/// assert(loc.valid);
/// assert(loc.startLc.line == 1);
/// ---
ResolvedOrigin resolveOriginRange(ref const ecrs.context.Context store, ecrs.registry.EntityId unitEntity, size_t expandedStart, size_t expandedEnd, const(char)[] fallbackPath, const(char)[] fallbackText) @trusted {
	ResolvedOrigin resolved;
	if (unitEntity != ecrs.registry.invalidEntity) {
		if (const originMap = ecrs.context.findComponent!(doir.core.components.source.OriginMap)(store, unitEntity)) {
			const hit = doir.core.locations.lookupOrigin(*originMap, expandedStart);
			if (!hit.isNull && hit.get.fileEntity != ecrs.registry.invalidEntity) {
				if (const fileOrigin = ecrs.context.findComponent!(creek.components.source.SourceFileOrigin)(store, hit.get.fileEntity)) {
					const text = fp.string.slice(fileOrigin.text);
					immutable delta = expandedStart - hit.get.expandedStart;
					immutable rawStart = hit.get.sourceStart + delta;
					immutable clampedStart = rawStart <= text.length ? rawStart : text.length;
					immutable spanLen = expandedEnd > expandedStart ? expandedEnd - expandedStart : 0;
					immutable rawEnd = clampedStart + spanLen;
					immutable maxEnd = hit.get.sourceEnd <= text.length ? hit.get.sourceEnd : text.length;
					immutable clampedEnd = rawEnd <= maxEnd ? rawEnd : maxEnd;
					resolved.filePath = fp.string.slice(fileOrigin.path);
					resolved.fileText = text;
					resolved.startByte = clampedStart;
					resolved.endByte = clampedEnd > clampedStart ? clampedEnd : clampedStart;
					resolved.startLc = diagnose.lineColumn(text, resolved.startByte);
					resolved.endLc = diagnose.lineColumn(text, resolved.endByte);
					resolved.macroCallSite = hit.get.macroCallSite;
					resolved.valid = resolved.filePath.length > 0;
					if (resolved.valid) return resolved;
				}
			}
		}
	}
	if (fallbackPath.length == 0) return resolved;
	immutable clampedStart = expandedStart <= fallbackText.length ? expandedStart : fallbackText.length;
	immutable validEnd = expandedEnd >= clampedStart && expandedEnd <= fallbackText.length;
	immutable clampedEnd = validEnd ? expandedEnd : clampedStart;
	resolved.filePath = fallbackPath;
	resolved.fileText = fallbackText;
	resolved.startByte = clampedStart;
	resolved.endByte = clampedEnd;
	resolved.startLc = diagnose.lineColumn(fallbackText, clampedStart);
	resolved.endLc = diagnose.lineColumn(fallbackText, clampedEnd);
	resolved.valid = true;
	return resolved;
}

/// Renders one Creek diagnostic through `libdiagnose.Manager` using `OriginMap` source snippets and optional fix hint.
///
/// Params:
///   store = Shared ECRS context holding `OriginMap` and `SourceFileOrigin`.
///   unitEntity = Preprocessed unit entity carrying `OriginMap`.
///   expandedStart = Start byte offset in preprocessed source.
///   expandedEnd = End byte offset in preprocessed source.
///   fallbackPath = Fallback display file path.
///   fallbackText = Fallback text buffer when `OriginMap` has no span.
///   kind = Diagnostic severity (`error` or `warning`).
///   message = Diagnostic message text.
///   note = Optional closing note or fix-it hint text.
///   renderedOut = Receives owned rendered text on true return.
///
/// Returns: True when rendered into `renderedOut`, false when unlocated or OOM.
///
/// Examples:
/// ---
/// static import diagnose;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// fp.string.String text;
/// scope(exit) fp.string.free(text);
/// assert(renderLocatedDiagnostic(store, ecrs.registry.invalidEntity, 0, 3, "a.c", "int x;", diagnose.Kind.error, "bad decl", "", text));
/// assert(fp.string.contains(fp.string.slice(text), "bad decl"));
/// ---
bool renderLocatedDiagnostic(ref const ecrs.context.Context store, ecrs.registry.EntityId unitEntity, size_t expandedStart, size_t expandedEnd, const(char)[] fallbackPath, const(char)[] fallbackText, diagnose.Kind kind, const(char)[] message, const(char)[] note, ref fp.string.String renderedOut) @trusted {
	const origin = resolveOriginRange(store, unitEntity, expandedStart, expandedEnd, fallbackPath, fallbackText);
	if (!origin.valid) return false;

	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	if (!diagnose.addSource(manager, origin.filePath, origin.fileText)) return false;

	diagnose.Diagnostic diagnostic;
	diagnostic.kind = kind;
	const msgCopy = fp.string.clone(message);
	if (msgCopy.isNull) return false;
	diagnostic.message = cast(fp.string.String) msgCopy.get;
	diagnostic.location = diagnose.Location(diagnose.LineColumnRange(origin.filePath, origin.startLc, origin.endLc));
	if (note.length > 0) {
		const noteCopy = fp.string.clone(note);
		if (!noteCopy.isNull) diagnostic.note = cast(fp.string.String) noteCopy.get;
	}
	if (diagnose.push(manager, diagnostic) is null) {
		diagnose.free(diagnostic);
		return false;
	}
	immutable config = diagnose.render.RenderConfig(4, diagnose.render.ColorMode.plain, diagnose.render.CharSet.unicode);
	const rendered = diagnose.render.render(manager, config);
	if (rendered.isNull) return false;
	renderedOut = cast(fp.string.String) rendered.get;
	return true;
}

/// Stamps real `SourceAnnotation` and `SourceLocationValue` from `cstNode`'s `OriginMap` onto `doirEntity` (`AT-Source`, DWARF `-g`).
///
/// Params:
///   state = Active emitter state.
///   doirEntity = Emitted DOIR entity to annotate.
///   cstNode = Source CST node in `state.store`.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// EmitState state;
/// stampCstOrigin(state, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity);
/// ---
void stampCstOrigin(ref EmitState state, ecrs.registry.EntityId doirEntity, ecrs.registry.EntityId cstNode) @trusted {
	if (state.store is null || state.strings is null || doirEntity == ecrs.registry.invalidEntity || cstNode == ecrs.registry.invalidEntity)
		return;
	const syn = ecrs.context.findComponent!(parse.cst.SyntaxNode)(*state.store, cstNode);
	if (syn is null) return;
	const(char)[] fallbackText = null;
	if (state.cstRoot != ecrs.registry.invalidEntity) {
		if (const cstSource = ecrs.context.findComponent!(parse.cst.DocumentSource)(*state.store, state.cstRoot))
			fallbackText = fp.string.slice(cstSource.text);
	}
	const origin = resolveOriginRange(*state.store, state.currentUnitEntity, syn.startByte, syn.startByte + syn.byteLength, state.currentSourcePath, fallbackText);
	if (!origin.valid) return;
	immutable fileId = doir.core.strings.intern(*state.strings, origin.filePath);
	if (fileId == doir.core.strings.refused) return;
	const internedPath = doir.core.strings.text(*state.strings, fileId);
	cast(void) ecrs.context.setComponent!(doir.core.components.source.SourceAnnotation)(*state.store, doirEntity,
		doir.core.components.source.SourceAnnotation(diagnose.LineColumnRange(internedPath, origin.startLc, origin.endLc)));
	cast(void) ecrs.context.setComponent!(doir.core.components.types.SourceLocationValue)(*state.store, doirEntity,
		doir.core.components.types.SourceLocationValue(fileId, origin.startByte, origin.endByte, origin.startLc.line, origin.startLc.column));
}

/// Stamps `cstNode`'s origin onto every child appended to `blockEntity` from index `startIndex` onward that lacks a `SourceLocationValue`.
///
/// Params:
///   state = Active emitter state.
///   blockEntity = DOIR block entity whose newly appended children should be stamped.
///   startIndex = First child index in `blockEntity` to inspect.
///   cstNode = Source CST node in `state.store`.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// EmitState state;
/// stampBlockTailOrigin(state, ecrs.registry.invalidEntity, 0, ecrs.registry.invalidEntity);
/// ---
void stampBlockTailOrigin(ref EmitState state, ecrs.registry.EntityId blockEntity, size_t startIndex, ecrs.registry.EntityId cstNode) @trusted {
	if (state.store is null || blockEntity == ecrs.registry.invalidEntity || cstNode == ecrs.registry.invalidEntity)
		return;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*state.store, blockEntity);
	if (block is null) return;
	const children = fp.dynarray.slice(block.related);
	foreach (child; children[startIndex <= children.length ? startIndex : children.length .. $]) {
		if (!ecrs.context.hasComponent!(doir.core.components.types.SourceLocationValue)(*state.store, child))
			stampCstOrigin(state, child, cstNode);
	}
}

private bool renderDiagnosticWithOrigin(ref const EmitState state, ecrs.registry.EntityId cstNode, diagnose.Kind kind, const(char)[] message, const(char)[] note, ref fp.string.String renderedOut) @trusted {
	if (state.store is null || cstNode == ecrs.registry.invalidEntity) return false;
	const syn = ecrs.context.findComponent!(parse.cst.SyntaxNode)(*state.store, cstNode);
	if (syn is null) return false;
	const(char)[] fallbackText = null;
	if (state.cstRoot != ecrs.registry.invalidEntity) {
		if (const cstSource = ecrs.context.findComponent!(parse.cst.DocumentSource)(*state.store, state.cstRoot))
			fallbackText = fp.string.slice(cstSource.text);
	}
	return renderLocatedDiagnostic(*state.store, state.currentUnitEntity, syn.startByte, syn.startByte + syn.byteLength, state.currentSourcePath, fallbackText, kind, message, note, renderedOut);
}

/// Returns the type-namespace index in `state.namespaces` owning `typeId`, or `0` if none is mounted in `state`.
/// Validates the fast-path `TypeTable.typeNamespace` slot against `state.namespaces` so child-module compilation can never read a stale namespace index across `EmitState` instances.
///
/// Params:
///   state = Active emitter state.
///   typeId = Canonical `TypeId` whose type namespace is queried.
///
/// Returns: Namespace index in `state.namespaces` (`> 0`), or `0` when none exists.
///
/// Examples:
/// ---
/// static import creek.types;
/// EmitState state;
/// assert(lookupTypeNamespace(state, creek.types.invalidType) == 0);
/// ---
size_t lookupTypeNamespace(ref const EmitState state, creek.types.TypeId typeId) {
	if (typeId == creek.types.invalidType || state.types is null) return 0;
	const namespaces = fp.dynarray.slice(state.namespaces);
	immutable cachedNs = creek.types.typeOf(*state.types, typeId).typeNamespace;
	if (cachedNs > 0 && cachedNs < namespaces.length && namespaces[cachedNs].ownerTypeId == typeId)
		return cachedNs;
	foreach (nsIndex; 1 .. namespaces.length) {
		if (namespaces[nsIndex].ownerTypeId == typeId)
			return nsIndex;
	}
	return 0;
}

/// Imports an exported type namespace `exportedNs` directly as a hidden anonymous type-namespace entry on `state` so methods on types returned across private imports remain callable without leaking module names.
package bool attachHiddenTypeNamespace(ref EmitState state, ref const HeaderExports exports, ref const ExportedNamespace exportedNs) {
	if (exportedNs.ownerTypeId == creek.types.invalidType || lookupTypeNamespace(state, exportedNs.ownerTypeId) != 0)
		return true;
	NamespaceEntry hidden;
	hidden.parentIndex = 0;
	hidden.ownerTypeId = exportedNs.ownerTypeId;
	hidden.isExported = false;
	immutable destNs = fp.dynarray.size(state.namespaces);
	if (!fp.dynarray.pushBack(state.namespaces, hidden))
		return failEmit(state, "out of memory attaching transitive type namespace");
	if (state.types !is null)
		creek.types.setTypeNamespace(*state.types, exportedNs.ownerTypeId, destNs);
	auto nsEntry = &state.namespaces[destNs];
	foreach (ref td; fp.dynarray.slice(exportedNs.typedefs))
		if (!registerTypedefInto(state, nsEntry.typedefs, nsEntry.typedefIndex, fp.string.slice(td.name), td.typeId, td.qualifiers))
			return false;
	foreach (ref tg; fp.dynarray.slice(exportedNs.tags))
		if (!registerTagInto(state, nsEntry.tags, nsEntry.tagIndex, fp.string.slice(tg.name), tg.typeId))
			return false;
	foreach (ref sy; fp.dynarray.slice(exportedNs.symbols)) {
		SymbolEntry copy;
		if (!cloneSymbolEntry(sy, copy)) return failEmit(state, "out of memory importing transitive type method");
		if (!remapImportedOverloadSet(state, exports, copy, destNs, true, false)) { freeSymbolEntry(copy); return false; }
		copy.ownerNamespace = destNs;
		copy.isExported = false;
		if (registerSymbolInto(state, nsEntry.symbols, nsEntry.symbolIndex, copy) is null) return false;
	}
	return true;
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
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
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

/// Emits root-level `std.load_library` bindings for every extra `-l` library in `state.extraLibraries`.
///
/// Params:
///   state = Emitter state configured with `extraLibraries` and optional `libraryDirs`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// EmitState state;
/// scope(exit) free(state);
/// assert(ensureExtraLibraries(state));
/// ---
bool ensureExtraLibraries(ref EmitState state) @trusted {
	if (state.mode != EmitMode.executable || state.freestanding) return true;
	if (fp.dynarray.size(state.extraLibraries) == 0 || fp.dynarray.size(state.extraLibHandles) > 0)
		return true;
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable libType = doir.core.strings.intern(*state.strings, "std.library");
	immutable loadCallee = doir.core.strings.intern(*state.strings, "std.load_library");
	foreach (libIdx, ref spec; fp.dynarray.slice(state.extraLibraries)) {
		const specText = fp.string.slice(spec);
		if (specText.length == 0 || specText == "c") continue;
		ExtraLibHandle entry;
		if (!resolveExtraLibrarySpec(state, specText, entry))
			return failEmit(state, "out of memory resolving `-l` library");
		fp.string.String pathNameBuf;
		scope(exit) fp.string.free(pathNameBuf);
		fp.string.String handleNameBuf;
		scope(exit) fp.string.free(handleNameBuf);
		if (!fp.string.concatenate(pathNameBuf, "_creek_lib_path_")
			|| !fp.string.numbers.appendUnsigned(pathNameBuf, libIdx)
			|| !fp.string.concatenate(handleNameBuf, "_creek_lib_")
			|| !fp.string.numbers.appendUnsigned(handleNameBuf, libIdx)) {
			freeExtraLibHandle(entry);
			return failEmit(state, "out of memory naming `-l` library handle");
		}
		immutable litId = doir.core.strings.intern(*state.strings, fp.string.slice(pathNameBuf));
		immutable sonameId = doir.core.strings.intern(*state.strings, fp.string.slice(entry.soname));
		immutable handleId = doir.core.strings.intern(*state.strings, fp.string.slice(handleNameBuf));
		immutable doir.core.strings.StringId[1] loadArgs = [litId];
		if (doir.core.builders.pushConstant(state.rootBlock, litId, cstrType, doir.core.components.ast.bytesConstant(sonameId)) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(state.rootBlock, handleId, libType, loadCallee, loadArgs[]) == ecrs.registry.invalidEntity) {
			freeExtraLibHandle(entry);
			return failEmit(state, "out of memory emitting extra `std.load_library`");
		}
		entry.doirHandleName = handleNameBuf;
		handleNameBuf = fp.string.String.init;
		if (!fp.dynarray.pushBack(state.extraLibHandles, entry)) {
			freeExtraLibHandle(entry);
			return failEmit(state, "out of memory recording extra library handle");
		}
	}
	return true;
}

/// Resolves which DOIR `std.library` handle owns external symbol `symName`, probing loaded `-l` libraries for symbols absent from `libc.so.6`.
package doir.core.strings.StringId resolveExternLibraryHandle(ref EmitState state, const(char)[] symName) @trusted {
	immutable defaultLibc = doir.core.strings.intern(*state.strings, "_creek_libc");
	if (fp.dynarray.size(state.extraLibHandles) == 0 || symName.length == 0)
		return defaultLibc;
	if (!state.libcProbeTried) {
		state.libcProbeTried = true;
		state.libcProbeHandle = fp.io.library.loadShared("libc.so.6");
	}
	fp.string.String symCstr;
	scope(exit) fp.string.free(symCstr);
	if (!fp.string.concatenate(symCstr, symName)) return defaultLibc;
	const cptr = fp.string.slice(symCstr).ptr;
	immutable inLibc = state.libcProbeHandle !is null && fp.io.library.lookup(cptr, state.libcProbeHandle) !is null;
	if (inLibc) return defaultLibc;
	foreach (ref entry; fp.dynarray.slice(state.extraLibHandles)) {
		if (entry.loadedHandle !is null && fp.io.library.lookup(cptr, entry.loadedHandle) !is null)
			return doir.core.strings.intern(*state.strings, fp.string.slice(entry.doirHandleName));
	}
	return defaultLibc;
}

private void freeExtraLibHandle(ref ExtraLibHandle entry) @trusted {
	fp.string.free(entry.soname);
	fp.string.free(entry.doirHandleName);
	if (entry.loadedHandle !is null) {
		cast(void) fp.io.library.close(entry.loadedHandle);
		entry.loadedHandle = null;
	}
}

private bool resolveExtraLibrarySpec(ref const EmitState state, const(char)[] spec, ref ExtraLibHandle entry) @trusted {
	if (fp.string.contains(spec, "/") || fp.string.endsWith(spec, ".so") || fp.string.contains(spec, ".so.")) {
		const copy = fp.string.clone(spec);
		if (copy.isNull) return false;
		entry.soname = cast(fp.string.String) copy.get;
		entry.loadedHandle = fp.io.library.loadShared(spec);
		return true;
	}
	foreach (ref dir; fp.dynarray.slice(state.libraryDirs)) {
		fp.string.String cand;
		scope(exit) fp.string.free(cand);
		if (!fp.string.append(cand, fp.string.slice(dir), "/lib", spec, ".so"))
			return false;
		if (auto handle = fp.io.library.loadShared(fp.string.slice(cand))) {
			entry.soname = cand;
			cand = fp.string.String.init;
			entry.loadedHandle = handle;
			return true;
		}
	}
	const mapped = mapStandardLinuxSoname(spec);
	if (mapped.length > 0) {
		const copy = fp.string.clone(mapped);
		if (copy.isNull) return false;
		entry.soname = cast(fp.string.String) copy.get;
		entry.loadedHandle = fp.io.library.loadShared(mapped);
		return true;
	}
	fp.string.String fallback;
	if (!fp.string.append(fallback, "lib", spec, ".so"))
		return false;
	entry.soname = fallback;
	entry.loadedHandle = fp.io.library.loadShared(fp.string.slice(entry.soname));
	return true;
}

private const(char)[] mapStandardLinuxSoname(const(char)[] spec) @safe {
	if (spec == "m") return "libm.so.6";
	if (spec == "pthread") return "libpthread.so.0";
	if (spec == "dl") return "libdl.so.2";
	if (spec == "rt") return "librt.so.1";
	if (spec == "z") return "libz.so.1";
	if (spec == "stdc++" || spec == "c++") return "libstdc++.so.6";
	if (spec == "mvec") return "libmvec.so.1";
	return null;
}

private doir.core.strings.StringId ensureExternDoirType(ref EmitState state, ref const SymbolEntry symbol) {
	creek.types.TypeId targetType = symbol.kind == SymbolKind.externGlobal
		? creek.types.makePointer(*state.types, symbol.typeId)
		: symbol.typeId;
	if (symbol.kind == SymbolKind.functionDecl && symbol.isNoreturn) {
		immutable dedicatedFn = creek.types.cloneFunctionType(*state.types, targetType);
		if (dedicatedFn != creek.types.invalidType) targetType = dedicatedFn;
	}
	immutable doirTypeName = symbol.kind == SymbolKind.functionDecl
		? creek.emit_cxx.ensureCxxSpecialFnDoirType(state, targetType, symbol.cxxSpecialKind)
		: creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	if (doirTypeName == doir.core.strings.refused) {
		cast(void) failEmit(state, "out of memory emitting extern type");
		return doir.core.strings.refused;
	}
	if (symbol.kind == SymbolKind.functionDecl && symbol.isNoreturn) {
		immutable typeId = doir.core.strings.intern(*state.strings, "type");
		immutable doir.core.strings.StringId[1] modArgs = [doirTypeName];
		if (doir.core.builders.pushCall(state.typesBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "std.functions.mark_terminator"), modArgs[]) == ecrs.registry.invalidEntity) {
			cast(void) failEmit(state, "out of memory emitting `std.functions.mark_terminator` on extern function");
			return doir.core.strings.refused;
		}
	}
	return doirTypeName;
}

private enum ExternClaim : ubyte {
	emit,
	alreadyDone,
	failed,
}

private ExternClaim claimExternMaterialization(ref EmitState state, ref SymbolEntry symbol, const(char)[] dedupKey) {
	immutable skip = symbol.moduleBlock != ecrs.registry.invalidEntity
		? isMaterializedExtern(state, dedupKey)
		: (isDefinedAcrossUnits(state, dedupKey) || isDefinedAcrossUnitsByNsPath(state, symbol) || isMaterializedExtern(state, dedupKey));
	if (skip) {
		symbol.doirMaterialized = true;
		return ExternClaim.alreadyDone;
	}
	return recordMaterializedExtern(state, dedupKey) ? ExternClaim.emit : ExternClaim.failed;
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

	immutable doirTypeName = ensureExternDoirType(state, symbol);
	if (doirTypeName == doir.core.strings.refused) return false;

	immutable inNamespace = symbol.moduleBlock == ecrs.registry.invalidEntity
		&& symbol.ownerNamespace != 0
		&& symbol.ownerNamespace < fp.dynarray.size(state.namespaces);
	immutable inTypeNs = inNamespace && state.namespaces[symbol.ownerNamespace].ownerTypeId != creek.types.invalidType;
	const dedupKey = fp.string.size(symbol.doirName) > 0 ? fp.string.slice(symbol.doirName) : fp.string.slice(symbol.name);
	immutable claim = claimExternMaterialization(state, symbol, dedupKey);
	if (claim != ExternClaim.emit)
		return claim == ExternClaim.alreadyDone;
	if (inTypeNs)
		return materializeTypeNsExtern(state, symbol, doirTypeName);

	auto targetBlock = symbol.moduleBlock != ecrs.registry.invalidEntity
		? doir.core.builders.BlockBuilder(state.store, symbol.moduleBlock)
		: (inNamespace
			? doir.core.builders.BlockBuilder(state.store, state.namespaces[symbol.ownerNamespace].doirBlock)
			: state.rootBlock);
	const localNameText = (symbol.moduleBlock != ecrs.registry.invalidEntity || inNamespace)
		? fp.string.slice(symbol.name)
		: (fp.string.size(symbol.doirName) > 0 ? fp.string.slice(symbol.doirName) : fp.string.slice(symbol.name));
	immutable symId = doir.core.strings.intern(*state.strings, localNameText);
	immutable declEntity = doir.core.builders.pushValueless(targetBlock, symId, doirTypeName);
	if (declEntity == ecrs.registry.invalidEntity)
		return failEmit(state, "out of memory emitting extern declaration");
	if ((symbol.moduleBlock != ecrs.registry.invalidEntity || inNamespace || (symbol.isAliasDecl && !symbol.isStatic))
		&& !doir.core.builders.addFlags(*state.store, declEntity, doir.core.components.ast.Flags.Export))
		return failEmit(state, "out of memory marking export flag on extern declaration");

	if (!attachExternMetadata(state, targetBlock, symbol, symId, doirTypeName, localNameText, dedupKey, inNamespace))
		return false;
	symbol.doirMaterialized = true;
	return true;
}

/// Which extern declarations existed before a trial emission, for `forgetRootExternsSince`.
struct ExternMark {
	size_t externCount; /// Length of `EmitState.materializedExterns`.
	bool hasLibcHandle; /// `EmitState.hasLibcHandle`.
}

// bounded: `state.materializedExterns`, `state.scopes` and `state.namespaces` lengths
/// Forgets extern declarations a discarded trial emission put in `rootBlock`, after the caller truncated `rootBlock` back to its earlier length.
///
/// A trial lowering (such as deducing a lambda's return type) can be the first to reference a C function, so its declaration lands in `rootBlock` and is then cut away with the trial.
/// Without this, the symbol stays marked as emitted and later calls name a declaration that no longer exists.
/// Declarations placed in a module or namespace block were not truncated and stay recorded.
///
/// Params:
///   state = Emitter state.
///   mark = `ExternMark(fp.dynarray.size(state.materializedExterns), state.hasLibcHandle)` taken before the trial.
///
/// Examples:
/// ---
/// EmitState state;
/// immutable mark = ExternMark(0, false);
/// state.hasLibcHandle = true;
/// forgetRootExternsSince(state, mark);
/// assert(!state.hasLibcHandle);
/// ---
void forgetRootExternsSince(ref EmitState state, ExternMark mark) {
	state.hasLibcHandle = mark.hasLibcHandle;
	size_t index = mark.externCount;
	while (index < fp.dynarray.size(state.materializedExterns)) {
		const key = fp.string.slice(state.materializedExterns[index]);
		if (isExternKeptOutsideRoot(state, key)) {
			++index;
			continue;
		}
		forgetRootExternSymbols(state, key);
		fp.string.free(state.materializedExterns[index]);
		fp.dynarray.removeAt(state.materializedExterns, index);
	}
}

/// Name `rootBlock` binds the C library's `errno` accessor under; distinct from any header's `__errno_location` so the two never collide (`CK-Errno`).
enum errnoLocationDoirName = "_creek_errno_location";

/// Emits a call to the C library's `__errno_location()` into `state.activeBlock`, declaring it on first use (`CK-Errno`).
///
/// Params:
///   state = Emitter state, hosted (not freestanding).
///
/// Returns: The `int *` value naming this thread's `errno`, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// EmitState state;
/// assert(emitErrnoLocation(state) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitErrnoLocation(ref EmitState state) {
	if (state.types is null || state.strings is null || state.freestanding) return doir.core.strings.refused;
	immutable intType = creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	immutable intPointer = creek.types.makePointer(*state.types, intType);
	SymbolEntry symbol;
	scope(exit) freeSymbolEntry(symbol);
	const nameCopy = fp.string.clone(errnoLocationDoirName);
	const linkCopy = fp.string.clone("__errno_location");
	if (nameCopy.isNull || linkCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!linkCopy.isNull) { auto owned = cast(fp.string.String) linkCopy.get; fp.string.free(owned); }
		cast(void) failEmit(state, "out of memory declaring `errno` accessor");
		return doir.core.strings.refused;
	}
	symbol.name = cast(fp.string.String) nameCopy.get;
	symbol.linkName = cast(fp.string.String) linkCopy.get;
	symbol.kind = SymbolKind.functionDecl;
	symbol.typeId = creek.types.makeFunction(*state.types, intPointer, null, creek.types.VariadicKind.fixed);
	if (symbol.typeId == creek.types.invalidType || !materializeExternSymbol(state, symbol)) return doir.core.strings.refused;
	immutable pointerDoir = emitTypeName(state, intPointer);
	immutable location = freshName(state, "_errno_");
	immutable doir.core.strings.StringId[0] noArguments;
	if (pointerDoir == doir.core.strings.refused
		|| doir.core.builders.pushCall(state.activeBlock, location, pointerDoir, doir.core.strings.intern(*state.strings, errnoLocationDoirName), noArguments[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	return location;
}

// bounded: `state.scopes` and `state.namespaces` lengths, finding a module- or namespace-placed declaration of `key`
private bool isExternKeptOutsideRoot(ref const EmitState state, const(char)[] key) {
	foreach (ref frame; fp.dynarray.slice(state.scopes))
		foreach (ref symbol; fp.dynarray.slice(frame.symbols))
			if (externDedupKey(symbol) == key && !isRootPlacedExtern(state, symbol)) return true;
	foreach (ref namespaceEntry; fp.dynarray.slice(state.namespaces))
		foreach (ref symbol; fp.dynarray.slice(namespaceEntry.symbols))
			if (externDedupKey(symbol) == key && !isRootPlacedExtern(state, symbol)) return true;
	return false;
}

// bounded: `state.scopes` and `state.namespaces` lengths, clearing `doirMaterialized` on every symbol declared under `key`
private void forgetRootExternSymbols(ref EmitState state, const(char)[] key) {
	foreach (ref frame; fp.dynarray.slice(state.scopes))
		foreach (ref symbol; fp.dynarray.slice(frame.symbols))
			if (externDedupKey(symbol) == key) symbol.doirMaterialized = false;
	foreach (ref namespaceEntry; fp.dynarray.slice(state.namespaces))
		foreach (ref symbol; fp.dynarray.slice(namespaceEntry.symbols))
			if (externDedupKey(symbol) == key) symbol.doirMaterialized = false;
}

private const(char)[] externDedupKey(ref const SymbolEntry symbol) {
	if (symbol.kind != SymbolKind.functionDecl && symbol.kind != SymbolKind.externGlobal) return null;
	return fp.string.size(symbol.doirName) > 0 ? fp.string.slice(symbol.doirName) : fp.string.slice(symbol.name);
}

private bool isRootPlacedExtern(ref const EmitState state, ref const SymbolEntry symbol) {
	if (symbol.moduleBlock != ecrs.registry.invalidEntity) return false;
	immutable inNamespace = symbol.ownerNamespace != 0 && symbol.ownerNamespace < fp.dynarray.size(state.namespaces);
	return !inNamespace || state.namespaces[symbol.ownerNamespace].ownerTypeId != creek.types.invalidType;
}

private bool isDefinedAcrossUnitsByNsPath(ref const EmitState state, ref const SymbolEntry symbol) {
	if (symbol.ownerNamespace == 0 || symbol.ownerNamespace >= fp.dynarray.size(state.namespaces))
		return false;
	const fullNs = fp.string.slice(state.namespaces[symbol.ownerNamespace].fullPath);
	if (fullNs.length == 0) return false;
	const joined = fp.string.joined(fullNs, "::", fp.string.slice(symbol.name));
	if (joined.isNull) return false;
	auto owned = cast(fp.string.String) joined.get;
	scope(exit) fp.string.free(owned);
	return isDefinedAcrossUnits(state, fp.string.slice(owned));
}

private bool materializeTypeNsExtern(ref EmitState state, ref SymbolEntry symbol, doir.core.strings.StringId doirTypeName) {
	immutable rootSymId = freshName(state, "_c_nsx_");
	immutable declEntity = doir.core.builders.pushValueless(state.rootBlock, rootSymId, doirTypeName);
	if (declEntity == ecrs.registry.invalidEntity)
		return failEmit(state, "out of memory emitting type-namespace extern declaration");
	immutable nsBlockEnt = state.namespaces[symbol.ownerNamespace].doirBlock;
	if (nsBlockEnt != ecrs.registry.invalidEntity) {
		auto nsBlock = doir.core.builders.BlockBuilder(state.store, nsBlockEnt);
		immutable leafId = doir.core.strings.intern(*state.strings, fp.string.slice(symbol.name));
		immutable aliasEnt = doir.core.builders.pushAlias(nsBlock, leafId, rootSymId);
		if (aliasEnt == ecrs.registry.invalidEntity || !doir.core.builders.addFlags(*state.store, aliasEnt, doir.core.components.ast.Flags.Export))
			return failEmit(state, "out of memory aliasing type-namespace extern declaration");
	} else {
		fp.string.free(symbol.doirName);
		const copy = fp.string.clone(doir.core.strings.text(*state.strings, rootSymId));
		if (copy.isNull) return failEmit(state, "out of memory naming enum-namespace extern");
		symbol.doirName = cast(fp.string.String) copy.get;
	}
	const rootText = doir.core.strings.text(*state.strings, rootSymId);
	if (fp.string.size(symbol.rootDoirName) == 0) {
		const rootCopy = fp.string.clone(rootText);
		if (!rootCopy.isNull) symbol.rootDoirName = cast(fp.string.String) rootCopy.get;
	}
	if (!attachExternMetadata(state, state.rootBlock, symbol, rootSymId, doirTypeName, fp.string.slice(symbol.name), rootText, true))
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
		immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
		immutable linkTextId = doir.core.strings.intern(*state.strings, fp.string.slice(symbol.linkName));
		if (doir.core.builders.pushConstant(targetBlock, linkLitName, cstrType, doir.core.components.ast.bytesConstant(linkTextId)) == ecrs.registry.invalidEntity)
			return failEmit(state, "out of memory emitting symbol rename literal");
		immutable renameCallee = doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name");
		immutable doir.core.strings.StringId[2] renameArgs = [symId, linkLitName];
		if (doir.core.builders.pushCall(targetBlock, doir.core.strings.unnamed, doirTypeName, renameCallee, renameArgs[]) == ecrs.registry.invalidEntity)
			return failEmit(state, "out of memory emitting set_symbol_name");
	} else if (symbol.moduleBlock == ecrs.registry.invalidEntity && !symbol.isUnmangled
		&& (inNamespace || symbol.methodRecordType != creek.types.invalidType)) {
		creek.emit_ns.DeclAttrInfo synthAttrs;
		synthAttrs.isStaticMethod = symbol.isStaticMethod;
		immutable qualRef = doir.core.strings.intern(*state.strings, dedupKey);
		immutable entKind = symbol.kind == SymbolKind.externGlobal
			? creek.emit_ns.MangleEntityKind.variable_
			: creek.emit_ns.MangleEntityKind.function_;
		immutable varMut = symbol.isConst ? creek.emit_ns.MangleVarMutability.const_ : creek.emit_ns.MangleVarMutability.mutable_;
		auto mangleOpts = creek.emit_ns.CxxMangleOptions(varMut);
		mangleOpts.specialKind = symbol.cxxSpecialKind;
		mangleOpts.isVirtual = symbol.isCxxVirtual;
		mangleOpts.selfRefKind = symbol.methodRefKind;
		if (!creek.emit_ns.applyCxxSymbolMangling(state, qualRef, doirTypeName, fp.string.slice(symbol.name), symbol.typeId, symbol.ownerNamespace, symbol.methodRecordType, symbol.methodQuals, synthAttrs, entKind, mangleOpts))
			return false;
	}
	if (symbol.kind == SymbolKind.functionDecl && symbol.moduleBlock == ecrs.registry.invalidEntity) {
		immutable markRef = doir.core.strings.intern(*state.strings, dedupKey);
		if (symbol.isCxxNoexcept && !creek.emit_cxx.emitFunctionFlagMark(state, markRef, "std.symbols.mark_no_unwind"))
			return false;
		immutable inTypeRecord = symbol.methodRecordType != creek.types.invalidType
			|| (symbol.ownerNamespace != 0 && symbol.ownerNamespace < fp.dynarray.size(state.namespaces)
				&& state.namespaces[symbol.ownerNamespace].ownerTypeId != creek.types.invalidType);
		if (inTypeRecord && !symbol.isStaticMethod && !creek.emit_cxx.emitFunctionFlagMark(state, markRef, "creek.cxx.mark_member"))
			return false;
	}
	if (!symbol.isAliasDecl && ((state.mode == EmitMode.executable && !state.freestanding) || (state.mode == EmitMode.headerModule && state.bindHeaderExternsToLibc))) {
		const probeSym = fp.string.size(symbol.linkName) > 0 ? fp.string.slice(symbol.linkName) : localNameText;
		immutable libId = resolveExternLibraryHandle(state, probeSym);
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
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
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

/// Whether a type conversion is implicit (assignment/call/return) or an explicit C cast (`(T)expr`).
enum ConvertContext : ubyte {
	implicit_, /// Implicit conversion: rejects discarding `const` / `constant` pointer qualifiers (`CK-Mutability`).
	explicitCast, /// Explicit cast `(T)expr`: permits casting away `const` / `constant` per ISO C23.
}

/// Whether an expression being converted to a pointer is an ISO C23 null pointer constant (`0`, `((void *)0)`, `nullptr`).
enum NullPtrConst : ubyte {
	no,
	yes,
}

// bounded: 2 steps, at most one pointer-to-u64 hop before scalar conversion
/// Emits a DOIR conversion from `fromType` to `toType`, returning `sourceName` unchanged when no cast is needed.
///
/// Params:
///   state = Emitter state.
///   sourceName = Interned DOIR SSA binding holding the input value.
///   fromType = Source canonical C23 type.
///   toType = Destination canonical C23 type.
///   context = Implicit conversion vs explicit C cast.
///   nullPtrConst = Whether `sourceName` is an ISO C23 null pointer constant.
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
doir.core.strings.StringId emitConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, ConvertContext context = ConvertContext.implicit_, NullPtrConst nullPtrConst = NullPtrConst.no) {
	if (fromType == toType) return sourceName;
	const fromInfo = creek.types.typeOf(*state.types, fromType);
	const toInfo = creek.types.typeOf(*state.types, toType);
	immutable fromKind = fromInfo.kind;
	immutable toKind = toInfo.kind;
	if (toKind == creek.types.TypeKind.void_) return sourceName;
	if (!validateExplicitOnlyConvert(state, fromInfo, toInfo, context)) return doir.core.strings.refused;
	if (fromKind == toKind && fromInfo.distinctBase == creek.types.invalidType && toInfo.distinctBase == creek.types.invalidType && creek.types.isIntegerKind(fromKind) && fromKind != creek.types.TypeKind.bitInt_)
		return sourceName;

	immutable destDoirType = emitTypeName(state, toType);
	if (destDoirType == doir.core.strings.refused) return doir.core.strings.refused;

	immutable special = emitSpecialConvert(state, sourceName, fromType, toType, fromInfo, toInfo, destDoirType, context, nullPtrConst);
	if (special != doir.core.strings.unnamed) return special;
	if (toKind == creek.types.TypeKind.bool_) {
		immutable flag = emitToU1(state, sourceName, fromType);
		if (flag == doir.core.strings.refused) return doir.core.strings.refused;
		return emitUnaryCall(state, destDoirType, "std.numbers.widen", flag);
	}
	if (fromKind == creek.types.TypeKind.void_ || toKind == creek.types.TypeKind.record)
		return emitRecordOrVoidConvert(state, sourceName, fromType, toType, destDoirType);
	if (fromKind == creek.types.TypeKind.slice || toKind == creek.types.TypeKind.slice)
		return emitSliceTypeConvert(state, sourceName, fromType, toType, destDoirType, context);
	if ((fromKind == creek.types.TypeKind.pointer || fromKind == creek.types.TypeKind.array || fromKind == creek.types.TypeKind.comptimeString) && toKind == creek.types.TypeKind.pointer)
		return emitPointerConvert(state, sourceName, fromType, toType, destDoirType, context, nullPtrConst);
	return emitScalarConvert(state, sourceName, fromType, toType, fromKind, toKind, destDoirType, context, nullPtrConst);
}

private bool validateExplicitOnlyConvert(ref EmitState state, ref const creek.types.CType fromInfo, ref const creek.types.CType toInfo, ConvertContext context) {
	if (context == ConvertContext.explicitCast) return true;
	if (fromInfo.isScopedEnum || toInfo.isScopedEnum)
		return failEmit(state, "scoped `enum struct` does not implicitly convert; use an explicit cast");
	if (fromInfo.isNominalDistinct || toInfo.isNominalDistinct)
		return failEmit(state, "`creek::Distinct` type does not implicitly convert; use an explicit cast");
	return true;
}

private doir.core.strings.StringId emitSpecialConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, ref const creek.types.CType fromInfo, ref const creek.types.CType toInfo, doir.core.strings.StringId destDoirType, ConvertContext context, NullPtrConst nullPtrConst) {
	if (fromInfo.isNominalDistinct || toInfo.isNominalDistinct)
		return emitDistinctTypeConvert(state, sourceName, fromType, toType, destDoirType, context, nullPtrConst);
	if (fromInfo.kind == creek.types.TypeKind.nullptrT || toInfo.kind == creek.types.TypeKind.nullptrT)
		return emitNullptrTConvert(state, sourceName, fromInfo, toInfo, destDoirType, nullPtrConst);
	if (fromInfo.kind == creek.types.TypeKind.bitInt_ || toInfo.kind == creek.types.TypeKind.bitInt_)
		return creek.emit_bitint.emitBitIntConvert(state, sourceName, fromType, toType, context, nullPtrConst);
	if (fromInfo.kind == creek.types.TypeKind.vector_ || toInfo.kind == creek.types.TypeKind.vector_)
		return emitVectorTypeConvert(state, sourceName, fromType, toType, destDoirType, context);
	if (fromInfo.kind == creek.types.TypeKind.doirType || toInfo.kind == creek.types.TypeKind.doirType)
		return emitDoirTypeConvert(state, sourceName, fromType, toType, destDoirType);
	if (fromInfo.kind == creek.types.TypeKind.typeParam || toInfo.kind == creek.types.TypeKind.typeParam)
		return emitUnaryCall(state, destDoirType, "creek.ops.poly_convert", sourceName);
	if (creek.types.isComplexKind(fromInfo.kind) || creek.types.isComplexKind(toInfo.kind))
		return emitComplexConvert(state, sourceName, fromType, toType);
	if (fromInfo.kind == creek.types.TypeKind.record)
		return emitRecordConversion(state, sourceName, fromType, toType, destDoirType, context);
	return doir.core.strings.unnamed;
}

/// Converts an already-emitted rvalue `value` to `toType`, forwarding null-pointer-constant tracking (`isNullPtrConst`).
///
/// Params:
///   state = Emitter state.
///   value = Emitted rvalue to convert.
///   toType = Destination canonical type.
///   context = Implicit vs explicit cast context.
///
/// Returns: Converted DOIR SSA binding id, or `doir.core.strings.refused` on failure.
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
/// immutable emitted = emitRuntimeInteger(state, intId, 0, SignKind.positive);
/// EmittedValue zeroVal = EmittedValue(emitted, intId, false, false, true);
/// zeroVal.isNullPtrConst = true;
/// immutable ptrId = creek.types.makePointer(types, intId);
/// assert(emitConvertValue(state, zeroVal, ptrId) != doir.core.strings.refused);
/// ---
doir.core.strings.StringId emitConvertValue(ref EmitState state, const EmittedValue value, creek.types.TypeId toType, ConvertContext context = ConvertContext.implicit_) {
	checkParamPointerEscape(state, value, toType);
	immutable nullKind = value.isNullPtrConst ? NullPtrConst.yes : NullPtrConst.no;
	return emitConvert(state, value.doirName, value.typeId, toType, context, nullKind);
}

/// Marks tracked member parameter `slot` as having mutated its pointee (`-Wsuggest-const`).
package void markParamPointeeMutated(ref EmitState state, size_t slot) {
	if (slot == fp.pointer.notFound || state.paramScopeDepth >= fp.dynarray.size(state.scopes))
		return;
	auto syms = &state.scopes[state.paramScopeDepth].symbols;
	if (slot < fp.dynarray.size(*syms))
		(*syms)[slot].pointeeMutated = true;
}

/// Conservatively marks all tracked member parameters in the active function as mutated (used for inline `language "doir"` blocks).
package void markAllTrackedParamsMutated(ref EmitState state) {
	if (state.paramScopeDepth >= fp.dynarray.size(state.scopes)) return;
	foreach (ref sym; fp.dynarray.slice(state.scopes[state.paramScopeDepth].symbols)) {
		if (sym.isMemberParam) sym.pointeeMutated = true;
	}
}

/// Marks a tracked member receiver as mutated when a pointer derived from it escapes into a non-`const` pointer, mutable slice, or variadic sink (`-Wsuggest-const`).
package void checkParamPointerEscape(ref EmitState state, ref const EmittedValue value, creek.types.TypeId targetType) {
	if (value.paramPointerSlot == fp.pointer.notFound || state.types is null) return;
	if (targetType == creek.types.invalidType) {
		markParamPointeeMutated(state, value.paramPointerSlot);
		return;
	}
	const targetInfo = &creek.types.typeOf(*state.types, targetType);
	if (targetInfo.kind == creek.types.TypeKind.pointer) {
		if ((cast(ubyte) targetInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) == 0)
			markParamPointeeMutated(state, value.paramPointerSlot);
		return;
	}
	if (targetInfo.kind == creek.types.TypeKind.slice) {
		if (!targetInfo.arrayConstElements) markParamPointeeMutated(state, value.paramPointerSlot);
		return;
	}
	if (creek.types.isIntegerKind(targetInfo.kind))
		markParamPointeeMutated(state, value.paramPointerSlot);
}

private doir.core.strings.StringId emitNullptrTConvert(ref EmitState state, doir.core.strings.StringId sourceName, ref const creek.types.CType fromInfo, ref const creek.types.CType toInfo, doir.core.strings.StringId destDoirType, NullPtrConst nullPtrConst) {
	if (fromInfo.kind == creek.types.TypeKind.nullptrT && toInfo.kind == creek.types.TypeKind.nullptrT)
		return sourceName;
	if (fromInfo.kind == creek.types.TypeKind.nullptrT) {
		if (toInfo.kind == creek.types.TypeKind.bool_)
			return emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.bool_), 0UL, SignKind.positive);
		if (toInfo.kind == creek.types.TypeKind.pointer)
			return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
		cast(void) failEmit(state, "cannot convert `nullptr_t` to non-pointer, non-`bool` type");
		return doir.core.strings.refused;
	}
	if (nullPtrConst == NullPtrConst.yes) {
		immutable compNull = freshName(state, "_cnp_");
		immutable doir.core.strings.StringId[0] emptyArgs;
		if (doir.core.builders.pushCall(state.activeBlock, compNull, destDoirType, doir.core.strings.intern(*state.strings, "std.pointers.null"), emptyArgs[]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return state.emitPureComptime ? compNull : emitUnaryCall(state, destDoirType, "std.comptime_to_runtime", compNull);
	}
	cast(void) failEmit(state, "only a null pointer constant or `nullptr_t` can convert to `nullptr_t`");
	return doir.core.strings.refused;
}

private doir.core.strings.StringId emitRecordConversion(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, doir.core.strings.StringId destDoirType, ConvertContext context) {
	if (creek.types.typeOf(*state.types, fromType).specialRecord == creek.types.SpecialRecordKind.lambdaClosure
		&& creek.types.typeOf(*state.types, toType).kind == creek.types.TypeKind.pointer
		&& creek.types.typeOf(*state.types, creek.types.typeOf(*state.types, toType).inner).kind == creek.types.TypeKind.function_) {
		return creek.emit_lambda.emitLambdaToFnPtr(state, fromType, toType, destDoirType);
	}
	if (creek.types.typeOf(*state.types, toType).specialRecord == creek.types.SpecialRecordKind.functionRef) {
		EmittedValue bound;
		immutable fnRefOutcome = creek.emit_lambda.tryConvertToFunctionRef(state, EmittedValue(sourceName, fromType, false, false, true), toType, bound);
		if (fnRefOutcome == creek.emit_lambda.FnRefConvertOutcome.matched) return bound.doirName;
		if (fnRefOutcome == creek.emit_lambda.FnRefConvertOutcome.failed) return doir.core.strings.refused;
	}
	immutable convCtx = context == ConvertContext.explicitCast
		? creek.emit_operator.ConversionContext.explicitCast
		: creek.emit_operator.ConversionContext.implicit_;
	EmittedValue convRes;
	immutable outcome = creek.emit_operator.tryEmitConversion(state, EmittedValue(sourceName, fromType, false, false, true), toType, convCtx, 0, convRes);
	if (outcome == creek.emit_operator.OperatorOutcome.matched) return convRes.doirName;
	if (outcome == creek.emit_operator.OperatorOutcome.failed) return doir.core.strings.refused;
	return emitRecordOrVoidConvert(state, sourceName, fromType, toType, destDoirType);
}

private doir.core.strings.StringId emitScalarConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, creek.types.TypeKind fromKind, creek.types.TypeKind toKind, doir.core.strings.StringId destDoirType, ConvertContext context, NullPtrConst nullPtrConst) {
	if (creek.types.isFloatKind(fromKind) || creek.types.isFloatKind(toKind)) {
		if (fromKind == creek.types.TypeKind.pointer || toKind == creek.types.TypeKind.pointer) {
			cast(void) failEmit(state, "cannot convert between pointer and floating-point type");
			return doir.core.strings.refused;
		}
		return emitUnaryCall(state, destDoirType, "std.numbers.float_convert", sourceName);
	}
	if (fromKind == creek.types.TypeKind.pointer && creek.types.isIntegerKind(toKind)) {
		if (context == ConvertContext.implicit_) {
			cast(void) failEmit(state, "cannot implicitly convert pointer to integer without a cast");
			return doir.core.strings.refused;
		}
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable asU64 = emitUnaryCall(state, doir.core.strings.intern(*state.strings, "creek.types.c_ulong"), "std.reinterpret_bits", sourceName);
		return emitConvert(state, asU64, u64Id, toType, ConvertContext.explicitCast);
	}
	if (creek.types.isIntegerKind(fromKind) && toKind == creek.types.TypeKind.pointer) {
		if (context == ConvertContext.implicit_ && nullPtrConst != NullPtrConst.yes) {
			cast(void) failEmit(state, "cannot implicitly convert integer to pointer without a cast");
			return doir.core.strings.refused;
		}
		immutable u64Id = creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_);
		immutable asU64 = emitConvert(state, sourceName, fromType, u64Id, ConvertContext.explicitCast);
		return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", asU64);
	}
	immutable fromBits = creek.types.scalarBits(fromKind);
	immutable toBits = creek.types.scalarBits(toKind);
	if (fromBits == toBits) return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
	if (fromBits < toBits) return emitUnaryCall(state, destDoirType, "std.numbers.widen", sourceName);
	return emitUnaryCall(state, destDoirType, "std.numbers.truncate", sourceName);
}

private doir.core.strings.StringId emitRecordOrVoidConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, doir.core.strings.StringId destDoirType) {
	const fromInfo = creek.types.typeOf(*state.types, fromType);
	const toInfo = creek.types.typeOf(*state.types, toType);
	if (fromInfo.kind == creek.types.TypeKind.void_) {
		cast(void) failEmit(state, "cannot convert void value");
		return doir.core.strings.refused;
	}
	if (fromInfo.kind != creek.types.TypeKind.record || toInfo.kind != creek.types.TypeKind.record) {
		cast(void) failEmit(state, "cannot convert between struct/union and scalar or pointer type");
		return doir.core.strings.refused;
	}
	const fromTag = fp.string.slice(fromInfo.tagName);
	const toTag = fp.string.slice(toInfo.tagName);
	if (fromTag.length == 0 || toTag.length == 0 || fromTag != toTag
		|| creek.types.typeSizeBytes(*state.types, fromType) != creek.types.typeSizeBytes(*state.types, toType)) {
		cast(void) failEmit(state, "cannot convert between incompatible struct/union types");
		return doir.core.strings.refused;
	}
	return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
}

private doir.core.strings.StringId emitSliceTypeConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, doir.core.strings.StringId destDoirType, ConvertContext context) {
	const fromInfo = creek.types.typeOf(*state.types, fromType);
	const toInfo = creek.types.typeOf(*state.types, toType);
	if (fromInfo.kind == creek.types.TypeKind.slice && toInfo.kind == creek.types.TypeKind.slice) {
		if (fromInfo.inner != toInfo.inner) {
			cast(void) failEmit(state, "cannot convert between slices of different element types");
			return doir.core.strings.refused;
		}
		if (context == ConvertContext.implicit_ && fromInfo.arrayConstElements && !toInfo.arrayConstElements) {
			cast(void) failEmit(state, "cannot implicitly discard `const` qualifier from slice elements");
			return doir.core.strings.refused;
		}
		immutable srcDoir = emitTypeName(state, fromType);
		immutable srcPtrDoir = emitTypeName(state, creek.types.makePointer(*state.types, fromType));
		immutable dstPtrDoir = emitTypeName(state, creek.types.makePointer(*state.types, toType));
		immutable slot = emitUnaryCall(state, srcPtrDoir, "std.stack.allocate", srcDoir);
		if (slot == doir.core.strings.refused || emitBinaryCall(state, srcDoir, "std.pointers.store", slot, sourceName) == doir.core.strings.refused)
			return doir.core.strings.refused;
		immutable castPtr = emitUnaryCall(state, dstPtrDoir, "std.reinterpret_bits", slot);
		return emitUnaryCall(state, destDoirType, "std.pointers.load", castPtr);
	}
	if (fromInfo.kind == creek.types.TypeKind.slice) {
		cast(void) failEmit(state, "slices do not implicitly convert to pointers or scalars; use `creek::pointer(s)` or `creek::length(s)`");
		return doir.core.strings.refused;
	}
	cast(void) failEmit(state, "cannot convert expression to slice type");
	return doir.core.strings.refused;
}

private doir.core.strings.StringId emitDistinctTypeConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, doir.core.strings.StringId destDoirType, ConvertContext context, NullPtrConst nullPtrConst) {
	immutable fromBase = unwrapDistinctBase(*state.types, fromType);
	immutable toBase = unwrapDistinctBase(*state.types, toType);
	if (fromBase == toBase) {
		if (creek.types.typeOf(*state.types, fromBase).kind == creek.types.TypeKind.record)
			return bitcastAggregateThroughSlot(state, sourceName, fromType, toType, destDoirType);
		return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
	}
	immutable srcBaseDoir = emitTypeName(state, fromBase);
	immutable rawSrc = fromBase == fromType
		? sourceName
		: (creek.types.typeOf(*state.types, fromBase).kind == creek.types.TypeKind.record
			? bitcastAggregateThroughSlot(state, sourceName, fromType, fromBase, srcBaseDoir)
			: emitUnaryCall(state, srcBaseDoir, "std.reinterpret_bits", sourceName));
	if (rawSrc == doir.core.strings.refused) return doir.core.strings.refused;
	immutable convertedBase = emitConvert(state, rawSrc, fromBase, toBase, context, nullPtrConst);
	if (convertedBase == doir.core.strings.refused) return doir.core.strings.refused;
	if (toBase == toType) return convertedBase;
	if (creek.types.typeOf(*state.types, toBase).kind == creek.types.TypeKind.record)
		return bitcastAggregateThroughSlot(state, convertedBase, toBase, toType, destDoirType);
	return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", convertedBase);
}

private creek.types.TypeId unwrapDistinctBase(ref const creek.types.TypeTable types, creek.types.TypeId id) {
	creek.types.TypeId currentType = id;
	for (size_t step = 0; step < 16; ++step) {
		const info = &creek.types.typeOf(types, currentType);
		if (!info.isNominalDistinct || info.distinctBase == creek.types.invalidType) break;
		currentType = info.distinctBase;
	}
	return currentType;
}

private doir.core.strings.StringId bitcastAggregateThroughSlot(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, doir.core.strings.StringId destDoirType) {
	immutable srcDoir = emitTypeName(state, fromType);
	immutable srcPtrDoir = emitTypeName(state, creek.types.makePointer(*state.types, fromType));
	immutable dstPtrDoir = emitTypeName(state, creek.types.makePointer(*state.types, toType));
	immutable slot = emitUnaryCall(state, srcPtrDoir, "std.stack.allocate", srcDoir);
	if (slot == doir.core.strings.refused || emitBinaryCall(state, srcDoir, "std.pointers.store", slot, sourceName) == doir.core.strings.refused)
		return doir.core.strings.refused;
	immutable castPtr = emitUnaryCall(state, dstPtrDoir, "std.reinterpret_bits", slot);
	return emitUnaryCall(state, destDoirType, "std.pointers.load", castPtr);
}

private doir.core.strings.StringId emitVectorTypeConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, doir.core.strings.StringId destDoirType, ConvertContext context) {
	if (context == ConvertContext.explicitCast && creek.types.typeSizeBytes(*state.types, fromType) == creek.types.typeSizeBytes(*state.types, toType))
		return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
	cast(void) failEmit(state, "cannot convert between incompatible `creek::Vector` and non-matching types");
	return doir.core.strings.refused;
}

/// Returns true when two pointer pointee types are C23-compatible (ignoring top-level qualifiers).
///
/// Params:
///   types = Canonical type table.
///   fromInner = Source pointee `TypeId`.
///   toInner = Destination pointee `TypeId`.
///
/// Returns: True when pointers to `fromInner` and `toInner` are compatible.
///
/// Examples:
/// ---
/// static import creek.types;
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable voidId = creek.types.builtinType(types, creek.types.TypeKind.void_);
/// assert(pointerTargetTypesCompatible(types, intId, voidId));
/// ---
package bool pointerTargetTypesCompatible(ref const creek.types.TypeTable types, creek.types.TypeId fromInner, creek.types.TypeId toInner) {
	if (fromInner == toInner) return true;
	const fromInfo = creek.types.typeOf(types, fromInner);
	const toInfo = creek.types.typeOf(types, toInner);
	if (fromInfo.kind == creek.types.TypeKind.void_ || toInfo.kind == creek.types.TypeKind.void_)
		return fromInfo.kind != creek.types.TypeKind.function_ && toInfo.kind != creek.types.TypeKind.function_;
	if (fromInfo.isNominalDistinct || toInfo.isNominalDistinct)
		return false;
	if (fromInfo.kind == creek.types.TypeKind.function_ && toInfo.kind == creek.types.TypeKind.function_) {
		if (fromInfo.inner != toInfo.inner || fromInfo.variadic != toInfo.variadic) return false;
		const fromParams = fp.dynarray.slice(fromInfo.parameters);
		const toParams = fp.dynarray.slice(toInfo.parameters);
		if (fromParams.length != toParams.length) return false;
		foreach (index; 0 .. fromParams.length)
			if (fromParams[index] != toParams[index]) return false;
		return true;
	}
	if (fromInfo.kind == creek.types.TypeKind.record && toInfo.kind == creek.types.TypeKind.record) {
		const fromTag = fp.string.slice(fromInfo.tagName);
		const toTag = fp.string.slice(toInfo.tagName);
		return fromTag.length > 0 && fromTag == toTag;
	}
	if (fromInfo.kind == creek.types.TypeKind.array && toInfo.kind == creek.types.TypeKind.array)
		return fromInfo.inner == toInfo.inner && (fromInfo.arraySize == toInfo.arraySize || fromInfo.arraySize == 0 || toInfo.arraySize == 0);
	return false;
}

private doir.core.strings.StringId emitPointerConvert(ref EmitState state, doir.core.strings.StringId sourceName, creek.types.TypeId fromType, creek.types.TypeId toType, doir.core.strings.StringId destDoirType, ConvertContext context, NullPtrConst nullPtrConst) {
	if (context == ConvertContext.implicit_ && nullPtrConst != NullPtrConst.yes) {
		if (pointerDropsConst(*state.types, fromType, toType)) {
			cast(void) failEmit(state, "cannot implicitly discard `const` qualifier from pointer");
			return doir.core.strings.refused;
		}
		const fromInfo = creek.types.typeOf(*state.types, fromType);
		const toInfo = creek.types.typeOf(*state.types, toType);
		immutable fromInner = fromInfo.kind == creek.types.TypeKind.comptimeString
			? creek.types.builtinType(*state.types, creek.types.TypeKind.char_)
			: fromInfo.inner;
		if (!pointerTargetTypesCompatible(*state.types, fromInner, toInfo.inner)) {
			cast(void) failEmit(state, "cannot implicitly convert between incompatible pointer types without a cast");
			return doir.core.strings.refused;
		}
	}
	return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
}

/// Returns true when converting `fromType` to `toType` drops a `const` pointee qualifier at any indirection level.
///
/// Params:
///   types = Canonical C23 type table.
///   fromType = Source type being converted.
///   toType = Destination type being converted to.
///
/// Returns: True if any indirection level loses `PointerQualifiers.const_`, or false otherwise.
///
/// Examples:
/// ---
/// static import creek.types;
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable constPtr = creek.types.makePointer(types, intId, creek.types.PointerQualifiers.const_);
/// immutable mutPtr = creek.types.makePointer(types, intId);
/// assert(pointerDropsConst(types, constPtr, mutPtr));
/// assert(!pointerDropsConst(types, mutPtr, constPtr));
/// ---
bool pointerDropsConst(ref const creek.types.TypeTable types, creek.types.TypeId fromType, creek.types.TypeId toType) {
	creek.types.TypeId curFrom = fromType;
	creek.types.TypeId curTo = toType;
	foreach (step; 0 .. 32) {
		const fromInfo = creek.types.typeOf(types, curFrom);
		const toInfo = creek.types.typeOf(types, curTo);
		if (fromInfo.kind == creek.types.TypeKind.comptimeString && toInfo.kind == creek.types.TypeKind.pointer) {
			immutable dstConst = (cast(ubyte) toInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
			return !dstConst;
		}
		if (fromInfo.kind == creek.types.TypeKind.array && toInfo.kind == creek.types.TypeKind.pointer) {
			immutable dstConst = (cast(ubyte) toInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
			if (fromInfo.arrayConstElements && !dstConst) return true;
			curFrom = fromInfo.inner;
			curTo = toInfo.inner;
			continue;
		}
		if (fromInfo.kind != creek.types.TypeKind.pointer || toInfo.kind != creek.types.TypeKind.pointer)
			return false;
		immutable srcConst = (cast(ubyte) fromInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		immutable dstConst = (cast(ubyte) toInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (srcConst && !dstConst) return true;
		curFrom = fromInfo.inner;
		curTo = toInfo.inner;
	}
	return false;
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
		if (fromDoir == "std.u1" || fromDoir == "machine.u1")
			return emitUnaryCall(state, destDoirType, "std.numbers.widen", sourceName);
		immutable toBits = creek.types.scalarBits(toInfo.kind);
		if (fromDoir == "std.pointer_sized" || fromDoir == "compiler.u64" || fromDoir == "compiler.pointer_sized" || fromDoir == "std.u64" || fromDoir == "std.i64") {
			if (toBits == 64) return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
			if (toBits < 64) return emitUnaryCall(state, destDoirType, "std.numbers.truncate", sourceName);
			return emitUnaryCall(state, destDoirType, "std.numbers.widen", sourceName);
		}
		return sourceName;
	}
	if (toInfo.kind == creek.types.TypeKind.doirType && creek.types.isIntegerKind(fromInfo.kind)) {
		const toDoir = fp.string.slice(toInfo.doirName);
		if (toDoir == "std.u1" || toDoir == "machine.u1")
			return emitToU1(state, sourceName, fromType);
		immutable fromBits = creek.types.scalarBits(fromInfo.kind);
		if (toDoir == "std.pointer_sized" || toDoir == "compiler.u64" || toDoir == "compiler.pointer_sized" || toDoir == "std.u64" || toDoir == "std.i64") {
			if (fromBits == 64) return emitUnaryCall(state, destDoirType, "std.reinterpret_bits", sourceName);
			if (fromBits < 64) return emitUnaryCall(state, destDoirType, "std.numbers.widen", sourceName);
			return emitUnaryCall(state, destDoirType, "std.numbers.truncate", sourceName);
		}
		return sourceName;
	}
	return sourceName;
}

// bounded: 2, a single user-defined conversion to bool precedes scalar u1 conversion
/// Converts a C scalar `sourceName` of type `typeId` into a DOIR `std.u1` truthiness flag (`val != 0`).
///
/// Params:
///   state = Emitter state.
///   sourceName = Interned runtime SSA value.
///   typeId = Scalar C23 type of `sourceName`.
///
/// Returns: Interned `std.u1` binding name, or `doir.core.strings.refused` on failure.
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
	immutable u1Type = doir.core.strings.intern(*state.strings, "std.u1");
	const typeInfo = &creek.types.typeOf(*state.types, typeId);
	if (typeInfo.isScopedEnum) {
		cast(void) failEmit(state, "scoped `enum struct` cannot be implicitly converted to boolean condition");
		return doir.core.strings.refused;
	}
	immutable kind = typeInfo.kind;
	if (kind == creek.types.TypeKind.record) {
		immutable boolId = creek.types.builtinType(*state.types, creek.types.TypeKind.bool_);
		EmittedValue convRes;
		immutable outcome = creek.emit_operator.tryEmitConversion(state, EmittedValue(sourceName, typeId, false, false, true), boolId, creek.emit_operator.ConversionContext.contextualBool, 0, convRes);
		if (outcome == creek.emit_operator.OperatorOutcome.matched)
			return emitToU1(state, convRes.doirName, convRes.typeId);
		if (outcome == creek.emit_operator.OperatorOutcome.notApplicable)
			cast(void) failEmit(state, "struct or union cannot be converted to boolean condition");
		return doir.core.strings.refused;
	}
	if (kind == creek.types.TypeKind.doirType) {
		const dName = fp.string.slice(creek.types.typeOf(*state.types, typeId).doirName);
		if (dName == "std.u1" || dName == "machine.u1") return sourceName;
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
	if (kind == creek.types.TypeKind.nullptrT) {
		immutable compZero = freshName(state, "_czu1_");
		if (doir.core.builders.pushConstant(state.activeBlock, compZero, u1Type, doir.core.components.ast.integerConstant(0UL)) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		return state.emitPureComptime ? compZero : emitUnaryCall(state, u1Type, "std.comptime_to_runtime", compZero);
	}
	if (kind == creek.types.TypeKind.bitInt_)
		return creek.emit_bitint.emitBitIntToU1(state, sourceName, typeId);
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

/// Ensures an `enum` enumerator or `enum union` variant has a DOIR constant entity and returns its `std.meta.entity` handle (`CK-Reflect`).
package doir.core.strings.StringId ensureEnumMemberEntity(ref EmitState state, creek.types.TypeId enumType, size_t memberIndex) {
	const info = &creek.types.typeOf(*state.types, enumType);
	const(char)[] existingDoir;
	long tagVal = 0;
	creek.types.TypeId constType = enumType;
	if (info.isTaggedUnion) {
		if (memberIndex >= fp.dynarray.size(info.variants)) return doir.core.strings.refused;
		existingDoir = fp.string.slice(info.variants[memberIndex].doirName);
		tagVal = info.variants[memberIndex].tagValue;
		constType = info.tagEnumType != creek.types.invalidType ? info.tagEnumType : creek.types.builtinType(*state.types, creek.types.TypeKind.int_);
	} else {
		if (memberIndex >= fp.dynarray.size(info.enumMembers)) return doir.core.strings.refused;
		existingDoir = fp.string.slice(info.enumMembers[memberIndex].doirName);
		tagVal = info.enumMembers[memberIndex].value;
	}
	doir.core.strings.StringId targetSym = doir.core.strings.unnamed;
	if (existingDoir.length > 0) {
		targetSym = doir.core.strings.intern(*state.strings, existingDoir);
	} else {
		immutable constDoir = emitTypeName(state, constType);
		if (constDoir == doir.core.strings.refused) return doir.core.strings.refused;
		targetSym = freshName(state, "_c_ev_");
		immutable isNeg = tagVal < 0;
		immutable mag = isNeg ? (0UL - cast(ulong) tagVal) : cast(ulong) tagVal;
		immutable constVal = isNeg ? doir.core.components.ast.negativeIntegerConstant(mag) : doir.core.components.ast.integerConstant(mag);
		if (doir.core.builders.pushConstant(state.rootBlock, targetSym, constDoir, constVal) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
		const text = doir.core.strings.text(*state.strings, targetSym);
		if (info.isTaggedUnion) creek.types.setTaggedVariantDoirName(*state.types, enumType, memberIndex, text);
		else creek.types.setEnumMemberDoirName(*state.types, enumType, memberIndex, text);
	}
	immutable handleName = freshName(state, "_c_eve_");
	immutable entityType = doir.core.strings.intern(*state.strings, "std.meta.entity");
	immutable entityOfCallee = doir.core.strings.intern(*state.strings, "std.meta.entity_of");
	immutable doir.core.strings.StringId[1] arguments = [targetSym];
	if (doir.core.builders.pushCall(state.typesBlock, handleName, entityType, entityOfCallee, arguments[]) == ecrs.registry.invalidEntity)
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
	target.entryScopeDepth = fp.dynarray.size(state.scopes);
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
			return failEmit(state, state.inLambda ? "`goto` targets an undeclared label or crosses a lambda boundary (CK-LambdaEscape)" : "`goto` targets an undeclared label");
		if (jump.deferBodyId != 0 && jump.deferBodyId != target.deferBodyId)
			return failEmit(state, "`goto` cannot escape a `defer` body (CK-DeferEscape)");
		if (jump.deferBodyId == 0 && target.deferBodyId != 0)
			return failEmit(state, "`goto` cannot jump into a `defer` body (CK-DeferJump)");
		if (!validateGotoVlaScopes(jump, *target))
			return failEmit(state, "`goto` cannot jump into the scope of a variably modified type");
		if (!validateGotoDeferScopes(jump, *target))
			return failEmit(state, "`goto` cannot jump past a `defer` registration (CK-DeferJump)");
	}
	return true;
}

/// Returns true when any scope at or inside the innermost `switch` has an active VLA declaration.
///
/// Params:
///   state = Emitter state.
///
/// Returns: True if placing a `case` or `default` here would jump past a VLA declaration.
///
/// Examples:
/// ---
/// EmitState state;
/// assert(!switchHasActiveVla(state));
/// ---
bool switchHasActiveVla(ref const EmitState state) {
	immutable swDepth = fp.dynarray.size(state.switchStack);
	if (swDepth == 0) return false;
	immutable start = state.switchStack[swDepth - 1].entryScopeDepth;
	const frames = fp.dynarray.slice(state.scopes);
	foreach (index; start .. frames.length)
		if (frames[index].vlaCount > 0) return true;
	return false;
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
	if (resultType == doir.core.strings.refused || argument == doir.core.strings.refused)
		return doir.core.strings.refused;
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
	if (resultType == doir.core.strings.refused || first == doir.core.strings.refused || second == doir.core.strings.refused)
		return doir.core.strings.refused;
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
	if (resultType == doir.core.strings.refused || first == doir.core.strings.refused || second == doir.core.strings.refused || third == doir.core.strings.refused)
		return doir.core.strings.refused;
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

/// Emits `std.halt()` and marks `state.blockTerminated = true` for `creek::panic`, `creek::assert`, or `__builtin_trap`.
package bool emitHaltTerminator(ref EmitState state) {
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable haltCallee = doir.core.strings.intern(*state.strings, "std.halt");
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, haltCallee, null) == ecrs.registry.invalidEntity)
		return failEmit(state, "out of memory emitting `std.halt`");
	state.blockTerminated = true;
	return true;
}

/// Emits `std.unreachable()` and marks `state.blockTerminated = true` after calling a `[[noreturn]]` function or `__builtin_unreachable` / `creek::unreachable`.
package bool emitUnreachableTerminator(ref EmitState state) {
	immutable voidDoir = doir.core.strings.intern(*state.strings, "void");
	immutable unreachCallee = doir.core.strings.intern(*state.strings, "std.unreachable");
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidDoir, unreachCallee, null) == ecrs.registry.invalidEntity)
		return failEmit(state, "out of memory emitting `std.unreachable`");
	state.blockTerminated = true;
	return true;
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
	fp.string.free(entry.rootDoirName);
	fp.string.free(entry.comptimeStringVal);
	fp.string.free(entry.cxxTemplateAlias);
	entry = SymbolEntry.init;
}

private void copySymbolScalars(ref const SymbolEntry source, ref SymbolEntry destination) {
	destination.typeId = source.typeId;
	destination.constantValue = source.constantValue;
	destination.kind = source.kind;
	destination.attrSpec = source.attrSpec;
	destination.moduleBlock = source.moduleBlock;
	destination.ownerNamespace = source.ownerNamespace;
	destination.overloadSetIndex = source.overloadSetIndex;
	destination.methodRecordType = source.methodRecordType;
	destination.methodQuals = source.methodQuals;
	destination.methodRefKind = source.methodRefKind;
	destination.cxxSpecialKind = source.cxxSpecialKind;
	destination.cxxVirtualSlot = source.cxxVirtualSlot;
	destination.comptimeTypeVal = source.comptimeTypeVal;
	destination.isUnsignedConstant = source.isUnsignedConstant;
	destination.hasFloatConstant = source.hasFloatConstant;
	destination.floatConstantValue = source.floatConstantValue;
	destination.hasStringConstant = source.hasStringConstant;
	destination.hasAutoReturn = source.hasAutoReturn;
	destination.templateNode = source.templateNode;
	destination.templateCstRoot = source.templateCstRoot;
	destination.doirDefEntity = source.doirDefEntity;
	destination.doirAliasEntity = source.doirAliasEntity;
	destination.doirSymNameEntity = source.doirSymNameEntity;
	destination.isStatic = source.isStatic;
	destination.isStaticMethod = source.isStaticMethod;
	destination.isUnmangled = source.isUnmangled;
	destination.hasCustomLinkName = source.hasCustomLinkName;
	destination.isLvalueReturn = source.isLvalueReturn;
	destination.isConversionOp = source.isConversionOp;
	destination.isDefined = source.isDefined;
	destination.doirMaterialized = source.doirMaterialized;
	destination.wasReferenced = source.wasReferenced;
	destination.vlaSizeName = source.vlaSizeName;
	destination.vlaCountName = source.vlaCountName;
	destination.vlaDimCounts = source.vlaDimCounts;
	destination.vlaElemType = source.vlaElemType;
	destination.vlaDimCount = source.vlaDimCount;
	destination.isVolatile = source.isVolatile;
	destination.isAtomic = source.isAtomic;
	destination.isConst = source.isConst;
	destination.isThreadLocal = source.isThreadLocal;
	destination.isVla = source.isVla;
	destination.hasConstexprValue = source.hasConstexprValue;
	destination.isConstexprObject = source.isConstexprObject;
	destination.lambdaTemplateIndex = source.lambdaTemplateIndex;
	destination.captureFieldIndex = source.captureFieldIndex;
	destination.captureRecordType = source.captureRecordType;
	destination.captureSelfName = source.captureSelfName;
	destination.boundReceiverName = source.boundReceiverName;
	destination.boundReceiverType = source.boundReceiverType;
	destination.reflectionOwnerType = source.reflectionOwnerType;
	destination.reflectionIndex = source.reflectionIndex;
	destination.reflectionLogicalIndex = source.reflectionLogicalIndex;
	destination.isLambdaCapture = source.isLambdaCapture;
	copySymbolExtraFlags(source, destination);
}

private void copySymbolExtraFlags(ref const SymbolEntry source, ref SymbolEntry destination) {
	destination.isRefCapture = source.isRefCapture;
	destination.isLambdaTemplate = source.isLambdaTemplate;
	destination.isFnRefBindingLocal = source.isFnRefBindingLocal;
	destination.sliceBacksLocal = source.sliceBacksLocal;
	destination.hasBoundReceiver = source.hasBoundReceiver;
	destination.boundReceiverConst = source.boundReceiverConst;
	destination.isCxxVirtual = source.isCxxVirtual;
	destination.isCxxNoexcept = source.isCxxNoexcept;
	destination.isCxxTemplateFn = source.isCxxTemplateFn;
	destination.defaultSetIndex = source.defaultSetIndex;
	destination.isMaybeUnused = source.isMaybeUnused;
	destination.isNoreturn = source.isNoreturn;
	destination.isExported = source.isExported;
	destination.isInlineOnly = source.isInlineOnly;
	destination.hasExternalDecl = source.hasExternalDecl;
	destination.isNodiscard = source.isNodiscard;
	destination.isDeprecated = source.isDeprecated;
	destination.isMemberParam = source.isMemberParam;
	destination.pointeeMutated = source.pointeeMutated;
	destination.isMoved = source.isMoved;
	destination.reflectionOwnerDoirName = source.reflectionOwnerDoirName;
}

/// Deep-copies `source` into `destination`, cloning every owned string buffer.
///
/// Params:
///   source = Source symbol entry to clone.
///   destination = Destination symbol entry receiving owned copies.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// SymbolEntry original;
/// SymbolEntry copy;
/// assert(cloneSymbolEntry(original, copy));
/// freeSymbolEntry(copy);
/// ---
bool cloneSymbolEntry(ref const SymbolEntry source, ref SymbolEntry destination) {
	destination = SymbolEntry.init;
	copySymbolScalars(source, destination);
	const nameCopy = fp.string.clone(fp.string.slice(source.name));
	const linkCopy = fp.string.clone(fp.string.slice(source.linkName));
	const doirCopy = fp.string.clone(fp.string.slice(source.doirName));
	const rootCopy = fp.string.clone(fp.string.slice(source.rootDoirName));
	const strCopy = fp.string.clone(fp.string.slice(source.comptimeStringVal));
	const tmplCopy = fp.string.clone(fp.string.slice(source.cxxTemplateAlias));
	if (nameCopy.isNull || linkCopy.isNull || doirCopy.isNull || rootCopy.isNull || strCopy.isNull || tmplCopy.isNull) {
		if (!nameCopy.isNull) { auto owned = cast(fp.string.String) nameCopy.get; fp.string.free(owned); }
		if (!linkCopy.isNull) { auto owned = cast(fp.string.String) linkCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		if (!rootCopy.isNull) { auto owned = cast(fp.string.String) rootCopy.get; fp.string.free(owned); }
		if (!strCopy.isNull) { auto owned = cast(fp.string.String) strCopy.get; fp.string.free(owned); }
		if (!tmplCopy.isNull) { auto owned = cast(fp.string.String) tmplCopy.get; fp.string.free(owned); }
		return false;
	}
	destination.name = cast(fp.string.String) nameCopy.get;
	destination.linkName = cast(fp.string.String) linkCopy.get;
	destination.doirName = cast(fp.string.String) doirCopy.get;
	destination.rootDoirName = cast(fp.string.String) rootCopy.get;
	destination.comptimeStringVal = cast(fp.string.String) strCopy.get;
	destination.cxxTemplateAlias = cast(fp.string.String) tmplCopy.get;
	return true;
}

/// Registers a per-function parameter default array in `state.fnParamDefaultSets` and returns its 1-based handle (`0` if no parameter has a default).
package uint registerParamDefaultSet(ref EmitState state, const(creek.types.ParamDefaultInfo)[] defaults) {
	bool anyDefault = false;
	foreach (ref item; defaults) {
		if (item.hasDefault) { anyDefault = true; break; }
	}
	if (!anyDefault) return 0;
	fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo) copy;
	foreach (ref item; defaults) {
		if (!fp.dynarray.pushBack(copy, item)) {
			fp.dynarray.free(copy);
			return 0;
		}
	}
	if (!fp.dynarray.pushBack(state.fnParamDefaultSets, copy)) {
		fp.dynarray.free(copy);
		return 0;
	}
	return cast(uint) fp.dynarray.size(state.fnParamDefaultSets);
}

/// Returns the parameter default slice for 1-based handle `defaultSetIndex`, or empty slice when `0`.
package const(creek.types.ParamDefaultInfo)[] getParamDefaultSet(ref const EmitState state, uint defaultSetIndex) {
	if (defaultSetIndex == 0 || defaultSetIndex > fp.dynarray.size(state.fnParamDefaultSets))
		return null;
	return fp.dynarray.slice(state.fnParamDefaultSets[defaultSetIndex - 1]);
}

/// Merges `incoming` parameter defaults onto an existing `existingIdx` (prototype + definition), rejecting duplicate defaults on the same parameter or non-trailing defaults.
package bool mergeParamDefaultSet(ref EmitState state, uint existingIdx, const(creek.types.ParamDefaultInfo)[] incoming, ref uint mergedIdxOut) {
	const existing = getParamDefaultSet(state, existingIdx);
	bool incomingHasAny = false;
	foreach (ref item; incoming) {
		if (item.hasDefault) { incomingHasAny = true; break; }
	}
	if (!incomingHasAny) {
		mergedIdxOut = existingIdx;
		return true;
	}
	if (existing.length == 0) {
		mergedIdxOut = registerParamDefaultSet(state, incoming);
		return true;
	}
	immutable count = existing.length > incoming.length ? existing.length : incoming.length;
	fp.dynarray.DynamicArray!(creek.types.ParamDefaultInfo) merged;
	scope(exit) fp.dynarray.free(merged);
	bool sawDefault = false;
	foreach (i; 0 .. count) {
		creek.types.ParamDefaultInfo entry;
		immutable hasEx = i < existing.length && existing[i].hasDefault;
		immutable hasIn = i < incoming.length && incoming[i].hasDefault;
		if (hasEx && hasIn) {
			if (existing[i].initNode != incoming[i].initNode)
				return failEmit(state, "default argument redeclared for parameter");
		}
		if (hasEx) entry = existing[i];
		else if (hasIn) entry = incoming[i];
		if (entry.hasDefault) {
			sawDefault = true;
		} else if (sawDefault) {
			return failEmit(state, "non-default parameter cannot follow a parameter with a default value");
		}
		if (!fp.dynarray.pushBack(merged, entry))
			return failEmit(state, "out of memory merging default parameter table");
	}
	mergedIdxOut = registerParamDefaultSet(state, fp.dynarray.slice(merged));
	return true;
}

/// Returns the minimum number of explicit non-deduced arguments required for a function with `fixedExpected` explicit params and `defaultSetIndex`.
package size_t minRequiredParams(ref const EmitState state, creek.types.TypeId fnType, uint defaultSetIndex) {
	if (fnType == creek.types.invalidType) return 0;
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	const defSet = getParamDefaultSet(state, defaultSetIndex);
	size_t required = 0;
	immutable count = fp.dynarray.size(fnInfo.parameters);
	foreach (i; 0 .. count) {
		immutable stage = i < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[i] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.deducedType) continue;
		if (i < defSet.length && defSet[i].hasDefault) break;
		++required;
	}
	return required;
}

/// Appends a non-fatal compiler warning message to `state.warningText` (suppressed during `compiles(...)` probes and Pass-1 return deduction).
///
/// Params:
///   state = Emitter state.
///   message = Human-readable warning message (without prefix or trailing newline).
///
/// Examples:
/// ---
/// static import fp.string;
/// EmitState state;
/// scope(exit) free(state);
/// emitWarning(state, "missing defer");
/// assert(fp.string.size(state.warningText) > 0);
/// ---
void emitWarning(ref EmitState state, const(char)[] message) {
	if (state.deducingReturnType) return;
	if (state.store !is null && state.currentCstNode != ecrs.registry.invalidEntity) {
		if (const syn = ecrs.context.findComponent!(parse.cst.SyntaxNode)(*state.store, state.currentCstNode)) {
			const(char)[] fallbackText = null;
			if (state.cstRoot != ecrs.registry.invalidEntity) {
				if (const cstSource = ecrs.context.findComponent!(parse.cst.DocumentSource)(*state.store, state.cstRoot))
					fallbackText = fp.string.slice(cstSource.text);
			}
			const origin = resolveOriginRange(*state.store, state.currentUnitEntity, syn.startByte, syn.startByte + syn.byteLength, state.currentSourcePath, fallbackText);
			if (origin.valid) {
				cast(void) fp.string.append(state.warningText, origin.filePath, ":");
				cast(void) fp.string.numbers.appendUnsigned(state.warningText, origin.startLc.line);
				cast(void) fp.string.concatenate(state.warningText, ":");
				cast(void) fp.string.numbers.appendUnsigned(state.warningText, origin.startLc.column);
				cast(void) fp.string.append(state.warningText, ": warning: ", message, "\n");
				return;
			}
		}
	}
	cast(void) fp.string.append(state.warningText, "creek: warning: ", message, "\n");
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
		if (!fp.dynarray.pushBack(output, ScopeDeferSnap(frame.scopeId, frame.deferCount, frame.vlaCount)))
			return false;
	}
	return true;
}

private bool validateGotoVlaScopes(ref const PendingGoto jump, ref const NamedLabel target) {
	const srcChain = fp.dynarray.slice(jump.scopeChain);
	foreach (ref dstSnap; fp.dynarray.slice(target.scopeChain)) {
		bool foundShared = false;
		foreach (ref srcSnap; srcChain) {
			if (srcSnap.scopeId != dstSnap.scopeId) continue;
			foundShared = true;
			if (dstSnap.vlaCount > srcSnap.vlaCount) return false;
			break;
		}
		if (!foundShared && dstSnap.vlaCount > 0) return false;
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
	fp.hashtable.free(frame.symbolIndex);
	foreach (ref item; fp.dynarray.slice(frame.typedefs))
		fp.string.free(item.name);
	fp.dynarray.free(frame.typedefs);
	fp.hashtable.free(frame.typedefIndex);
	foreach (ref item; fp.dynarray.slice(frame.tags))
		fp.string.free(item.name);
	fp.dynarray.free(frame.tags);
	fp.hashtable.free(frame.tagIndex);
	foreach (ref item; fp.dynarray.slice(frame.nsAliases))
		fp.string.free(item.aliasName);
	fp.dynarray.free(frame.nsAliases);
	foreach (ref item; fp.dynarray.slice(frame.usingBindings))
		fp.string.free(item.name);
	fp.dynarray.free(frame.usingBindings);
}

/// Releases all owned strings and arrays inside a single `NamespaceEntry`.
package void freeNamespaceEntry(ref NamespaceEntry entry) {
	fp.string.free(entry.name);
	fp.string.free(entry.fullPath);
	fp.string.free(entry.doirPath);
	foreach (ref item; fp.dynarray.slice(entry.symbols))
		freeSymbolEntry(item);
	fp.dynarray.free(entry.symbols);
	fp.hashtable.free(entry.symbolIndex);
	foreach (ref item; fp.dynarray.slice(entry.typedefs))
		fp.string.free(item.name);
	fp.dynarray.free(entry.typedefs);
	fp.hashtable.free(entry.typedefIndex);
	foreach (ref item; fp.dynarray.slice(entry.tags))
		fp.string.free(item.name);
	fp.dynarray.free(entry.tags);
	fp.hashtable.free(entry.tagIndex);
	foreach (ref item; fp.dynarray.slice(entry.aliases))
		fp.string.free(item.aliasName);
	fp.dynarray.free(entry.aliases);
	foreach (ref item; fp.dynarray.slice(entry.usingBindings))
		fp.string.free(item.name);
	fp.dynarray.free(entry.usingBindings);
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
		if (!ecrs.context.hasComponent!(doir.core.components.source.SourceSpan)(store, child)) {
			if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(store, child, doir.core.components.source.SourceSpan(0, 0)))
				return false;
		}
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
