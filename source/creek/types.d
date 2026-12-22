/// Canonical ISO C23 type table and LP64 conversion/promotion rules (`creek.spec.md` §4).
/// Maps C23 scalar, pointer, array, struct/union, and function types onto `creek.types.*` and `std.types.*` declarations emitted directly into the shared ECRS store via `doir.core.builders`.
module creek.types;

static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.types;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.hashtable;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Handle identifying a canonical C23 type inside a `TypeTable`.
alias TypeId = uint;

/// Sentinel `TypeId` representing no type or an unresolved type error.
enum TypeId invalidType = TypeId.max;

/// Fundamental C23 type categories supported by the Milestone 1 walking skeleton.
enum TypeKind : ubyte {
	void_, /// `void`
	bool_, /// `bool` / `_Bool`
	char_, /// plain `char` (signed 8-bit on x86-64 SysV)
	schar, /// `signed char`
	uchar, /// `unsigned char`
	short_, /// `short`
	ushort_, /// `unsigned short`
	int_, /// `int`
	uint_, /// `unsigned int`
	long_, /// `long` (64-bit on LP64)
	ulong_, /// `unsigned long` (64-bit on LP64)
	llong, /// `long long` (64-bit)
	ullong, /// `unsigned long long` (64-bit)
	int128, /// `__int128` (128-bit signed, DOIR `std.numbers.i128`)
	uint128, /// `unsigned __int128` (128-bit unsigned, DOIR `std.numbers.u128`)
	float_, /// `float` (IEEE-754 f32)
	double_, /// `double` (IEEE-754 f64)
	ldouble, /// `long double` (x87 80-bit extended float, DOIR `std.numbers.f80`)
	complexFloat, /// `float _Complex` (`creek.types.c_complex_float`)
	complexDouble, /// `double _Complex` (`creek.types.c_complex_double`)
	complexLdouble, /// `long double _Complex` (`creek.types.c_complex_ldouble`)
	vaList, /// `__builtin_va_list` (`creek.types.c_va_list`)
	type_, /// Creek first-class `type` meta-type (DOIR `type`, comptime-only)
	float16_, /// `_Float16` (IEEE-754 binary16, DOIR `std.f16`)
	nullptrT, /// `nullptr_t` (`typeof(nullptr)`, distinct null-pointer type)
	pointer, /// `T *`
	array, /// `T[N]` (or incomplete `T[]` when `arraySize == 0`)
	record, /// `struct` or `union`
	function_, /// `(params...) -> returnType`
	typeParam, /// Unbound comptime type parameter `T` inside a parameterized function
	doirType, /// Direct DOIR type passthrough via `doir::` (such as `std.meta.entity`, `compiler.level`, `std.c_string`)
	comptimeString, /// Compile-time string slice (`comptime char[]`, `CK-Comptime`)
	slice, /// First-class runtime fat-pointer slice `T[]` (`{ ptr : T *, len : size_t }`, `CK-Slice`)
	vector_, /// Portable fixed-width SIMD vector `creek::Vector(T, N)` (DOIR `std.types.vector(T, N)`)
	typeCtorPattern, /// Parameter pattern matching a `constexpr type` constructor (`Option(auto)`, `Result(auto, E)`).
	bitInt_, /// C23 bit-precise integer `[unsigned] _BitInt(N)` (`1..4096` bits).
}

/// Signedness selector for `makeBitInt` (`_BitInt(N)` vs `unsigned _BitInt(N)`).
enum BitIntSignedness : ubyte {
	signed_, /// Signed two's-complement `_BitInt(N)` (`2..4096`).
	unsigned_, /// Unsigned `_BitInt(N)` (`1..4096`).
}

/// Default argument descriptor recorded per function parameter (`F-Default`).
struct ParamDefaultInfo {
	ecrs.registry.EntityId initNode = ecrs.registry.invalidEntity; /// Default `initializer` CST entity (or `invalidEntity` if none).
	ecrs.registry.EntityId cstRoot = ecrs.registry.invalidEntity; /// Owning CST root for cross-module / stdlib defaults.
	bool hasDefault = false; /// True when this parameter declares a default value.
}

/// Evaluation stage constraint for a DOIR function type (`C-Call`, `C-Specialize`).
enum FunctionStage : ubyte {
	dual, /// Callable in both comptime and runtime stages (default for >= 1 non-variadic params).
	neverComptime, /// Runtime-only (`std.types.never_comptime`: `extern`, variadic, 0-param runtime).
	alwaysComptime, /// Comptime-only (`std.types.always_comptime`: `comptime` functions).
}

/// Zero-parameter `FunctionStage.dual` preservation policy for `makeFunction`.
enum ZeroParamStage : ubyte {
	runtimeDefault, /// Demote 0-param `dual` C functions to `neverComptime`.
	preserveDual, /// Keep 0-param `constexpr` functions `dual`.
}

/// Parameter stage classification for Creek parameterized functions (`C-Specialize`, `D-Deduce`).
enum ParamStage : ubyte {
	runtime_, /// Ordinary runtime parameter (`T x`).
	comptime_, /// Explicit compile-time parameter (`comptime type T`, `comptime int N`).
	deducedType, /// Deduced compile-time type parameter (`auto type T` -> DOIR `deduced type`).
}

/// Whether a pointer's pointee carries `volatile`, `_Atomic`, and/or `const` qualifiers (plus transient `explicitMutable_` during declarator resolution).
enum PointerQualifiers : ubyte {
	none = 0, /// Plain unqualified pointee.
	volatile_ = 1, /// `volatile T *`
	atomic_ = 2, /// `_Atomic T *`
	volatileAtomic = 3, /// `volatile _Atomic T *`
	const_ = 4, /// `const T *` / `constant T *`
	explicitMutable_ = 8, /// Transient parsing flag for `mutable` / `mut` cancelling `always_constant`; stripped by `makePointer`.
	restrict_ = 16, /// Transient C99/C23 `restrict` pointer qualifier for DOIR `AT-Core` `noalias`; stripped by `makePointer`.
}

/// Whether a `record` type represents a C `struct` or `union`.
enum RecordKind : ubyte {
	struct_, /// C `struct` aggregate.
	union_, /// C `union` aggregate.
}

/// Whether a C `function_` type accepts trailing C-ABI variadic arguments (`...`).
enum VariadicKind : ubyte {
	fixed, /// Fixed parameter list.
	variadic, /// Trailing `...` variadic parameters.
}

/// Mutability qualification of an aggregate member field (`CK-AlwaysConstant`).
enum FieldMutability : ubyte {
	inherited = 0, /// Inherits mutability from the enclosing container object.
	constant_ = 1, /// Explicitly `const` / `constant`: immutable even on a mutable container.
	mutable_ = 2, /// Explicitly `mutable` / `mut`: interior-mutable even on a constant container.
}

/// Element mutability qualification for C/Creek array types (`CK-AlwaysConstant`).
enum ArrayElementMutability : ubyte {
	mutable_ = 0, /// Elements are writable (`int a[4]` in `always_mutable`, or `mutable int a[4]`).
	constant_ = 1, /// Elements are read-only (`const int a[4]`, or `int a[4]` in `always_constant`).
}

/// Whether a record member field promotes its sub-fields and type-namespace into the enclosing record (`CK-UsingField`).
enum FieldPromotion : ubyte {
	plain = 0, /// Ordinary member field.
	usingField = 1, /// Declared with `using`, promoting its fields and type-namespace into the enclosing record.
}

/// Resolution status returned by `resolvePromotedField`.
enum FieldLookupStatus : ubyte {
	notFound = 0, /// No direct or `using`-promoted field matched.
	found = 1, /// Exactly one direct or `using`-promoted field matched.
	ambiguous = 2, /// Multiple sibling `using` fields exposed the requested name.
}

/// Resolved field access chain from an outer record through zero or more `using` fields to a leaf field (`CK-UsingField`).
struct PromotedFieldPath {
	enum size_t maxDepth = 16; /// Maximum supported `using` nesting chain depth.
	size_t[maxDepth] steps; /// 0-based field indices at each record hop (intermediate hops are `using` fields).
	size_t stepCount = 0; /// Number of valid entries in `steps`.
	TypeId leafRecordId = invalidType; /// Record `TypeId` owning the final leaf field.
	size_t leafFieldIndex = fp.pointer.notFound; /// Field index inside `leafRecordId.fields`.
	FieldLookupStatus status = FieldLookupStatus.notFound; /// Resolution outcome (`notFound`, `found`, or `ambiguous`).
}

/// One declared enumerator recorded on an `enum` `CType` for `=>` `switch` exhaustiveness checks (`CK-SwitchExhaustive`).
struct EnumMemberInfo {
	fp.string.String name; /// Enumerator identifier; owned.
	fp.string.String doirName; /// Materialized DOIR constant name for `e.entity` / attributes (empty until materialized); owned.
	long value = 0; /// Integer value of this enumerator.
}

/// Payload layout shape of one `enum union` variant (`CK-EnumUnion`).
enum VariantPayloadShape : ubyte {
	single = 0, /// Single typed payload (`Some(T value)`) or plain unit variant (`None`).
	positionalTuple = 1, /// Positional multi-field payload synthesized as an anonymous `struct` (`Rect(int w, int h)`).
	voidUnit = 2, /// Zero-byte unit variant produced when payload type is `void` (`Option(void)::Some`, `Result(void, E)::Ok`).
}

/// One variant of a Creek `enum union` tagged sum type (`CK-EnumUnion`).
struct TaggedVariantInfo {
	fp.string.String name; /// Variant identifier (`None`, `Some`, `Circle`); owned.
	fp.string.String payloadFieldName; /// Internal field name inside the payload union (`_v0`, etc.); owned.
	fp.string.String doirName; /// Materialized DOIR constant name for `e.entity` / attributes (empty until materialized); owned.
	long tagValue = 0; /// Integer discriminant value for this variant.
	TypeId payloadType = invalidType; /// Payload `TypeId`, or `invalidType` for unit variants.
	bool hasPayload = false; /// True when this variant carries a typed payload.
	bool isTuplePayload = false; /// True when `payloadType` is a synthesized multi-field positional `struct`.
	bool isVoidPayload = false; /// True when declared with a `void` payload (accepts both `V` and `V()`).
}

/// One named member field of a C `struct` or `union`.
struct FieldEntry {
	fp.string.String name; /// Field identifier (empty for anonymous padding/fields); owned.
	TypeId fieldType = invalidType; /// Canonical type of this field.
	size_t backingFieldIndex = fp.pointer.notFound; /// Backing storage-unit field index for bitfields, or `notFound`.
	size_t alignBytes = 0; /// Explicit per-field `alignas(N)` minimum alignment in bytes (`0` = natural).
	uint bitWidth = 0; /// Bit width when this member is a C bitfield (`0` for normal fields).
	uint bitOffset = 0; /// Bit offset inside `backingFieldIndex` for bitfields.
	FieldMutability mutability = FieldMutability.inherited; /// Field-level container-inherited vs explicit mutability.
	bool isBackingStorage = false; /// True for synthesized bitfield storage units (`_bf_*`).
	bool erasedPointer = false; /// True when emitted as `std.byte_pointer` in DOIR to break recursive record cycles.
	bool isUsing = false; /// True when declared with `using`, promoting its fields and type-namespace (`CK-UsingField`).
	bool isVolatile = false; /// True when declared with `volatile`.
	bool isAtomic = false; /// True when declared with `_Atomic`.
	ecrs.registry.EntityId defaultInitNode = ecrs.registry.invalidEntity; /// Optional default field `initializer` CST node (`struct S { int x = 1; }`).
	ecrs.registry.EntityId defaultInitCstRoot = ecrs.registry.invalidEntity; /// Owning CST root entity for `defaultInitNode`.
}

/// Target attachment bitmask for `[[creek::attribute(targets, policy)]]` (`CK-Attr`).
enum AttrTarget : uint {
	none = 0, /// No targets allowed.
	function_ = 1u << 0, /// Function declaration or definition (`creek::target::function`).
	type_ = 1u << 1, /// `struct`, `union`, or `enum` definition (`creek::target::type`).
	field = 1u << 2, /// `struct` or `union` member field (`creek::target::field`).
	enumerator = 1u << 3, /// Enumerator constant (`creek::target::enumerator`).
	variable = 1u << 4, /// Global, static, or local variable (`creek::target::variable`).
	param = 1u << 5, /// Function parameter (`creek::target::parameter`).
	typeAlias = 1u << 6, /// `typedef` or `using Alias = T` (`creek::target::type_alias`).
	statement = 1u << 7, /// Statement (`creek::target::statement`).
	block = 1u << 8, /// Block expression or compound statement (`creek::target::block`).
	ns = 1u << 9, /// Namespace declaration (`creek::target::namespace`).
	test = 1u << 10, /// `unittest` / `comptime unittest` block (`creek::target::test`).
	typeUse = 1u << 11, /// Declarator type-use position (`creek::target::type_use`).
	any = 0x7FFu, /// All entity targets (`function` through `test`; excludes `type_use`).
}

/// Duplicate-application policy for `[[creek::attribute(targets, policy)]]` (`CK-Attr`).
enum AttrPolicy : ubyte {
	unique = 0, /// Duplicate application on the same entity is a compile-time error (`creek::attribute_policy::unique`).
	lastWins = 1, /// Later application overwrites earlier component (`creek::attribute_policy::last_wins`).
	repeatable = 2, /// Active `comptime void` hooks only; invoked on every occurrence (`creek::attribute_policy::repeatable`).
}

/// Classification of a `[[creek::attribute(...)]]` declaration (`CK-Attr`).
enum AttrDeclKind : ubyte {
	none = 0, /// Not declared as a Creek attribute.
	dataMarker = 1, /// Data or marker `struct` lowered to `std.attributes.mark` / `std.attributes.set`.
	activeHook = 2, /// `comptime void f(doir::std::meta::entity e, ...)` invoked immediately before `M-Freeze`.
	typeTransformer = 3, /// `comptime type f(comptime type T, ...)` transforming a `type_use` declarator type.
}

/// Extensible attribute metadata stored on `CType` (for `struct` attributes) and `SymbolEntry` (for function attributes) (`CK-Attr`).
struct AttrSpecInfo {
	AttrDeclKind kind = AttrDeclKind.none; /// Attribute declaration form (`none` when not an attribute).
	uint targets = 0; /// Bitmask of permitted `AttrTarget` attachment sites.
	AttrPolicy policy = AttrPolicy.unique; /// Duplicate application policy.
}

/// Special synthesized aggregate category stored on `CType.specialRecord` (`CK-Lambda`, `CK-FnRef`).
enum SpecialRecordKind : ubyte {
	plain = 0, /// Ordinary user-declared `struct` or `union`.
	lambdaClosure = 1, /// Synthesized anonymous lambda environment struct (`_ck_lambda_env_N`).
	functionRef = 2, /// Synthesized `creek::FunctionReference(Ret(Params...) [const])` 2-pointer view struct.
}

/// C++ reference kind carried on `TypeKind.pointer` (`[[creek::cxx::reference]]`, `[[creek::cxx::rvalue_reference]]`).
/// Lowers identically to `std.types.pointer(T)` in DOIR while keeping distinct overload identity and C++ ABI mangling.
enum RefKind : ubyte {
	pointer = 0, /// Ordinary C pointer (`T *`).
	lvalueRef = 1, /// C++ lvalue reference (`T * [[creek::cxx::reference]]`, Itanium `R`, MSVC `AEA..AED`).
	rvalueRef = 2, /// C++ rvalue reference (`T * [[creek::cxx::rvalue_reference]]`, Itanium `O`, MSVC `$$QEA..$$QED`).
}

/// C++ special member function role attached via `[[creek::cxx::constructor|copy_constructor|move_constructor|destructor]]`.
enum CxxSpecialKind : ubyte {
	none = 0, /// Ordinary function or operator.
	constructor = 1, /// `[[creek::cxx::constructor]]` (`C1`/`C2`, `??0`).
	copyConstructor = 2, /// `[[creek::cxx::copy_constructor]]` (`C1`/`C2`, `??0`, marks non-trivial).
	moveConstructor = 3, /// `[[creek::cxx::move_constructor]]` (`C1`/`C2`, `??0`, marks non-trivial).
	destructor = 4, /// `[[creek::cxx::destructor]]` (`D1`/`D2`, `??1`, marks non-trivial, drives RAII warnings).
}

/// Argument kind for `[[creek::cxx::template]]` class-template provenance recorded on a synthesized record `CType`.
enum CxxTemplateArgKind : ubyte {
	type_ = 0, /// Type template argument (`Vec<int>`).
	integer = 1, /// Non-type integer template argument (`Array<int, 4>`).
}

/// One recorded template argument on a `[[creek::cxx::template]]` record specialization.
struct CxxTemplateArg {
	CxxTemplateArgKind kind = CxxTemplateArgKind.type_; /// Type vs non-type integer argument.
	TypeId typeId = invalidType; /// Concrete argument type (or integer type for NTTP).
	long signedValue = 0; /// Signed value for `CxxTemplateArgKind.integer`.
	bool isUnsigned = false; /// True for unsigned integer NTTP.
}

/// Descriptor for one canonical C23 type stored inside `TypeTable`.
struct CType {
	TypeKind kind = TypeKind.void_; /// Category of this type.
	RecordKind recordKind = RecordKind.struct_; /// Struct vs union for `TypeKind.record`.
	SpecialRecordKind specialRecord = SpecialRecordKind.plain; /// Synthesized closure or `FunctionReference` tag for `TypeKind.record`.
	VariadicKind variadic = VariadicKind.fixed; /// Fixed vs variadic for `TypeKind.function_`.
	FunctionStage fnStage = FunctionStage.neverComptime; /// Comptime/runtime stage for `TypeKind.function_`.
	PointerQualifiers pointerQuals = PointerQualifiers.none; /// Pointee qualifiers for `TypeKind.pointer`.
	RefKind refKind = RefKind.pointer; /// Pointer vs C++ lvalue/rvalue reference kind for `TypeKind.pointer`.
	AttrSpecInfo attrSpec; /// `[[creek::attribute(...)]]` metadata when this `struct` is a Creek attribute.
	bool recordComplete = false; /// True once a struct/union definition body has been populated.
	bool recordEmitting = false; /// True while `emitRecordDoirType` is actively lowering this record's fields.
	bool isCxxClass = false; /// True when annotated with `[[creek::cxx::class]]` (MSVC `V` vs `U`).
	bool hasCxxUserCtor = false; /// True when this record has a `[[creek::cxx::constructor]]` / copy / move ctor (MSVC hidden `sret`).
	bool hasCxxNonTrivial = false; /// True when this record has a copy/move ctor, destructor, or `[[creek::cxx::non_trivial]]`.
	bool hasCxxDestructor = false; /// True when this record defines or declares a `[[creek::cxx::destructor]]`.
	bool hasCxxVtable = false; /// True when this record carries `[[creek::cxx::vtable]]`.
	bool hasCxxTemplateProvenance = false; /// True when returned by a `[[creek::cxx::template]]` `comptime type` function.
	bool isEnumTag = false; /// True when this integer scalar represents a named C/C++ `enum` tag for C++ ABI mangling.
	bool isScopedEnum = false; /// True when declared via `enum struct` (non-leaking enumerators, no implicit integer conversion).
	bool isTaggedUnion = false; /// True when this `TypeKind.record` lowers a Creek `enum union` (`CK-EnumUnion`).
	bool isNominalDistinct = false; /// True for `creek::Distinct(T)` nominal distinct types rejecting implicit conversion with `T`.
	bool isMoveOnly = false; /// True for `[[creek::move_only]]` non-copyable records.
	bool isPacked = false; /// True when annotated with `[[gnu::packed]]` / `__attribute__((packed))`.
	bool isNodiscard = false; /// True when annotated with `[[nodiscard]]` (`CK-Attr`).
	bool isDeprecated = false; /// True when annotated with `[[deprecated]]` (`CK-Attr`).
	bool arrayConstElements = false; /// True for `TypeKind.array` whose elements are `const` / `constant` (`CK-AlwaysConstant`).
	bool hasDedicatedParams = false; /// True for function types with attributed parameters so their DOIR parameter entities stay unshared.
	bool doirEmitted = false; /// True once any required DOIR type declaration has been emitted.
	bool lambdaCaptureless = false; /// True when a `lambdaClosure` captured zero outer variables (eligible for C function pointer decay).
	bool lambdaMutable = false; /// True when a `lambdaClosure` requires a `mutable Env *` receiver.
	bool lambdaCapturesLocalRef = false; /// True when a `lambdaClosure` captured a local variable by reference (`CK-LambdaEscape`).
	bool fnRefMutable = false; /// True for non-`const` `creek::FunctionReference(Sig)` (`void *env` instead of `const void *env`).
	bool bitIntUnsigned = false; /// True for `unsigned _BitInt(N)`.
	uint bitIntWidth = 0; /// Bit width `N` (`1..4096`) when `kind == TypeKind.bitInt_`.
	TypeId inner = invalidType; /// Pointee, element, or function return type.
	TypeId distinctBase = invalidType; /// Underlying `TypeId` when created by `std.types.distinct_copy` (`M-Distinct`), or `invalidType`.
	TypeId tagEnumType = invalidType; /// Underlying tag integer/enum type when `isTaggedUnion` is true (`CK-EnumUnion`).
	TypeId payloadUnionType = invalidType; /// Inner payload `union` record type when `isTaggedUnion` has payloads, or `invalidType`.
	TypeId fnRefSignature = invalidType; /// Underlying bare `Ret(Params...)` `TypeKind.function_` for `functionRef` or non-generic `lambdaClosure`.
	size_t arraySize = 0; /// Element count for `TypeKind.array` (`0` for incomplete).
	size_t recordAlignBytes = 0; /// Explicit minimum record alignment from `alignas(...)`, or `0` for natural.
	size_t packAlign = 0; /// Maximum field alignment from `#pragma pack(N)` (`0` = natural alignment).
	size_t ownerNamespace = 0; /// Owning Creek namespace index (`0` = global root).
	size_t typeNamespace = 0; /// Type-namespace index in `EmitState.namespaces` for `struct`/`union`/`enum` (`CK-TypeNamespace`), or `0` if none.
	size_t lambdaOwnerFuncDepth = 0; /// Lexical function depth of a `lambdaClosure`'s defining function (`CK-LambdaEscape`).
	size_t cxxTemplateOwnerNs = 0; /// Owning namespace of a `[[creek::cxx::template]]` constructor.
	ecrs.registry.EntityId doirBlock = ecrs.registry.invalidEntity; /// DOIR aggregate `Block` entity for `TypeKind.record`, or `invalidEntity`.
	fp.string.String tagName; /// Optional struct/union tag or type-parameter name; owned.
	fp.string.String doirName; /// DOIR type identifier (e.g. `"creek.types.c_int"` or `"_ct_ptr_5"`); owned.
	fp.string.String lambdaStaticThunkName; /// C-ABI forwarding function name for captureless `lambdaClosure` pointer decay; owned.
	fp.string.String cxxTemplateName; /// C++ template stem for `hasCxxTemplateProvenance` (e.g. `"Vec"`); owned.
	fp.string.String cxxDestructorName; /// Creek function name of `[[creek::cxx::destructor]]` for RAII diagnostics; owned.
	fp.string.String cxxVtableDoirName; /// Synthesized DOIR vtable global identifier when `hasCxxVtable` is true; owned.
	fp.dynarray.DynamicArray!FieldEntry fields; /// Member fields for `TypeKind.record`; owned.
	fp.dynarray.DynamicArray!EnumMemberInfo enumMembers; /// Enumerators for `enum` exhaustiveness checks (`CK-SwitchExhaustive`); owned.
	fp.dynarray.DynamicArray!TaggedVariantInfo variants; /// Variants of a Creek `enum union` (`CK-EnumUnion`); owned.
	fp.dynarray.DynamicArray!CxxTemplateArg cxxTemplateArgs; /// Concrete template arguments for `hasCxxTemplateProvenance`; owned.
	fp.dynarray.DynamicArray!TypeId parameters; /// Parameter types for `TypeKind.function_`; owned.
	fp.dynarray.DynamicArray!ParamStage paramStages; /// Per-parameter stage for parameterized functions; owned.
	fp.dynarray.DynamicArray!(fp.string.String) paramNames; /// DOIR parameter names for parameterized functions; owned.
	ecrs.registry.EntityId typeCtorTemplate = ecrs.registry.invalidEntity; /// Originating `constexpr type` constructor CST entity for instantiated records or `typeCtorPattern`.
	fp.dynarray.DynamicArray!TypeId typeCtorArgTypes; /// Type-constructor type arguments (or pattern `TypeId`s for `typeCtorPattern`); owned.
	fp.dynarray.DynamicArray!long typeCtorArgVals; /// Type-constructor integer arguments; owned.
	fp.dynarray.DynamicArray!bool typeCtorArgIsType; /// True per slot that holds a type argument rather than an integer value; owned.
}

/// Target C data model selected for compile-time `sizeof`/`alignof` and preprocessor macros (`machine.c_abi`).
enum TargetDataModel : ubyte {
	lp64 = 0, /// 64-bit LP64 (`long` = 64b, pointers = 64b, `long double` = 16B x87 `f80`).
	ilp32 = 1, /// 32-bit ILP32 (`long` = 32b, pointers = 32b, `long double` = 8B `f64`).
	lp64DoubleLdouble = 2, /// 64-bit LP64 with `long double == double` (8B `f64`, e.g. Mizu VM).
}

/// Arena storing all canonical C23 types for a compilation session.
/// Release with `scope(exit) free(table)`.
struct TypeTable {
	fp.dynarray.DynamicArray!CType entries; /// Indexed by `TypeId`; slots 0..15 are builtin scalars.
	fp.hashtable.HashTable!TypeId pointerIndex; /// Interning handle table for canonical `TypeKind.pointer` entries; owned.
	fp.hashtable.HashTable!TypeId arrayIndex; /// Interning handle table for canonical `TypeKind.array` entries; owned.
	fp.hashtable.HashTable!TypeId sliceIndex; /// Interning handle table for canonical `TypeKind.slice` entries; owned.
	fp.hashtable.HashTable!TypeId functionIndex; /// Interning handle table for canonical `TypeKind.function_` entries; owned.
	uint nextSyntheticId = 1; /// Monotonic counter for generated DOIR type names.
	TargetDataModel targetModel = TargetDataModel.lp64; /// Active target C ABI data model (`machine.c_abi`).
	bool initialized = false; /// True once builtin scalar slots are populated.
}

private struct PointerKey {
	TypeId pointee = invalidType;
	PointerQualifiers quals = PointerQualifiers.none;
	RefKind refKind = RefKind.pointer;
}

private struct PointerByKey {
	alias Slot = TypeId;
	alias Key = PointerKey;
	const(CType)[] entries;

	PointerKey keyOf(ref const TypeId slot) const @nogc nothrow {
		const entry = &entries[slot];
		return PointerKey(entry.inner, entry.pointerQuals, entry.refKind);
	}
	size_t hash(ref const PointerKey key) const @nogc nothrow {
		size_t acc = fp.algorithms.combine(cast(size_t) key.pointee, cast(size_t) key.quals);
		return fp.algorithms.combine(acc, cast(size_t) key.refKind);
	}
	bool equal(ref const PointerKey first, ref const PointerKey second) const @nogc nothrow {
		return first.pointee == second.pointee && first.quals == second.quals && first.refKind == second.refKind;
	}
}

private struct ArrayKey {
	TypeId element = invalidType;
	size_t count = 0;
	bool isConst = false;
}

private struct ArrayByKey {
	alias Slot = TypeId;
	alias Key = ArrayKey;
	const(CType)[] entries;

	ArrayKey keyOf(ref const TypeId slot) const @nogc nothrow {
		const entry = &entries[slot];
		return ArrayKey(entry.inner, entry.arraySize, entry.arrayConstElements);
	}
	size_t hash(ref const ArrayKey key) const @nogc nothrow {
		size_t acc = fp.algorithms.combine(cast(size_t) key.element, key.count);
		return fp.algorithms.combine(acc, key.isConst ? 1 : 0);
	}
	bool equal(ref const ArrayKey first, ref const ArrayKey second) const @nogc nothrow {
		return first.element == second.element && first.count == second.count && first.isConst == second.isConst;
	}
}

private struct SliceKey {
	TypeId element = invalidType;
	bool isConst = false;
}

private struct SliceByKey {
	alias Slot = TypeId;
	alias Key = SliceKey;
	const(CType)[] entries;

	SliceKey keyOf(ref const TypeId slot) const @nogc nothrow {
		const entry = &entries[slot];
		return SliceKey(entry.inner, entry.arrayConstElements);
	}
	size_t hash(ref const SliceKey key) const @nogc nothrow {
		return fp.algorithms.combine(cast(size_t) key.element, key.isConst ? 1 : 0);
	}
	bool equal(ref const SliceKey first, ref const SliceKey second) const @nogc nothrow {
		return first.element == second.element && first.isConst == second.isConst;
	}
}

private struct FunctionKey {
	TypeId returnType = invalidType;
	VariadicKind variadic = VariadicKind.fixed;
	FunctionStage stage = FunctionStage.dual;
	const(TypeId)[] parameters;
}

private struct FunctionByKey {
	alias Slot = TypeId;
	alias Key = FunctionKey;
	const(CType)[] entries;

	FunctionKey keyOf(ref const TypeId slot) const @nogc nothrow {
		const entry = &entries[slot];
		return FunctionKey(entry.inner, entry.variadic, entry.fnStage, fp.dynarray.slice(entry.parameters));
	}
	size_t hash(ref const FunctionKey key) const @nogc nothrow {
		size_t acc = fp.algorithms.combine(cast(size_t) key.returnType, cast(size_t) key.variadic);
		acc = fp.algorithms.combine(acc, cast(size_t) key.stage);
		acc = fp.algorithms.combine(acc, key.parameters.length);
		foreach (parameterType; key.parameters) acc = fp.algorithms.combine(acc, cast(size_t) parameterType);
		return acc;
	}
	bool equal(ref const FunctionKey first, ref const FunctionKey second) const @nogc nothrow {
		return first.returnType == second.returnType && first.variadic == second.variadic
			&& first.stage == second.stage && first.parameters == second.parameters;
	}
}


// --- lifecycle ---------------------------------------------------------------

/// Initializes `table` with all builtin C23 scalar types at fixed low `TypeId`s.
/// Returns false on allocation refusal, clearing `table`.
///
/// Params:
///   table = Target type table to initialize.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(builtinType(table, TypeKind.int_) != invalidType);
/// ---
bool initialize(ref TypeTable table) {
	free(table);
	static immutable TypeKind[25] kinds = [
		TypeKind.void_, TypeKind.bool_, TypeKind.char_, TypeKind.schar,
		TypeKind.uchar, TypeKind.short_, TypeKind.ushort_, TypeKind.int_,
		TypeKind.uint_, TypeKind.long_, TypeKind.ulong_, TypeKind.llong,
		TypeKind.ullong, TypeKind.int128, TypeKind.uint128, TypeKind.float_,
		TypeKind.double_, TypeKind.ldouble, TypeKind.complexFloat, TypeKind.complexDouble,
		TypeKind.complexLdouble, TypeKind.vaList, TypeKind.type_, TypeKind.float16_,
		TypeKind.nullptrT,
	];
	static immutable string[25] doirNames = [
		"creek.types.c_void", "creek.types.c_bool", "creek.types.c_char", "creek.types.c_schar",
		"creek.types.c_uchar", "creek.types.c_short", "creek.types.c_ushort", "creek.types.c_int",
		"creek.types.c_uint", "creek.types.c_long", "creek.types.c_ulong", "creek.types.c_llong",
		"creek.types.c_ullong", "creek.types.c_i128", "creek.types.c_u128", "creek.types.c_float",
		"creek.types.c_double", "creek.types.c_ldouble", "creek.types.c_complex_float", "creek.types.c_complex_double",
		"creek.types.c_complex_ldouble", "creek.types.c_va_list", "type", "creek.types.c_float16",
		"std.byte_pointer",
	];
	foreach (index; 0 .. kinds.length) {
		CType entry;
		entry.kind = kinds[index];
		entry.doirEmitted = true;
		const copy = fp.string.clone(doirNames[index]);
		if (copy.isNull || !fp.dynarray.pushBack(table.entries, entry)) {
			if (!copy.isNull) {
				auto owned = cast(fp.string.String) copy.get;
				fp.string.free(owned);
			}
			free(table);
			return false;
		}
		table.entries[index].doirName = cast(fp.string.String) copy.get;
	}
	table.initialized = true;
	assert(validateInvariants(table), "initialized type table satisfies invariants");
	return true;
}

/// Releases all owned strings and arrays inside `table`, leaving it empty.
///
/// Params:
///   table = Type table to release.
///
/// Examples:
/// ---
/// TypeTable table;
/// free(table);
/// assert(!table.initialized);
/// ---
void free(ref TypeTable table) {
	foreach (ref entry; fp.dynarray.slice(table.entries))
		freeTypeEntry(entry);
	fp.dynarray.free(table.entries);
	fp.hashtable.free(table.pointerIndex);
	fp.hashtable.free(table.arrayIndex);
	fp.hashtable.free(table.sliceIndex);
	fp.hashtable.free(table.functionIndex);
	table = TypeTable.init;

	assert(!table.initialized, "freed type table is cleared");
}

/// Removes any tail entries from `savedLength` onward out of `table`'s interning indices and releases their memory (`CK-Compiles`).
package void truncateEntries(ref TypeTable table, size_t savedLength) {
	auto entries = fp.dynarray.slice(table.entries);
	if (entries.length <= savedLength) return;
	foreach (index; savedLength .. entries.length) {
		const entry = &entries[index];
		if (entry.distinctBase != invalidType) continue;
		if (entry.kind == TypeKind.pointer && !table.pointerIndex.isNull) {
			immutable key = PointerKey(entry.inner, entry.pointerQuals, entry.refKind);
			fp.hashtable.remove(PointerByKey(entries), table.pointerIndex, key);
		} else if (entry.kind == TypeKind.array && !table.arrayIndex.isNull) {
			immutable key = ArrayKey(entry.inner, entry.arraySize, entry.arrayConstElements);
			fp.hashtable.remove(ArrayByKey(entries), table.arrayIndex, key);
		} else if (entry.kind == TypeKind.slice && !table.sliceIndex.isNull) {
			immutable key = SliceKey(entry.inner, entry.arrayConstElements);
			fp.hashtable.remove(SliceByKey(entries), table.sliceIndex, key);
		} else if (entry.kind == TypeKind.function_ && !entry.hasDedicatedParams && fp.dynarray.size(entry.paramStages) == 0 && !table.functionIndex.isNull) {
			const key = FunctionKey(entry.inner, entry.variadic, entry.fnStage, fp.dynarray.slice(entry.parameters));
			fp.hashtable.remove(FunctionByKey(entries), table.functionIndex, key);
		}
	}
	foreach (ref entry; entries[savedLength .. $])
		freeTypeEntry(entry);
	cast(void) fp.dynarray.removeLast(table.entries, entries.length - savedLength);
}

/// Releases all owned strings and arrays inside a single `CType` entry.
package void freeTypeEntry(ref CType entry) {
	fp.string.free(entry.tagName);
	fp.string.free(entry.doirName);
	fp.string.free(entry.lambdaStaticThunkName);
	fp.string.free(entry.cxxTemplateName);
	fp.string.free(entry.cxxDestructorName);
	fp.string.free(entry.cxxVtableDoirName);
	fp.dynarray.free(entry.cxxTemplateArgs);
	foreach (ref field; fp.dynarray.slice(entry.fields))
		fp.string.free(field.name);
	fp.dynarray.free(entry.fields);
	foreach (ref enumMember; fp.dynarray.slice(entry.enumMembers)) {
		fp.string.free(enumMember.name);
		fp.string.free(enumMember.doirName);
	}
	fp.dynarray.free(entry.enumMembers);
	foreach (ref variant; fp.dynarray.slice(entry.variants)) {
		fp.string.free(variant.name);
		fp.string.free(variant.payloadFieldName);
		fp.string.free(variant.doirName);
	}
	fp.dynarray.free(entry.variants);
	fp.dynarray.free(entry.parameters);
	fp.dynarray.free(entry.paramStages);
	foreach (ref pname; fp.dynarray.slice(entry.paramNames))
		fp.string.free(pname);
	fp.dynarray.free(entry.paramNames);
	fp.dynarray.free(entry.typeCtorArgTypes);
	fp.dynarray.free(entry.typeCtorArgVals);
	fp.dynarray.free(entry.typeCtorArgIsType);
}


// --- constructors and queries ------------------------------------------------

/// Returns the fixed `TypeId` for a builtin scalar `kind`.
///
/// Params:
///   table = Initialized type table.
///   kind = Scalar `TypeKind` (`void_` through `vaList`).
///
/// Returns: Canonical `TypeId` for `kind`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(typeOf(table, builtinType(table, TypeKind.double_)).kind == TypeKind.double_);
/// ---
TypeId builtinType(ref const TypeTable table, TypeKind kind) {
	assert(table.initialized, "type table must be initialized");
	assert(cast(size_t) kind < 25, "builtinType requires a scalar TypeKind");
	return cast(TypeId) kind;
}

/// Returns a read-only reference to the `CType` descriptor at `id`.
///
/// Params:
///   table = Initialized type table.
///   id = Valid `TypeId` in `table`.
///
/// Returns: Reference to the stored `CType`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(typeOf(table, builtinType(table, TypeKind.int_)).kind == TypeKind.int_);
/// ---
ref const(CType) typeOf(ref const TypeTable table, TypeId id) {
	assert(id < fp.dynarray.size(table.entries), "type id within bounds");
	return fp.dynarray.slice(table.entries)[id];
}

/// Interns or returns the pointer type `T *` for `pointee`.
///
/// Params:
///   table = Target type table.
///   pointee = Target pointee `TypeId`.
///   qualifiers = Optional `volatile`/`_Atomic` pointee qualifiers.
///   refKind = Optional C++ reference category (`pointer`, `lvalueRef`, or `rvalueRef`).
///
/// Returns: Canonical `TypeId` for `pointee *`, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable intId = builtinType(table, TypeKind.int_);
/// immutable ptrA = makePointer(table, intId);
/// immutable ptrB = makePointer(table, intId);
/// assert(ptrA == ptrB);
/// ---
TypeId makePointer(ref TypeTable table, TypeId pointee, PointerQualifiers qualifiers = PointerQualifiers.none, RefKind refKind = RefKind.pointer) {
	assert(table.initialized, "type table initialized");
	assert(pointee < fp.dynarray.size(table.entries), "valid pointee type");
	immutable storedQuals = cast(PointerQualifiers) (cast(ubyte) qualifiers & 7u);
	immutable lookupKey = PointerKey(pointee, storedQuals, refKind);
	if (!table.pointerIndex.isNull) {
		if (const found = fp.hashtable.find(PointerByKey(fp.dynarray.slice(table.entries)), table.pointerIndex, lookupKey))
			return *found;
	}

	CType created;
	created.kind = TypeKind.pointer;
	created.inner = pointee;
	created.pointerQuals = storedQuals;
	created.refKind = refKind;
	const innerKind = table.entries[pointee].kind;
	if (innerKind == TypeKind.void_ || innerKind == TypeKind.char_ || innerKind == TypeKind.uchar || innerKind == TypeKind.schar) {
		const copy = fp.string.clone("std.byte_pointer");
		if (copy.isNull) return invalidType;
		created.doirName = cast(fp.string.String) copy.get;
		created.doirEmitted = true;
	}
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.string.free(created.doirName);
		return invalidType;
	}
	if (table.pointerIndex.isNull)
		table.pointerIndex = fp.hashtable.create!TypeId();
	if (!table.pointerIndex.isNull)
		cast(void) fp.hashtable.insert(PointerByKey(fp.dynarray.slice(table.entries)), table.pointerIndex, id);
	return id;
}

/// Interns or returns the array type `element[count]`.
///
/// Params:
///   table = Target type table.
///   element = Element `TypeId`.
///   count = Number of elements (`0` for incomplete `T[]`).
///   elemMutability = Element mutability (`mutable_` or `constant_`).
///
/// Returns: Canonical `TypeId` for the array type, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable arrayType = makeArray(table, builtinType(table, TypeKind.int_), 8);
/// assert(typeOf(table, arrayType).arraySize == 8);
/// ---
TypeId makeArray(ref TypeTable table, TypeId element, size_t count, ArrayElementMutability elemMutability = ArrayElementMutability.mutable_) {
	assert(table.initialized, "type table initialized");
	assert(element < fp.dynarray.size(table.entries), "valid element type");
	immutable isConst = elemMutability == ArrayElementMutability.constant_;
	immutable lookupKey = ArrayKey(element, count, isConst);
	if (!table.arrayIndex.isNull) {
		if (const found = fp.hashtable.find(ArrayByKey(fp.dynarray.slice(table.entries)), table.arrayIndex, lookupKey))
			return *found;
	}

	CType created;
	created.kind = TypeKind.array;
	created.inner = element;
	created.arraySize = count;
	created.arrayConstElements = isConst;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) return invalidType;
	if (table.arrayIndex.isNull)
		table.arrayIndex = fp.hashtable.create!TypeId();
	if (!table.arrayIndex.isNull)
		cast(void) fp.hashtable.insert(ArrayByKey(fp.dynarray.slice(table.entries)), table.arrayIndex, id);
	return id;
}

/// Returns or creates the canonical first-class slice type `element[]` (`{ ptr : element *, len : size_t }`) (`CK-Slice`).
///
/// Params:
///   table = Target type table.
///   element = Element `TypeId`.
///   elemMutability = Whether slice elements are writable (`mutable_`) or read-only (`constant_`).
///
/// Returns: Canonical slice `TypeId`, or `invalidType` on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable sliceType = makeSlice(table, builtinType(table, TypeKind.int_));
/// assert(typeOf(table, sliceType).kind == TypeKind.slice);
/// assert(findField(table, sliceType, "__pointer") == 0);
/// assert(findField(table, sliceType, "__length") == 1);
/// ---
TypeId makeSlice(ref TypeTable table, TypeId element, ArrayElementMutability elemMutability = ArrayElementMutability.mutable_) {
	assert(table.initialized, "type table initialized");
	assert(element < fp.dynarray.size(table.entries), "valid slice element type");
	immutable isConst = elemMutability == ArrayElementMutability.constant_;
	immutable lookupKey = SliceKey(element, isConst);
	if (!table.sliceIndex.isNull) {
		if (const found = fp.hashtable.find(SliceByKey(fp.dynarray.slice(table.entries)), table.sliceIndex, lookupKey))
			return *found;
	}

	immutable ptrQuals = isConst ? PointerQualifiers.const_ : PointerQualifiers.none;
	immutable ptrType = makePointer(table, element, ptrQuals);
	if (ptrType == invalidType) return invalidType;
	immutable sizeType = builtinType(table, TypeKind.ulong_);

	CType created;
	created.kind = TypeKind.slice;
	created.inner = element;
	created.arrayConstElements = isConst;
	created.recordComplete = true;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) return invalidType;
	if (!addRecordField(table, id, "__pointer", ptrType, FieldMutability.constant_)
		|| !addRecordField(table, id, "__length", sizeType, FieldMutability.constant_))
		return invalidType;
	if (table.sliceIndex.isNull)
		table.sliceIndex = fp.hashtable.create!TypeId();
	if (!table.sliceIndex.isNull)
		cast(void) fp.hashtable.insert(SliceByKey(fp.dynarray.slice(table.entries)), table.sliceIndex, id);
	return id;
}

/// Interns or returns the canonical SIMD vector type `creek::Vector(element, laneCount)` (`SIMD-Vector`).
///
/// Params:
///   table = Target type table.
///   element = Scalar element `TypeId`.
///   laneCount = Number of SIMD lanes (`1..64`).
///
/// Returns: Canonical vector `TypeId`, or `invalidType` on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable vecType = makeVector(table, builtinType(table, TypeKind.float_), 4);
/// assert(typeOf(table, vecType).kind == TypeKind.vector_);
/// assert(typeSizeBytes(table, vecType) == 16);
/// assert(typeAlignBytes(table, vecType) == 16);
/// ---
TypeId makeVector(ref TypeTable table, TypeId element, size_t laneCount) {
	assert(table.initialized, "type table initialized");
	assert(element < fp.dynarray.size(table.entries), "valid vector element type");
	foreach (index, ref entry; fp.dynarray.slice(table.entries)) {
		if (entry.kind == TypeKind.vector_ && entry.inner == element && entry.arraySize == laneCount && entry.distinctBase == invalidType)
			return cast(TypeId) index;
	}
	CType created;
	created.kind = TypeKind.vector_;
	created.inner = element;
	created.arraySize = laneCount;
	created.recordComplete = true;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	return fp.dynarray.pushBack(table.entries, created) ? id : invalidType;
}

/// Returns or creates the canonical C23 bit-precise integer type `[unsigned] _BitInt(width)` (`1..4096` bits).
///
/// Params:
///   table = Target type table.
///   width = Active bit width (`1..4096`; minimum `2` when signed).
///   signedness = Signed or unsigned interpretation.
///
/// Returns: Canonical `TypeKind.bitInt_` `TypeId`, or `invalidType` on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable bitIntType = makeBitInt(table, 17, BitIntSignedness.unsigned_);
/// assert(typeOf(table, bitIntType).kind == TypeKind.bitInt_);
/// assert(typeSizeBytes(table, bitIntType) == 4);
/// assert(typeAlignBytes(table, bitIntType) == 4);
/// ---
TypeId makeBitInt(ref TypeTable table, uint width, BitIntSignedness signedness) {
	assert(table.initialized, "type table initialized");
	assert(width >= 1, "_BitInt width at least 1");
	assert(width <= 4096, "_BitInt width at most 4096");
	immutable isUnsigned = signedness == BitIntSignedness.unsigned_;
	foreach (index, ref entry; fp.dynarray.slice(table.entries)) {
		if (entry.kind == TypeKind.bitInt_ && entry.bitIntWidth == width && entry.bitIntUnsigned == isUnsigned && entry.distinctBase == invalidType)
			return cast(TypeId) index;
	}
	CType created;
	created.kind = TypeKind.bitInt_;
	created.bitIntWidth = width;
	created.bitIntUnsigned = isUnsigned;
	created.recordComplete = true;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	return fp.dynarray.pushBack(table.entries, created) ? id : invalidType;
}

/// Returns the backing storage bit width (`8`, `16`, `32`, `64`, or `ceil(width / 64) * 64`) of `_BitInt(width)`.
///
/// Params:
///   width = Active `_BitInt` bit width (`1..4096`).
///
/// Returns: Backing storage width in bits matching x86-64 SysV `_BitInt` layout.
///
/// Examples:
/// ---
/// assert(bitIntStorageBits(3) == 8);
/// assert(bitIntStorageBits(17) == 32);
/// assert(bitIntStorageBits(65) == 128);
/// ---
uint bitIntStorageBits(uint width) @safe {
	if (width <= 8) return 8;
	if (width <= 16) return 16;
	if (width <= 32) return 32;
	if (width <= 64) return 64;
	return ((width + 63u) / 64u) * 64u;
}

/// Returns the 64-bit limb count (`ceil(width / 64)`) for a wide `_BitInt(width)` (`width > 64`).
///
/// Params:
///   width = Active `_BitInt` bit width.
///
/// Returns: Number of 64-bit limbs.
///
/// Examples:
/// ---
/// assert(bitIntLimbCount(65) == 2);
/// assert(bitIntLimbCount(256) == 4);
/// ---
uint bitIntLimbCount(uint width) @safe {
	return (width + 63u) / 64u;
}

/// Returns the target limb bit width (`32` on ILP32, `64` on LP64/LLP64) matching DOIR `std.arbitrarily_sized_integers.limb_bits`.
package uint bitIntLimbBits(ref const TypeTable table) @safe {
	return table.targetModel == TargetDataModel.ilp32 ? 32u : 64u;
}

/// Returns the backing storage bit width for `_BitInt(width)` on a target with `limbBits`-bit limbs.
package uint bitIntStorageBitsForModel(uint width, uint limbBits) @safe {
	if (width <= 8) return 8;
	if (width <= 16) return 16;
	if (width <= 32) return 32;
	if (width <= limbBits) return limbBits;
	return ((width + limbBits - 1u) / limbBits) * limbBits;
}

/// Returns true when `id` is a wide `_BitInt(N)` (`N > limbBits`) represented as a multi-limb struct.
package bool isWideBitInt(ref const TypeTable table, TypeId id) {
	if (id >= fp.dynarray.size(table.entries)) return false;
	const entry = &table.entries[id];
	return entry.kind == TypeKind.bitInt_ && entry.bitIntWidth > bitIntLimbBits(table);
}

/// Returns true when integer type `id` is signed (handling both standard integers and `_BitInt(N)`).
package bool isSignedIntegerType(ref const TypeTable table, TypeId id) {
	if (id >= fp.dynarray.size(table.entries)) return false;
	const entry = &table.entries[id];
	if (entry.kind == TypeKind.bitInt_) return !entry.bitIntUnsigned;
	return isSignedKind(entry.kind);
}

/// Returns the active bit width of integer type `id` (handling both standard integers and `_BitInt(N)`).
package uint integerTypeBits(ref const TypeTable table, TypeId id) {
	if (id >= fp.dynarray.size(table.entries)) return 0;
	const entry = &table.entries[id];
	if (entry.kind == TypeKind.bitInt_) return entry.bitIntWidth;
	return scalarBitsForModel(entry.kind, table.targetModel);
}

/// Marks a `makeDistinctCopy` type as a nominal `creek::Distinct(T)` type that forbids implicit conversions with `T`.
package void markNominalDistinct(ref TypeTable table, TypeId id) {
	if (id < fp.dynarray.size(table.entries))
		table.entries[id].isNominalDistinct = true;
}

/// Marks a `struct`/`union` record as `[[creek::move_only]]` (non-copyable; requires `creek::move(&x)`).
package void markMoveOnly(ref TypeTable table, TypeId id) {
	if (id < fp.dynarray.size(table.entries))
		table.entries[id].isMoveOnly = true;
}

/// Records the materialized DOIR constant symbol name on an `enum` enumerator for `e.entity` reflection.
package void setEnumMemberDoirName(ref TypeTable table, TypeId enumType, size_t memberIndex, const(char)[] doirName) {
	if (enumType >= fp.dynarray.size(table.entries) || doirName.length == 0) return;
	auto members = fp.dynarray.slice(table.entries[enumType].enumMembers);
	if (memberIndex >= members.length) return;
	const copy = fp.string.clone(doirName);
	if (copy.isNull) return;
	fp.string.free(members[memberIndex].doirName);
	members[memberIndex].doirName = cast(fp.string.String) copy.get;
}

/// Records the materialized DOIR constant symbol name on an `enum union` variant for `e.entity` reflection.
package void setTaggedVariantDoirName(ref TypeTable table, TypeId enumType, size_t variantIndex, const(char)[] doirName) {
	if (enumType >= fp.dynarray.size(table.entries) || doirName.length == 0) return;
	auto variants = fp.dynarray.slice(table.entries[enumType].variants);
	if (variantIndex >= variants.length) return;
	const copy = fp.string.clone(doirName);
	if (copy.isNull) return;
	fp.string.free(variants[variantIndex].doirName);
	variants[variantIndex].doirName = cast(fp.string.String) copy.get;
}

/// Marks a newly created struct record `recordId` as a Creek `enum union` with backing tag type `tagType` (`CK-EnumUnion`).
///
/// Params:
///   table = Target type table.
///   recordId = Target `TypeKind.record` id.
///   tagType = Underlying integer or enum type for the discriminant tag.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Opt");
/// markTaggedUnion(table, rec, builtinType(table, TypeKind.int_));
/// assert(typeOf(table, rec).isTaggedUnion);
/// ---
void markTaggedUnion(ref TypeTable table, TypeId recordId, TypeId tagType) {
	assert(recordId < fp.dynarray.size(table.entries), "valid recordId");
	table.entries[recordId].isTaggedUnion = true;
	table.entries[recordId].tagEnumType = tagType;
}

/// Appends one variant to a Creek `enum union` record type `recordId` (`CK-EnumUnion`).
///
/// Params:
///   table = Target type table.
///   recordId = Target tagged-union `TypeKind.record` id.
///   variantName = Variant identifier.
///   tagValue = Discriminant integer value.
///   payloadType = Payload `TypeId`, or `invalidType` for a unit variant.
///   shape = Payload shape (`single`, `positionalTuple`, or `voidUnit`).
///
/// Returns: Zero-based variant index on success, or `fp.pointer.notFound` on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Opt");
/// markTaggedUnion(table, rec, builtinType(table, TypeKind.int_));
/// assert(addTaggedVariant(table, rec, "None", 0, invalidType) == 0);
/// assert(addTaggedVariant(table, rec, "Some", 1, builtinType(table, TypeKind.int_)) == 1);
/// ---
size_t addTaggedVariant(ref TypeTable table, TypeId recordId, const(char)[] variantName, long tagValue, TypeId payloadType, VariantPayloadShape shape = VariantPayloadShape.single) {
	assert(recordId < fp.dynarray.size(table.entries), "valid tagged union recordId");
	immutable variantIndex = fp.dynarray.size(table.entries[recordId].variants);
	const nameCopy = fp.string.clone(variantName);
	if (nameCopy.isNull) return fp.pointer.notFound;
	immutable effectivePayload = shape == VariantPayloadShape.voidUnit ? invalidType : payloadType;
	fp.string.String fieldName;
	if (effectivePayload != invalidType) {
		if (!fp.string.concatenate(fieldName, "_v") || !fp.string.numbers.appendUnsigned(fieldName, variantIndex)) {
			auto owned = cast(fp.string.String) nameCopy.get;
			fp.string.free(owned);
			fp.string.free(fieldName);
			return fp.pointer.notFound;
		}
	}
	TaggedVariantInfo info;
	info.name = cast(fp.string.String) nameCopy.get;
	info.payloadFieldName = fieldName;
	info.tagValue = tagValue;
	info.payloadType = effectivePayload;
	info.hasPayload = effectivePayload != invalidType;
	info.isTuplePayload = shape == VariantPayloadShape.positionalTuple && effectivePayload != invalidType;
	info.isVoidPayload = shape == VariantPayloadShape.voidUnit;
	if (!fp.dynarray.pushBack(table.entries[recordId].variants, info)) {
		fp.string.free(info.name);
		fp.string.free(info.payloadFieldName);
		return fp.pointer.notFound;
	}
	return variantIndex;
}

/// Sets the payload union `TypeId` on a deserialized `enum union` record (`PP-Headers`).
///
/// Params:
///   table = Canonical type table.
///   recordId = Tagged-union `TypeId`.
///   payloadUnionId = Deserialized inner union `TypeId`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Opt");
/// setTaggedUnionPayloadUnion(table, rec, invalidType);
/// assert(typeOf(table, rec).payloadUnionType == invalidType);
/// ---
void setTaggedUnionPayloadUnion(ref TypeTable table, TypeId recordId, TypeId payloadUnionId) {
	assert(recordId < fp.dynarray.size(table.entries), "valid tagged union recordId");
	table.entries[recordId].payloadUnionType = payloadUnionId;
}

/// Finds a variant named `variantName` inside tagged union `recordId`.
///
/// Params:
///   table = Canonical type table.
///   recordId = Tagged-union `TypeId`.
///   variantName = Variant identifier to look up.
///
/// Returns: Zero-based index into `variants`, or `fp.pointer.notFound` if absent.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Opt");
/// markTaggedUnion(table, rec, builtinType(table, TypeKind.int_));
/// assert(addTaggedVariant(table, rec, "None", 0, invalidType) == 0);
/// assert(findTaggedVariant(table, rec, "None") == 0);
/// ---
size_t findTaggedVariant(ref const TypeTable table, TypeId recordId, const(char)[] variantName) {
	if (recordId >= fp.dynarray.size(table.entries) || !table.entries[recordId].isTaggedUnion)
		return fp.pointer.notFound;
	foreach (index, ref variant; fp.dynarray.slice(table.entries[recordId].variants))
		if (fp.string.slice(variant.name) == variantName) return index;
	return fp.pointer.notFound;
}

/// Finalizes the physical layout of tagged union `recordId` (`{ tag : TagType; [payload : union { ... }]; }`) (`CK-EnumUnion`).
///
/// Params:
///   table = Target type table.
///   recordId = Tagged-union `TypeId`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Opt");
/// markTaggedUnion(table, rec, builtinType(table, TypeKind.int_));
/// assert(addTaggedVariant(table, rec, "Some", 1, builtinType(table, TypeKind.int_)) == 0);
/// assert(finalizeTaggedUnionLayout(table, rec));
/// assert(typeOf(table, rec).recordComplete);
/// ---
bool finalizeTaggedUnionLayout(ref TypeTable table, TypeId recordId) {
	assert(recordId < fp.dynarray.size(table.entries), "valid tagged union record id");
	assert(table.entries[recordId].isTaggedUnion, "record is a tagged union");
	immutable tagType = table.entries[recordId].tagEnumType != invalidType
		? table.entries[recordId].tagEnumType
		: selectSmallestTaggedUnionTagType(table, recordId);
	table.entries[recordId].tagEnumType = tagType;
	if (!addRecordField(table, recordId, "_tag", tagType)) return false;

	bool anyPayload = false;
	foreach (ref variant; fp.dynarray.slice(table.entries[recordId].variants)) {
		if (variant.hasPayload) { anyPayload = true; break; }
	}
	if (anyPayload) {
		immutable unionId = createRecord(table, RecordKind.union_, "");
		if (unionId == invalidType) return false;
		immutable variantCount = fp.dynarray.size(table.entries[recordId].variants);
		foreach (index; 0 .. variantCount) {
			immutable hasPay = table.entries[recordId].variants[index].hasPayload;
			if (!hasPay) continue;
			immutable payType = table.entries[recordId].variants[index].payloadType;
			const payFieldCopy = fp.string.clone(fp.string.slice(table.entries[recordId].variants[index].payloadFieldName));
			if (payFieldCopy.isNull) return false;
			auto payFieldOwned = cast(fp.string.String) payFieldCopy.get;
			scope(exit) fp.string.free(payFieldOwned);
			if (!addRecordField(table, unionId, fp.string.slice(payFieldOwned), payType))
				return false;
		}
		markRecordComplete(table, unionId);
		table.entries[recordId].payloadUnionType = unionId;
		if (!addRecordField(table, recordId, "_payload", unionId)) return false;
	}
	markRecordComplete(table, recordId);
	return true;
}

private TypeId selectSmallestTaggedUnionTagType(ref const TypeTable table, TypeId recordId) {
	const variants = fp.dynarray.slice(table.entries[recordId].variants);
	if (variants.length == 0)
		return builtinType(table, TypeKind.uchar);
	long minTag = variants[0].tagValue;
	long maxTag = variants[0].tagValue;
	foreach (ref variant; variants[1 .. $]) {
		if (variant.tagValue < minTag) minTag = variant.tagValue;
		if (variant.tagValue > maxTag) maxTag = variant.tagValue;
	}
	if (minTag < 0) {
		if (minTag >= -128L && maxTag <= 127L) return builtinType(table, TypeKind.schar);
		if (minTag >= -32_768L && maxTag <= 32_767L) return builtinType(table, TypeKind.short_);
		if (minTag >= -2_147_483_648L && maxTag <= 2_147_483_647L) return builtinType(table, TypeKind.int_);
		return builtinType(table, TypeKind.long_);
	}
	if (maxTag <= 255L) return builtinType(table, TypeKind.uchar);
	if (maxTag <= 65_535L) return builtinType(table, TypeKind.ushort_);
	if (maxTag <= 4_294_967_295L) return builtinType(table, TypeKind.uint_);
	return builtinType(table, TypeKind.ulong_);
}

// bounded: `2` (direct field or single bitfield-backing lookup)
/// Computes the LP64 byte offset of `fieldIndex` inside record type `recordId` (`CK-Reflect`).
///
/// Params:
///   table = Canonical type table.
///   recordId = Complete `TypeKind.record` id.
///   fieldIndex = Zero-based index into `typeOf(table, recordId).fields`.
///
/// Returns: Byte offset of the field (always `0` for `union` records).
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Pair");
/// assert(addRecordField(table, rec, "a", builtinType(table, TypeKind.char_)));
/// assert(addRecordField(table, rec, "b", builtinType(table, TypeKind.int_)));
/// markRecordComplete(table, rec);
/// assert(fieldOffsetBytes(table, rec, 0) == 0);
/// assert(fieldOffsetBytes(table, rec, 1) == 4);
/// ---
size_t fieldOffsetBytes(ref const TypeTable table, TypeId recordId, size_t fieldIndex) {
	if (recordId >= fp.dynarray.size(table.entries)) return 0;
	const entry = &table.entries[recordId];
	if (entry.kind != TypeKind.record || entry.recordKind == RecordKind.union_) return 0;
	size_t offset = 0;
	foreach (index, ref field; fp.dynarray.slice(entry.fields)) {
		if (field.bitWidth > 0) {
			if (index == fieldIndex) return field.backingFieldIndex != fp.pointer.notFound
				? fieldOffsetBytes(table, recordId, field.backingFieldIndex) + (field.bitOffset / 8)
				: offset;
			continue;
		}
		immutable rawNat = typeAlignBytes(table, field.fieldType, 0);
		immutable natAlign = effectiveRecordFieldNatAlign(*entry, rawNat);
		immutable fieldAlign = field.alignBytes > natAlign ? field.alignBytes : natAlign;
		offset = (offset + fieldAlign - 1) & ~(fieldAlign - 1);
		if (index == fieldIndex) return offset;
		offset += typeSizeBytes(table, field.fieldType, 0);
	}
	return offset;
}

/// Creates a new `struct` or `union` record type (initially incomplete until `setRecordFields` is called).
///
/// Params:
///   table = Target type table.
///   kind = `RecordKind.struct_` or `RecordKind.union_`.
///   tagName = Optional C tag name (may be empty for anonymous records).
///
/// Returns: Fresh `TypeId`, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Pair");
/// assert(rec != invalidType);
/// ---
TypeId createRecord(ref TypeTable table, RecordKind kind, const(char)[] tagName) {
	assert(table.initialized, "type table initialized");

	CType created;
	created.kind = TypeKind.record;
	created.recordKind = kind;
	if (tagName.length > 0) {
		const copy = fp.string.clone(tagName);
		if (copy.isNull) return invalidType;
		created.tagName = cast(fp.string.String) copy.get;
	}
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.string.free(created.tagName);
		return invalidType;
	}
	return id;
}

/// Appends one field `(name, fieldType)` to record type `recordId`.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target `TypeKind.record` type id.
///   fieldName = Member identifier (may be empty).
///   fieldType = Member canonical `TypeId`.
///   mutability = Field-level mutability (`inherited`, `constant_`, or `mutable_`).
///   promotion = Whether this field is an ordinary member or a `using` field (`CK-UsingField`).
///   defaultInitNode = Optional default field `initializer` CST entity.
///   defaultInitCstRoot = Owning CST root entity for `defaultInitNode`.
///   qualifiers = Field-level `volatile`/`_Atomic` qualifiers.
///   alignBytes = Explicit per-field `alignas(N)` minimum byte alignment (`0` = natural).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Box");
/// assert(addRecordField(table, rec, "value", builtinType(table, TypeKind.int_)));
/// markRecordComplete(table, rec);
/// assert(findField(table, rec, "value") == 0);
/// ---
bool addRecordField(ref TypeTable table, TypeId recordId, const(char)[] fieldName, TypeId fieldType, FieldMutability mutability = FieldMutability.inherited, FieldPromotion promotion = FieldPromotion.plain, ecrs.registry.EntityId defaultInitNode = ecrs.registry.invalidEntity, ecrs.registry.EntityId defaultInitCstRoot = ecrs.registry.invalidEntity, PointerQualifiers qualifiers = PointerQualifiers.none, size_t alignBytes = 0) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	assert(table.entries[recordId].kind == TypeKind.record || table.entries[recordId].kind == TypeKind.slice, "target type is a record or slice");

	FieldEntry field;
	field.fieldType = fieldType;
	field.alignBytes = alignBytes;
	field.mutability = mutability;
	field.isUsing = promotion == FieldPromotion.usingField;
	field.isVolatile = (cast(ubyte) qualifiers & cast(ubyte) PointerQualifiers.volatile_) != 0;
	field.isAtomic = (cast(ubyte) qualifiers & cast(ubyte) PointerQualifiers.atomic_) != 0;
	field.defaultInitNode = defaultInitNode;
	field.defaultInitCstRoot = defaultInitCstRoot;
	if (fieldName.length > 0) {
		const copy = fp.string.clone(fieldName);
		if (copy.isNull) return false;
		field.name = cast(fp.string.String) copy.get;
	}
	if (!fp.dynarray.pushBack(table.entries[recordId].fields, field)) {
		fp.string.free(field.name);
		return false;
	}
	return true;
}

/// Records one declared enumerator on an enum `TypeId` for `=>` `switch` exhaustiveness checking (`CK-SwitchExhaustive`).
///
/// Params:
///   table = Type table owning `enumId`.
///   enumId = Enum `TypeId`.
///   memberName = Enumerator identifier.
///   memberValue = Integer value of the enumerator.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable enumId = makeNamedEnum(table, builtinType(table, TypeKind.int_), "Color", 0);
/// assert(addEnumMember(table, enumId, "RED", 0));
/// assert(fp.dynarray.size(typeOf(table, enumId).enumMembers) == 1);
/// ---
bool addEnumMember(ref TypeTable table, TypeId enumId, const(char)[] memberName, long memberValue) {
	if (enumId >= fp.dynarray.size(table.entries) || memberName.length == 0) return false;
	const copy = fp.string.clone(memberName);
	if (copy.isNull) return false;
	EnumMemberInfo info;
	info.name = cast(fp.string.String) copy.get;
	info.value = memberValue;
	if (!fp.dynarray.pushBack(table.entries[enumId].enumMembers, info)) {
		fp.string.free(info.name);
		return false;
	}
	return true;
}

/// Diagnostic attribute flags attached to a `CType` (`[[nodiscard]]`, `[[deprecated]]`).
package enum TypeWarningFlag : ubyte {
	none = 0,
	nodiscard = 1,
	deprecated_ = 2,
}

/// Marks `typeId` with `[[nodiscard]]` and/or `[[deprecated]]` diagnostic flags.
package void setTypeWarningFlags(ref TypeTable table, TypeId typeId, TypeWarningFlag flags) {
	if (typeId == invalidType || typeId >= fp.dynarray.size(table.entries)) return;
	if ((cast(ubyte) flags & cast(ubyte) TypeWarningFlag.nodiscard) != 0) table.entries[typeId].isNodiscard = true;
	if ((cast(ubyte) flags & cast(ubyte) TypeWarningFlag.deprecated_) != 0) table.entries[typeId].isDeprecated = true;
}

/// Appends one bitfield member to `recordId` packed at `(bitOffset, bitWidth)` inside `backingFieldIndex`.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target record `TypeId`.
///   fieldName = Bitfield member identifier (may be empty for anonymous padding).
///   fieldType = Declared integer `TypeId` of the bitfield.
///   backingFieldIndex = Storage-unit field index inside `recordId.fields`.
///   bitOffset = Starting bit offset inside the storage unit.
///   bitWidth = Width in bits (must be > 0).
///   mutability = Field-level mutability (`inherited`, `constant_`, or `mutable_`).
///   defaultInitNode = Optional default field `initializer` CST entity.
///   defaultInitCstRoot = Owning CST root entity for `defaultInitNode`.
///   qualifiers = Field-level `volatile` qualifier.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Bits");
/// immutable backing = addBitfieldStorage(table, rec, builtinType(table, TypeKind.uint_));
/// assert(addBitfieldMember(table, rec, "flag", builtinType(table, TypeKind.uint_), backing, 0, 3));
/// ---
bool addBitfieldMember(ref TypeTable table, TypeId recordId, const(char)[] fieldName, TypeId fieldType, size_t backingFieldIndex, uint bitOffset, uint bitWidth, FieldMutability mutability = FieldMutability.inherited, ecrs.registry.EntityId defaultInitNode = ecrs.registry.invalidEntity, ecrs.registry.EntityId defaultInitCstRoot = ecrs.registry.invalidEntity, PointerQualifiers qualifiers = PointerQualifiers.none) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	assert(bitWidth > 0, "bitfield width must be positive");
	FieldEntry field;
	field.fieldType = fieldType;
	field.backingFieldIndex = backingFieldIndex;
	field.bitOffset = bitOffset;
	field.bitWidth = bitWidth;
	field.mutability = mutability;
	field.isVolatile = (cast(ubyte) qualifiers & cast(ubyte) PointerQualifiers.volatile_) != 0;
	field.isAtomic = (cast(ubyte) qualifiers & cast(ubyte) PointerQualifiers.atomic_) != 0;
	field.defaultInitNode = defaultInitNode;
	field.defaultInitCstRoot = defaultInitCstRoot;
	if (fieldName.length > 0) {
		const copy = fp.string.clone(fieldName);
		if (copy.isNull) return false;
		field.name = cast(fp.string.String) copy.get;
	}
	if (!fp.dynarray.pushBack(table.entries[recordId].fields, field)) {
		fp.string.free(field.name);
		return false;
	}
	return true;
}

/// Updates the backing storage `fieldType` of synthesized bitfield unit `storageIndex` inside `recordId`.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target record `TypeId`.
///   storageIndex = Backing storage field index previously returned by `addBitfieldStorage`.
///   newStorageType = Replacement storage `TypeId` (typically `uchar[runBytes]`).
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Bits");
/// immutable byteType = builtinType(table, TypeKind.uchar);
/// immutable idx = addBitfieldStorage(table, rec, makeArray(table, byteType, 1));
/// updateBitfieldStorageType(table, rec, idx, makeArray(table, byteType, 3));
/// assert(typeOf(table, typeOf(table, rec).fields[idx].fieldType).arraySize == 3);
/// ---
void updateBitfieldStorageType(ref TypeTable table, TypeId recordId, size_t storageIndex, TypeId newStorageType) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	assert(storageIndex < fp.dynarray.size(table.entries[recordId].fields), "valid storage index");
	table.entries[recordId].fields[storageIndex].fieldType = newStorageType;
}

/// Appends a synthesized bitfield backing storage field (`_bf_N`) of `storageType` to `recordId` and returns its field index.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target record `TypeId`.
///   storageType = Backing integer storage `TypeId` (`uint_` or `ulong_`).
///
/// Returns: Field index in `recordId.fields`, or `fp.pointer.notFound` on refusal.
///
/// Examples:
/// ---
/// static import fp.pointer;
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Bits");
/// assert(addBitfieldStorage(table, rec, builtinType(table, TypeKind.uint_)) != fp.pointer.notFound);
/// ---
size_t addBitfieldStorage(ref TypeTable table, TypeId recordId, TypeId storageType) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	auto name = makeSyntheticName(table, "_bf_");
	if (fp.string.size(name) == 0) return fp.pointer.notFound;
	FieldEntry field;
	field.name = name;
	field.fieldType = storageType;
	field.isBackingStorage = true;
	immutable index = fp.dynarray.size(table.entries[recordId].fields);
	if (!fp.dynarray.pushBack(table.entries[recordId].fields, field)) {
		fp.string.free(field.name);
		return fp.pointer.notFound;
	}
	return index;
}

/// Records a `#pragma pack(N)` maximum field alignment cap (`0` disables clamping) on record `recordId`.
package void setRecordPackAlign(ref TypeTable table, TypeId recordId, size_t packAlign) {
	assert(recordId < fp.dynarray.size(table.entries), "valid recordId");
	if (packAlign == 1)
		table.entries[recordId].isPacked = true;
	else if (packAlign > 1)
		table.entries[recordId].packAlign = packAlign;
}

/// Computes the effective natural alignment of a member inside `entry` after `isPacked` and `#pragma pack(N)` clamping.
package size_t effectiveRecordFieldNatAlign(ref const CType entry, size_t naturalAlign) @safe {
	if (entry.isPacked) return 1;
	if (entry.packAlign > 0 && naturalAlign > entry.packAlign) return entry.packAlign;
	return naturalAlign;
}

/// Records an explicit minimum byte alignment from `alignas(...)` on `recordId`.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target record `TypeId`.
///   alignBytes = Minimum power-of-two alignment in bytes.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Aligned");
/// raiseRecordAlignment(table, rec, 64);
/// assert(typeOf(table, rec).recordAlignBytes == 64);
/// ---
void raiseRecordAlignment(ref TypeTable table, TypeId recordId, size_t alignBytes) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	if (alignBytes > table.entries[recordId].recordAlignBytes)
		table.entries[recordId].recordAlignBytes = alignBytes;
}

/// Marks `recordId` as having a complete struct/union body.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target `TypeKind.record` type id.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Empty");
/// markRecordComplete(table, rec);
/// assert(typeOf(table, rec).recordComplete);
/// ---
void markRecordComplete(ref TypeTable table, TypeId recordId) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	table.entries[recordId].recordComplete = true;
}

/// Records the owning Creek namespace index on `recordId` (`0` = global root).
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target `TypeKind.record` type id.
///   namespaceIndex = Index into `EmitState.namespaces`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Vec2");
/// setRecordNamespace(table, rec, 2);
/// assert(typeOf(table, rec).ownerNamespace == 2);
/// ---
void setRecordNamespace(ref TypeTable table, TypeId recordId, size_t namespaceIndex) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	table.entries[recordId].ownerNamespace = namespaceIndex;
}

/// Binds `typeId` (`struct`, `union`, or `enum`) to its Creek type-namespace index `namespaceIndex` (`CK-TypeNamespace`).
///
/// Params:
///   table = Type table owning `typeId`.
///   typeId = Target `struct`, `union`, or `enum` type id.
///   namespaceIndex = Index into `EmitState.namespaces`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Vec2");
/// setTypeNamespace(table, rec, 3);
/// assert(typeOf(table, rec).typeNamespace == 3);
/// ---
void setTypeNamespace(ref TypeTable table, TypeId typeId, size_t namespaceIndex) {
	assert(typeId < fp.dynarray.size(table.entries), "valid type id");
	table.entries[typeId].typeNamespace = namespaceIndex;
}

/// Marks `recordId` as a C++ class (`[[creek::cxx::class]]`) for MSVC `V` vs `U` mangling.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target `TypeKind.record` type id.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Box");
/// markCxxClass(table, rec);
/// assert(typeOf(table, rec).isCxxClass);
/// ---
void markCxxClass(ref TypeTable table, TypeId recordId) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	table.entries[recordId].isCxxClass = true;
}

/// Returns or creates a canonical `TypeKind.doirType` entry mapping directly to DOIR type path `doirPath` (e.g. `"std.meta.entity"`).
///
/// Params:
///   table = Type table.
///   doirPath = Dot-separated DOIR type path.
///
/// Returns: Canonical `TypeId`, or `invalidType` on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable ent = makeDoirType(table, "std.meta.entity");
/// assert(ent != invalidType);
/// assert(makeDoirType(table, "std.meta.entity") == ent);
/// ---
TypeId makeDoirType(ref TypeTable table, const(char)[] doirPath) {
	if (doirPath.length == 0) return invalidType;
	foreach (index, ref entry; fp.dynarray.slice(table.entries)) {
		if (entry.kind == TypeKind.doirType && fp.string.slice(entry.doirName) == doirPath)
			return cast(TypeId) index;
	}
	const copy = fp.string.clone(doirPath);
	if (copy.isNull) return invalidType;
	CType created;
	created.kind = TypeKind.doirType;
	created.doirName = cast(fp.string.String) copy.get;
	created.doirEmitted = true;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.string.free(created.doirName);
		return invalidType;
	}
	return id;
}

/// Looks up field index by `fieldName` inside `recordId`, or returns `fp.pointer.notFound`.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Record `TypeId`.
///   fieldName = Member name to locate.
///
/// Returns: 0-based index into `fields`, or `fp.pointer.notFound`.
///
/// Examples:
/// ---
/// static import fp.pointer;
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "S");
/// assert(findField(table, rec, "missing") == fp.pointer.notFound);
/// ---
size_t findField(ref const TypeTable table, TypeId recordId, const(char)[] fieldName) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	foreach (index, ref field; fp.dynarray.slice(table.entries[recordId].fields))
		if (fp.string.slice(field.name) == fieldName) return index;
	return fp.pointer.notFound;
}

/// Returns the target record `TypeId` of an embedded value `using` member field, or `invalidType`.
///
/// Params:
///   table = Type table.
///   fieldType = Declared `TypeId` of the `using` member field.
///
/// Returns: Promoted target record `TypeId`, or `invalidType` if `fieldType` is not a value record.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "T");
/// assert(usingTargetRecord(table, rec) == rec);
/// assert(usingTargetRecord(table, makePointer(table, rec)) == invalidType);
/// assert(usingTargetRecord(table, builtinType(table, TypeKind.int_)) == invalidType);
/// ---
TypeId usingTargetRecord(ref const TypeTable table, TypeId fieldType) {
	if (fieldType == invalidType || fieldType >= fp.dynarray.size(table.entries))
		return invalidType;
	const info = &table.entries[fieldType];
	return info.kind == TypeKind.record ? fieldType : invalidType;
}

/// Resolves `fieldName` directly on `recordId` or recursively through `using` fields, shadowing promoted fields with own fields and reporting sibling collisions as `ambiguous` (`CK-UsingField`).
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Outer record `TypeId`.
///   fieldName = Member field name to resolve.
///
/// Returns: `PromotedFieldPath` describing the resolution status and field hop chain.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable innerRec = createRecord(table, RecordKind.struct_, "Inner");
/// assert(addRecordField(table, innerRec, "x", builtinType(table, TypeKind.int_)));
/// markRecordComplete(table, innerRec);
/// immutable outerRec = createRecord(table, RecordKind.struct_, "Outer");
/// assert(addRecordField(table, outerRec, "inner", innerRec, FieldMutability.inherited, FieldPromotion.usingField));
/// markRecordComplete(table, outerRec);
/// immutable path = resolvePromotedField(table, outerRec, "x");
/// assert(path.status == FieldLookupStatus.found);
/// assert(path.stepCount == 2);
/// ---
PromotedFieldPath resolvePromotedField(ref const TypeTable table, TypeId recordId, const(char)[] fieldName) {
	PromotedFieldPath empty;
	if (recordId == invalidType || recordId >= fp.dynarray.size(table.entries)
		|| (table.entries[recordId].kind != TypeKind.record && table.entries[recordId].kind != TypeKind.slice) || fieldName.length == 0)
		return empty;
	TypeId[PromotedFieldPath.maxDepth] visited;
	return resolvePromotedFieldRec(table, recordId, fieldName, visited[], 0);
}

// bounded: `PromotedFieldPath.maxDepth`, walking `using` record chains with cycle guard
private PromotedFieldPath resolvePromotedFieldRec(ref const TypeTable table, TypeId recordId, const(char)[] fieldName, TypeId[] visited, size_t depth) {
	PromotedFieldPath result;
	if (depth >= PromotedFieldPath.maxDepth) return result;
	foreach (seen; visited[0 .. depth])
		if (seen == recordId) return result;
	visited[depth] = recordId;

	immutable direct = findField(table, recordId, fieldName);
	if (direct != fp.pointer.notFound) {
		result.steps[0] = direct;
		result.stepCount = 1;
		result.leafRecordId = recordId;
		result.leafFieldIndex = direct;
		result.status = FieldLookupStatus.found;
		return result;
	}
	bool matched = false;
	foreach (index, ref field; fp.dynarray.slice(table.entries[recordId].fields)) {
		if (!field.isUsing) continue;
		immutable subRecord = usingTargetRecord(table, field.fieldType);
		if (subRecord == invalidType) continue;
		immutable sub = resolvePromotedFieldRec(table, subRecord, fieldName, visited, depth + 1);
		if (sub.status == FieldLookupStatus.ambiguous) {
			result.status = FieldLookupStatus.ambiguous;
			return result;
		}
		if (sub.status != FieldLookupStatus.found) continue;
		if (matched) {
			result.status = FieldLookupStatus.ambiguous;
			return result;
		}
		if (sub.stepCount + 1 > PromotedFieldPath.maxDepth) continue;
		result.steps[0] = index;
		foreach (stepPos; 0 .. sub.stepCount)
			result.steps[stepPos + 1] = sub.steps[stepPos];
		result.stepCount = sub.stepCount + 1;
		result.leafRecordId = sub.leafRecordId;
		result.leafFieldIndex = sub.leafFieldIndex;
		result.status = FieldLookupStatus.found;
		matched = true;
	}
	return result;
}

/// Interns or returns a function type `(params...) -> returnType`.
///
/// Params:
///   table = Target type table.
///   returnType = Return `TypeId`.
///   parameters = Parameter `TypeId` slice.
///   variadic = Fixed or variadic calling convention.
///   stage = Function comptime evaluation stage (`dual`, `neverComptime`, or `alwaysComptime`).
///   zeroParamPolicy = Whether 0-parameter `dual` functions retain `dual` stage.
///
/// Returns: Canonical `TypeId` for the function type, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable intId = builtinType(table, TypeKind.int_);
/// immutable TypeId[1] parameterTypes = [intId];
/// immutable fnType = makeFunction(table, intId, parameterTypes[], VariadicKind.fixed);
/// assert(typeOf(table, fnType).kind == TypeKind.function_);
/// ---
TypeId makeFunction(ref TypeTable table, TypeId returnType, const(TypeId)[] parameters, VariadicKind variadic, FunctionStage stage = FunctionStage.dual, ZeroParamStage zeroParamPolicy = ZeroParamStage.runtimeDefault) {
	assert(table.initialized, "type table initialized");
	assert(returnType < fp.dynarray.size(table.entries), "valid return type");

	immutable effectiveStage = (stage == FunctionStage.dual && (variadic == VariadicKind.variadic || (parameters.length == 0 && zeroParamPolicy != ZeroParamStage.preserveDual)))
		? FunctionStage.neverComptime
		: stage;
	const lookupKey = FunctionKey(returnType, variadic, effectiveStage, parameters);
	if (!table.functionIndex.isNull) {
		if (const found = fp.hashtable.find(FunctionByKey(fp.dynarray.slice(table.entries)), table.functionIndex, lookupKey))
			return *found;
	}

	CType created;
	created.kind = TypeKind.function_;
	created.inner = returnType;
	created.variadic = variadic;
	created.fnStage = effectiveStage;
	foreach (paramType; parameters) {
		if (!fp.dynarray.pushBack(created.parameters, paramType)) {
			fp.dynarray.free(created.parameters);
			return invalidType;
		}
	}
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.dynarray.free(created.parameters);
		return invalidType;
	}
	if (table.functionIndex.isNull)
		table.functionIndex = fp.hashtable.create!TypeId();
	if (!table.functionIndex.isNull)
		cast(void) fp.hashtable.insert(FunctionByKey(fp.dynarray.slice(table.entries)), table.functionIndex, id);
	return id;
}

/// Returns a function `TypeId` matching `fnType` but with its `fnStage` set to `stage`.
///
/// Params:
///   table = Target type table.
///   fnType = Existing `TypeKind.function_` type id.
///   stage = Target `FunctionStage`.
///   zeroParamPolicy = Whether to keep 0-parameter `dual` functions dual-stage.
///
/// Returns: Function `TypeId` carrying `stage`, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable intId = builtinType(table, TypeKind.int_);
/// immutable TypeId[1] parameterTypes = [intId];
/// immutable fnType = makeFunction(table, intId, parameterTypes[], VariadicKind.fixed);
/// immutable ctFn = withFunctionStage(table, fnType, FunctionStage.alwaysComptime);
/// assert(typeOf(table, ctFn).fnStage == FunctionStage.alwaysComptime);
/// ---
TypeId withFunctionStage(ref TypeTable table, TypeId fnType, FunctionStage stage, ZeroParamStage zeroParamPolicy = ZeroParamStage.runtimeDefault) {
	assert(fnType < fp.dynarray.size(table.entries), "valid function type");
	const info = table.entries[fnType];
	assert(info.kind == TypeKind.function_, "expected function type");
	if (info.fnStage == stage) return fnType;
	if (fp.dynarray.size(info.paramStages) > 0)
		return makeParameterizedFunction(table, info.inner, fp.dynarray.slice(info.parameters), fp.dynarray.slice(info.paramStages), fp.dynarray.slice(info.paramNames), info.variadic, stage);
	return makeFunction(table, info.inner, fp.dynarray.slice(info.parameters), info.variadic, stage, zeroParamPolicy);
}

/// Records `[[creek::attribute(...)]]` metadata on record type `recordId` (`CK-Attr`).
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target `TypeKind.record` type id.
///   spec = Validated `AttrSpecInfo` descriptor.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Tag");
/// setTypeAttrSpec(table, rec, AttrSpecInfo(AttrDeclKind.dataMarker, AttrTarget.type_, AttrPolicy.unique));
/// assert(typeOf(table, rec).attrSpec.kind == AttrDeclKind.dataMarker);
/// ---
void setTypeAttrSpec(ref TypeTable table, TypeId recordId, AttrSpecInfo spec) {
	assert(recordId < fp.dynarray.size(table.entries), "valid type id");
	table.entries[recordId].attrSpec = spec;
}

/// Packing policy for `applyRecordLayoutModifiers`.
enum RecordPackMode : ubyte {
	natural, /// Keep natural field alignment.
	packed, /// Apply `std.types.packed` (`Flags.Packed`).
}

/// Applies `packed` and/or explicit minimum byte alignment `alignBytes` to `recordId`, immediately emitting DOIR modifiers into `typesBlock` if `recordId` was already materialized.
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target `TypeKind.record` type id.
///   typesBlock = Detached types block builder receiving late modifiers.
///   strings = Interned string table.
///   packMode = Whether to mark `recordId` packed.
///   alignBytes = Minimum alignment in bytes (`0` to leave unchanged).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// immutable rec = createRecord(table, RecordKind.struct_, "Packed");
/// assert(applyRecordLayoutModifiers(table, rec, root, strings, RecordPackMode.packed, 16));
/// assert(typeOf(table, rec).isPacked);
/// assert(typeOf(table, rec).recordAlignBytes == 16);
/// ---
bool applyRecordLayoutModifiers(ref TypeTable table, TypeId recordId, ref doir.core.builders.BlockBuilder typesBlock, ref doir.core.strings.Strings strings, RecordPackMode packMode, size_t alignBytes) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	immutable wasPacked = table.entries[recordId].isPacked;
	immutable prevAlign = table.entries[recordId].recordAlignBytes;
	if (packMode == RecordPackMode.packed) table.entries[recordId].isPacked = true;
	if (alignBytes > table.entries[recordId].recordAlignBytes)
		table.entries[recordId].recordAlignBytes = alignBytes;
	if (!table.entries[recordId].doirEmitted || fp.string.size(table.entries[recordId].doirName) == 0)
		return true;
	immutable nameId = doir.core.strings.intern(strings, fp.string.slice(table.entries[recordId].doirName));
	immutable typeId = doir.core.strings.intern(strings, "type");
	if (packMode == RecordPackMode.packed && !wasPacked) {
		immutable packedMod = doir.core.strings.intern(strings, "std.types.packed");
		immutable doir.core.strings.StringId[1] arguments = [nameId];
		if (doir.core.builders.pushCall(typesBlock, doir.core.strings.unnamed, typeId, packedMod, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	if (table.entries[recordId].recordAlignBytes > prevAlign)
		return emitRecordAlignmentModifier(table, recordId, table.entries[recordId].recordAlignBytes, nameId, typeId, typesBlock, strings);
	return true;
}

/// Marks record type `recordId` as packed (`[[gnu::packed]]` / `__attribute__((packed))`).
///
/// Params:
///   table = Type table owning `recordId`.
///   recordId = Target `TypeKind.record` type id.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Packed");
/// markRecordPacked(table, rec);
/// assert(typeOf(table, rec).isPacked);
/// ---
void markRecordPacked(ref TypeTable table, TypeId recordId) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	table.entries[recordId].isPacked = true;
}

/// Marks record `recordId` with C++ user-constructor and/or non-trivial ABI traits and optional destructor name (`[[creek::cxx::*]]`).
///
/// Params:
///   table = Target type table.
///   recordId = Target `TypeKind.record` type id.
///   specialKind = C++ special member role (`constructor`, `copyConstructor`, `moveConstructor`, `destructor`, or `none` for explicit `non_trivial`).
///   destructorName = Optional Creek destructor function name when `specialKind == CxxSpecialKind.destructor`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Buf");
/// markRecordCxxSpecial(table, rec, CxxSpecialKind.destructor, "destroy");
/// assert(typeOf(table, rec).hasCxxDestructor);
/// assert(typeOf(table, rec).hasCxxNonTrivial);
/// ---
void markRecordCxxSpecial(ref TypeTable table, TypeId recordId, CxxSpecialKind specialKind, const(char)[] destructorName = "") {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	auto rec = &table.entries[recordId];
	if (specialKind == CxxSpecialKind.constructor) {
		rec.hasCxxUserCtor = true;
	} else if (specialKind == CxxSpecialKind.copyConstructor || specialKind == CxxSpecialKind.moveConstructor) {
		rec.hasCxxUserCtor = true;
		rec.hasCxxNonTrivial = true;
	} else if (specialKind == CxxSpecialKind.destructor) {
		rec.hasCxxDestructor = true;
		rec.hasCxxNonTrivial = true;
		if (destructorName.length > 0 && fp.string.size(rec.cxxDestructorName) == 0) {
			const copy = fp.string.clone(destructorName);
			if (!copy.isNull) rec.cxxDestructorName = cast(fp.string.String) copy.get;
		}
	} else {
		rec.hasCxxUserCtor = true;
		rec.hasCxxNonTrivial = true;
	}
}

/// Marks record `recordId` as carrying `[[creek::cxx::vtable]]`.
///
/// Params:
///   table = Target type table.
///   recordId = Target `TypeKind.record` type id.
///   vtableDoirName = Optional pre-reserved or finalized DOIR `_ZTV` static slot name.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Base");
/// markRecordCxxVtable(table, rec);
/// assert(typeOf(table, rec).hasCxxVtable);
/// ---
void markRecordCxxVtable(ref TypeTable table, TypeId recordId, const(char)[] vtableDoirName = "") {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	auto rec = &table.entries[recordId];
	rec.hasCxxVtable = true;
	if (vtableDoirName.length > 0) {
		fp.string.free(rec.cxxVtableDoirName);
		const copy = fp.string.clone(vtableDoirName);
		if (!copy.isNull) rec.cxxVtableDoirName = cast(fp.string.String) copy.get;
	}
}

/// Records `[[creek::cxx::template]]` specialization provenance on `recordId` for C++ class-template ABI mangling.
///
/// Params:
///   table = Target type table.
///   recordId = Resulting concrete `TypeKind.record` type id.
///   templateName = C++ template stem (e.g. `"Vec"`).
///   ownerNamespace = Owning Creek namespace index of the `comptime type` template function.
///   templateArgs = Concrete template arguments in declaration order.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "");
/// immutable CxxTemplateArg[1] templateArgs = [CxxTemplateArg(CxxTemplateArgKind.type_, builtinType(table, TypeKind.int_))];
/// assert(setRecordCxxTemplate(table, rec, "Vec", 0, templateArgs[]));
/// assert(typeOf(table, rec).hasCxxTemplateProvenance);
/// ---
bool setRecordCxxTemplate(ref TypeTable table, TypeId recordId, const(char)[] templateName, size_t ownerNamespace, const(CxxTemplateArg)[] templateArgs) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	auto rec = &table.entries[recordId];
	fp.string.free(rec.cxxTemplateName);
	fp.dynarray.free(rec.cxxTemplateArgs);
	const copy = fp.string.clone(templateName);
	if (copy.isNull) return false;
	rec.cxxTemplateName = cast(fp.string.String) copy.get;
	foreach (item; templateArgs) {
		if (!fp.dynarray.pushBack(rec.cxxTemplateArgs, item)) return false;
	}
	rec.cxxTemplateOwnerNs = ownerNamespace;
	rec.hasCxxTemplateProvenance = true;
	return true;
}

// bounded: `32`, transitive check whether a record or array type requires `[[creek::cxx::destructor]]` cleanup
/// Returns true if `typeId` carries a `[[creek::cxx::destructor]]` or transitively contains a member field or array element that does.
///
/// Params:
///   table = Canonical C23 type table.
///   typeId = Type id to inspect.
///   depth = Recursion depth counter.
///
/// Returns: True when locals of `typeId` require explicit `defer`/destructor cleanup.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(!recordNeedsDestruction(table, builtinType(table, TypeKind.int_)));
/// ---
bool recordNeedsDestruction(ref const TypeTable table, TypeId typeId, size_t depth = 0) {
	if (typeId == invalidType || typeId >= fp.dynarray.size(table.entries) || depth >= 32) return false;
	const info = &table.entries[typeId];
	if (info.kind == TypeKind.array) return recordNeedsDestruction(table, info.inner, depth + 1);
	if (info.kind != TypeKind.record) return false;
	if (info.hasCxxDestructor) return true;
	foreach (ref field; fp.dynarray.slice(info.fields))
		if (recordNeedsDestruction(table, field.fieldType, depth + 1)) return true;
	return false;
}

/// Allocates a dedicated unshared copy of function type `fnType` so parameter-level ECRS attributes never collide across functions with identical signatures (`CK-Attr`).
///
/// Params:
///   table = Target type table.
///   fnType = Existing `TypeKind.function_` type id.
///
/// Returns: Fresh `TypeKind.function_` `TypeId`, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable intId = builtinType(table, TypeKind.int_);
/// immutable TypeId[1] parameterTypes = [intId];
/// immutable baseFn = makeFunction(table, intId, parameterTypes[], VariadicKind.fixed);
/// immutable cloned = cloneFunctionType(table, baseFn);
/// assert(cloned != invalidType);
/// assert(cloned != baseFn);
/// ---
TypeId cloneFunctionType(ref TypeTable table, TypeId fnType) {
	assert(table.initialized, "type table initialized");
	if (fnType >= fp.dynarray.size(table.entries) || table.entries[fnType].kind != TypeKind.function_)
		return invalidType;
	const source = &table.entries[fnType];
	CType created;
	created.kind = TypeKind.function_;
	created.variadic = source.variadic;
	created.fnStage = source.fnStage;
	created.inner = source.inner;
	created.hasDedicatedParams = true;
	if (!cloneTypeOwnedSlices(*source, created)) return invalidType;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		freeTypeOwnedSlices(created);
		return invalidType;
	}
	return id;
}

/// Allocates a fresh distinct copy of `baseType` lowered via DOIR `std.types.distinct_copy` (`M-Distinct`, `CK-Attr` type transformers).
///
/// Params:
///   table = Target type table.
///   baseType = Underlying canonical `TypeId` to copy.
///
/// Returns: Fresh distinct `TypeId`, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable ptr = makePointer(table, builtinType(table, TypeKind.int_));
/// immutable distinct = makeDistinctCopy(table, ptr);
/// assert(distinct != invalidType);
/// assert(distinct != ptr);
/// assert(typeOf(table, distinct).distinctBase == ptr);
/// ---
TypeId makeDistinctCopy(ref TypeTable table, TypeId baseType) {
	assert(table.initialized, "type table initialized");
	if (baseType >= fp.dynarray.size(table.entries)) return invalidType;
	const source = &table.entries[baseType];
	CType created;
	created.kind = source.kind;
	created.recordKind = source.recordKind;
	created.variadic = source.variadic;
	created.fnStage = source.fnStage;
	created.pointerQuals = source.pointerQuals;
	created.refKind = source.refKind;
	created.recordComplete = source.recordComplete;
	created.isCxxClass = source.isCxxClass;
	created.hasCxxUserCtor = source.hasCxxUserCtor;
	created.hasCxxNonTrivial = source.hasCxxNonTrivial;
	created.hasCxxDestructor = source.hasCxxDestructor;
	created.hasCxxVtable = source.hasCxxVtable;
	created.isEnumTag = source.isEnumTag;
	created.isPacked = source.isPacked;
	created.inner = source.inner;
	created.distinctBase = baseType;
	created.arraySize = source.arraySize;
	created.recordAlignBytes = source.recordAlignBytes;
	created.ownerNamespace = source.ownerNamespace;
	if (!cloneTypeOwnedSlices(*source, created)) return invalidType;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		freeTypeOwnedSlices(created);
		return invalidType;
	}
	return id;
}

/// Allocates a named C/C++ `enum` type sharing `underlyingType`'s DOIR representation while preserving `tagName` and `ownerNamespace` for C++ ABI mangling.
///
/// Params:
///   table = Target type table.
///   underlyingType = Canonical underlying integer `TypeId` (e.g. `int`).
///   tagName = Unqualified enum tag identifier (must be non-empty).
///   ownerNamespace = Owning Creek namespace index (`0` = global root).
///
/// Returns: Fresh enum `TypeId`, or `invalidType` on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable mode = makeNamedEnum(table, builtinType(table, TypeKind.int_), "Mode", 1);
/// assert(mode != invalidType);
/// assert(typeOf(table, mode).isEnumTag);
/// assert(typeOf(table, mode).ownerNamespace == 1);
/// ---
TypeId makeNamedEnum(ref TypeTable table, TypeId underlyingType, const(char)[] tagName, size_t ownerNamespace = 0) {
	assert(table.initialized, "type table initialized");
	assert(tagName.length > 0, "named enum requires non-empty tagName");
	if (underlyingType >= fp.dynarray.size(table.entries)) return invalidType;
	const source = &table.entries[underlyingType];
	CType created;
	created.kind = source.kind;
	created.isEnumTag = true;
	created.doirEmitted = true;
	created.ownerNamespace = ownerNamespace;
	const tagCopy = fp.string.clone(tagName);
	const doirCopy = fp.string.clone(fp.string.slice(source.doirName));
	if (tagCopy.isNull || doirCopy.isNull) {
		if (!tagCopy.isNull) { auto owned = cast(fp.string.String) tagCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return invalidType;
	}
	created.tagName = cast(fp.string.String) tagCopy.get;
	created.doirName = cast(fp.string.String) doirCopy.get;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.string.free(created.tagName);
		fp.string.free(created.doirName);
		return invalidType;
	}
	return id;
}

/// Returns or creates a distinct scoped `enum struct` type backed by `underlyingType`.
/// Unlike plain C `enum`, a scoped `enum struct` rejects implicit conversions to or from integers.
///
/// Params:
///   table = Target type table.
///   underlyingType = Backing integer `TypeId`.
///   tagName = Unqualified enum tag identifier (may be empty for anonymous scoped enums).
///   ownerNamespace = Owning Creek namespace index (`0` = global root).
///
/// Returns: New distinct scoped enum `TypeId`, or `invalidType` on allocation refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable mode = makeScopedEnum(table, builtinType(table, TypeKind.uchar), "Mode", 0);
/// assert(mode != invalidType);
/// assert(typeOf(table, mode).isScopedEnum);
/// ---
TypeId makeScopedEnum(ref TypeTable table, TypeId underlyingType, const(char)[] tagName, size_t ownerNamespace = 0) {
	assert(table.initialized, "type table initialized");
	if (underlyingType >= fp.dynarray.size(table.entries)) return invalidType;
	const source = &table.entries[underlyingType];
	CType created;
	created.kind = source.kind;
	created.isEnumTag = tagName.length > 0;
	created.isScopedEnum = true;
	created.doirEmitted = true;
	created.ownerNamespace = ownerNamespace;
	const doirCopy = fp.string.clone(fp.string.slice(source.doirName));
	if (doirCopy.isNull) return invalidType;
	created.doirName = cast(fp.string.String) doirCopy.get;
	if (tagName.length > 0) {
		const tagCopy = fp.string.clone(tagName);
		if (tagCopy.isNull) {
			fp.string.free(created.doirName);
			return invalidType;
		}
		created.tagName = cast(fp.string.String) tagCopy.get;
	}
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.string.free(created.tagName);
		fp.string.free(created.doirName);
		return invalidType;
	}
	return id;
}

/// Scoping classification for `markEnumTag` (`enum` vs `enum struct`).
enum EnumScopeKind : ubyte {
	unscoped = 0, /// Plain C23 `enum`.
	scoped = 1, /// Creek scoped `enum struct`.
}

/// Returns true when `id` is a Creek scoped `enum struct` type.
package bool isScopedEnum(ref const TypeTable table, TypeId id) {
	return id != invalidType && id < fp.dynarray.size(table.entries) && table.entries[id].isScopedEnum;
}

/// Attaches `enum` tag metadata (`isEnumTag`, `tagName`, `ownerNamespace`) to an existing distinct enum type entry.
///
/// Params:
///   table = Target type table.
///   enumType = Existing `TypeId` (such as from `makeDistinctCopy`) to annotate.
///   tagName = Unqualified enum tag identifier.
///   ownerNamespace = Owning Creek namespace index (`0` = global root).
///   scopeKind = Whether this enum is unscoped (`enum`) or scoped (`enum struct`).
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable dist = makeDistinctCopy(table, builtinType(table, TypeKind.int_));
/// markEnumTag(table, dist, "Color", 0);
/// assert(typeOf(table, dist).isEnumTag);
/// ---
void markEnumTag(ref TypeTable table, TypeId enumType, const(char)[] tagName, size_t ownerNamespace, EnumScopeKind scopeKind = EnumScopeKind.unscoped) {
	assert(table.initialized, "type table initialized");
	if (enumType >= fp.dynarray.size(table.entries)) return;
	if (scopeKind == EnumScopeKind.scoped) table.entries[enumType].isScopedEnum = true;
	if (tagName.length == 0) return;
	const tagCopy = fp.string.clone(tagName);
	if (tagCopy.isNull) return;
	fp.string.free(table.entries[enumType].tagName);
	table.entries[enumType].tagName = cast(fp.string.String) tagCopy.get;
	table.entries[enumType].isEnumTag = true;
	table.entries[enumType].ownerNamespace = ownerNamespace;
}

private bool cloneTypeOwnedSlices(ref const CType source, ref CType target) {
	if (fp.string.size(source.tagName) > 0) {
		const tagCopy = fp.string.clone(fp.string.slice(source.tagName));
		if (tagCopy.isNull) return false;
		target.tagName = cast(fp.string.String) tagCopy.get;
	}
	foreach (ref field; fp.dynarray.slice(source.fields)) {
		FieldEntry fieldCopy;
		fieldCopy.fieldType = field.fieldType;
		fieldCopy.backingFieldIndex = field.backingFieldIndex;
		fieldCopy.alignBytes = field.alignBytes;
		fieldCopy.bitOffset = field.bitOffset;
		fieldCopy.bitWidth = field.bitWidth;
		fieldCopy.mutability = field.mutability;
		fieldCopy.isBackingStorage = field.isBackingStorage;
		fieldCopy.erasedPointer = field.erasedPointer;
		fieldCopy.isUsing = field.isUsing;
		fieldCopy.isVolatile = field.isVolatile;
		fieldCopy.isAtomic = field.isAtomic;
		if (fp.string.size(field.name) > 0) {
			const nameCopy = fp.string.clone(fp.string.slice(field.name));
			if (nameCopy.isNull) { freeTypeOwnedSlices(target); return false; }
			fieldCopy.name = cast(fp.string.String) nameCopy.get;
		}
		if (!fp.dynarray.pushBack(target.fields, fieldCopy)) {
			fp.string.free(fieldCopy.name);
			freeTypeOwnedSlices(target);
			return false;
		}
	}
	foreach (paramType; fp.dynarray.slice(source.parameters))
		if (!fp.dynarray.pushBack(target.parameters, paramType)) { freeTypeOwnedSlices(target); return false; }
	foreach (stage; fp.dynarray.slice(source.paramStages))
		if (!fp.dynarray.pushBack(target.paramStages, stage)) { freeTypeOwnedSlices(target); return false; }
	foreach (ref pName; fp.dynarray.slice(source.paramNames)) {
		const copy = fp.string.clone(fp.string.slice(pName));
		if (copy.isNull || !fp.dynarray.pushBack(target.paramNames, cast(fp.string.String) copy.get)) {
			if (!copy.isNull) { auto owned = cast(fp.string.String) copy.get; fp.string.free(owned); }
			freeTypeOwnedSlices(target);
			return false;
		}
	}
	return true;
}

private void freeTypeOwnedSlices(ref CType entry) {
	fp.string.free(entry.tagName);
	fp.string.free(entry.doirName);
	foreach (ref field; fp.dynarray.slice(entry.fields)) fp.string.free(field.name);
	fp.dynarray.free(entry.fields);
	fp.dynarray.free(entry.parameters);
	fp.dynarray.free(entry.paramStages);
	foreach (ref pName; fp.dynarray.slice(entry.paramNames)) fp.string.free(pName);
	fp.dynarray.free(entry.paramNames);
}

/// Interns or returns the canonical `comptime char[]` string-slice type (`CK-Comptime`).
///
/// Params:
///   table = Target type table.
///
/// Returns: Canonical `TypeId` of `TypeKind.comptimeString`, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable strId = makeComptimeString(table);
/// assert(typeOf(table, strId).kind == TypeKind.comptimeString);
/// assert(makeComptimeString(table) == strId);
/// ---
TypeId makeComptimeString(ref TypeTable table) {
	assert(table.initialized, "type table initialized");
	foreach (index, ref existing; fp.dynarray.slice(table.entries)) {
		if (existing.kind == TypeKind.comptimeString && existing.distinctBase == invalidType)
			return cast(TypeId) index;
	}
	CType created;
	created.kind = TypeKind.comptimeString;
	created.doirEmitted = true;
	const doirCopy = fp.string.clone("std.byte_pointer");
	if (doirCopy.isNull) return invalidType;
	created.doirName = cast(fp.string.String) doirCopy.get;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.string.free(created.doirName);
		return invalidType;
	}
	return id;
}

/// Returns true if function type `fnType` has at least one `comptime char[]` (`TypeKind.comptimeString`) parameter.
///
/// Params:
///   table = Type table.
///   fnType = Function `TypeId`.
///
/// Returns: True when any parameter has `TypeKind.comptimeString`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable intId = builtinType(table, TypeKind.int_);
/// immutable fnId = makeFunction(table, intId, null, VariadicKind.fixed);
/// assert(!hasComptimeStringParam(table, fnId));
/// ---
bool hasComptimeStringParam(ref const TypeTable table, TypeId fnType) {
	if (fnType == invalidType || fnType >= fp.dynarray.size(table.entries)) return false;
	const entry = &table.entries[fnType];
	if (entry.kind != TypeKind.function_) return false;
	foreach (paramType; fp.dynarray.slice(entry.parameters)) {
		if (paramType < fp.dynarray.size(table.entries) && table.entries[paramType].kind == TypeKind.comptimeString)
			return true;
	}
	return false;
}

/// Returns true when function type `fnType` has a `deducedType` parameter that only appears nested inside compound parameter types (e.g. `auto *p` returning `void`/`int`) and cannot be deduced directly by DOIR `D-Deduce`.
///
/// Params:
///   table = Session type table.
///   fnType = Function `TypeId`.
///
/// Returns: True when CST specialization is required to bind every deduced type parameter.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(!hasUnboundDeducedTypeParam(table, builtinType(table, TypeKind.int_)));
/// ---
bool hasUnboundDeducedTypeParam(ref const TypeTable table, TypeId fnType) {
	if (fnType == invalidType || fnType >= fp.dynarray.size(table.entries)) return false;
	const info = &table.entries[fnType];
	if (info.kind != TypeKind.function_) return false;
	immutable count = fp.dynarray.size(info.parameters);
	foreach (index; 0 .. count) {
		if (index >= fp.dynarray.size(info.paramStages) || info.paramStages[index] != ParamStage.deducedType) continue;
		const tpName = index < fp.dynarray.size(info.paramNames) ? fp.string.slice(info.paramNames[index]) : "";
		if (tpName.length == 0) continue;
		bool boundBare = info.inner != invalidType && info.inner < fp.dynarray.size(table.entries)
			&& table.entries[info.inner].kind == TypeKind.typeParam
			&& fp.string.slice(table.entries[info.inner].tagName) == tpName;
		foreach (rtIdx; 0 .. count) {
			if (boundBare) break;
			if (rtIdx < fp.dynarray.size(info.paramStages) && info.paramStages[rtIdx] != ParamStage.runtime_) continue;
			immutable pt = info.parameters[rtIdx];
			if (pt != invalidType && pt < fp.dynarray.size(table.entries)
				&& table.entries[pt].kind == TypeKind.typeParam
				&& fp.string.slice(table.entries[pt].tagName) == tpName)
				boundBare = true;
		}
		if (!boundBare) return true;
	}
	return false;
}

// bounded: `64`, checking whether a type requires CST-level template specialization (`typeCtorPattern` or parameterized slice/array)
/// Returns true when `id` contains a generic `typeCtorPattern` or parameterized slice/array requiring CST specialization.
package bool hasTemplatePatternType(ref const TypeTable table, TypeId id, size_t depth = 0) {
	if (depth >= 64 || id == invalidType || id >= fp.dynarray.size(table.entries)) return false;
	const entry = &table.entries[id];
	if (entry.kind == TypeKind.typeCtorPattern) return true;
	if ((entry.kind == TypeKind.slice || entry.kind == TypeKind.array || entry.kind == TypeKind.vector_) && containsTypeParam(table, entry.inner, depth + 1))
		return true;
	if (entry.kind == TypeKind.pointer)
		return hasTemplatePatternType(table, entry.inner, depth + 1);
	if (entry.kind == TypeKind.function_) {
		if (hasTemplatePatternType(table, entry.inner, depth + 1)) return true;
		foreach (paramType; fp.dynarray.slice(entry.parameters))
			if (hasTemplatePatternType(table, paramType, depth + 1)) return true;
	}
	return false;
}

/// Returns a function `TypeId` identical to `fnType` except with return type `newReturnType`.
///
/// Params:
///   table = Target type table.
///   fnType = Source function `TypeId`.
///   newReturnType = Replacement return `TypeId`.
///
/// Returns: Updated function `TypeId`, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable intId = builtinType(table, TypeKind.int_);
/// immutable dblId = builtinType(table, TypeKind.double_);
/// immutable fnId = makeFunction(table, intId, null, VariadicKind.fixed);
/// immutable updated = withReturnType(table, fnId, dblId);
/// assert(typeOf(table, updated).inner == dblId);
/// ---
TypeId withReturnType(ref TypeTable table, TypeId fnType, TypeId newReturnType) {
	if (fnType == invalidType || fnType >= fp.dynarray.size(table.entries) || newReturnType == invalidType)
		return invalidType;
	const source = &table.entries[fnType];
	if (source.kind != TypeKind.function_) return invalidType;
	if (source.inner == newReturnType) return fnType;
	if (isParameterizedFunction(table, fnType)) {
		fp.dynarray.DynamicArray!TypeId paramsCopy;
		scope(exit) fp.dynarray.free(paramsCopy);
		foreach (paramType; fp.dynarray.slice(source.parameters))
			if (!fp.dynarray.pushBack(paramsCopy, paramType)) return invalidType;
		fp.dynarray.DynamicArray!ParamStage stagesCopy;
		scope(exit) fp.dynarray.free(stagesCopy);
		foreach (stage; fp.dynarray.slice(source.paramStages))
			if (!fp.dynarray.pushBack(stagesCopy, stage)) return invalidType;
		fp.dynarray.DynamicArray!(fp.string.String) namesCopy;
		scope(exit) {
			foreach (ref paramName; fp.dynarray.slice(namesCopy)) fp.string.free(paramName);
			fp.dynarray.free(namesCopy);
		}
		foreach (ref paramName; fp.dynarray.slice(source.paramNames)) {
			const copied = fp.string.clone(fp.string.slice(paramName));
			if (copied.isNull || !fp.dynarray.pushBack(namesCopy, cast(fp.string.String) copied.get)) {
				if (!copied.isNull) { auto owned = cast(fp.string.String) copied.get; fp.string.free(owned); }
				return invalidType;
			}
		}
		return makeParameterizedFunction(table, newReturnType, fp.dynarray.slice(paramsCopy), fp.dynarray.slice(stagesCopy), fp.dynarray.slice(namesCopy), source.variadic, source.fnStage);
	}
	fp.dynarray.DynamicArray!TypeId paramsCopy;
	scope(exit) fp.dynarray.free(paramsCopy);
	foreach (paramType; fp.dynarray.slice(source.parameters))
		if (!fp.dynarray.pushBack(paramsCopy, paramType)) return invalidType;
	immutable rebuilt = makeFunction(table, newReturnType, fp.dynarray.slice(paramsCopy), source.variadic);
	immutable keepDual = source.fnStage == FunctionStage.dual && fp.dynarray.size(source.parameters) == 0;
	immutable zPolicy = keepDual ? ZeroParamStage.preserveDual : ZeroParamStage.runtimeDefault;
	return rebuilt != invalidType ? withFunctionStage(table, rebuilt, source.fnStage, zPolicy) : invalidType;
}

/// Interns a named comptime type parameter placeholder (`T`) for use inside a parameterized Creek function.
///
/// Params:
///   table = Target type table.
///   paramName = Parameter identifier (e.g. `"T"`).
///
/// Returns: Fresh `TypeId` of `TypeKind.typeParam`, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable tp = makeTypeParam(table, "T");
/// assert(typeOf(table, tp).kind == TypeKind.typeParam);
/// ---
TypeId makeTypeParam(ref TypeTable table, const(char)[] paramName) {
	assert(table.initialized, "type table initialized");
	assert(paramName.length > 0, "type parameter name non-empty");
	CType created;
	created.kind = TypeKind.typeParam;
	created.doirEmitted = true;
	const tagCopy = fp.string.clone(paramName);
	const doirCopy = fp.string.clone(paramName);
	if (tagCopy.isNull || doirCopy.isNull) {
		if (!tagCopy.isNull) { auto owned = cast(fp.string.String) tagCopy.get; fp.string.free(owned); }
		if (!doirCopy.isNull) { auto owned = cast(fp.string.String) doirCopy.get; fp.string.free(owned); }
		return invalidType;
	}
	created.tagName = cast(fp.string.String) tagCopy.get;
	created.doirName = cast(fp.string.String) doirCopy.get;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.string.free(created.tagName);
		fp.string.free(created.doirName);
		return invalidType;
	}
	return id;
}

/// Creates a parameterized Creek function type carrying `comptime` and/or `auto type` parameters (`C-Specialize`, `D-Deduce`).
///
/// Params:
///   table = Target type table.
///   returnType = Return `TypeId` (may reference `typeParam`).
///   parameters = Parameter `TypeId` slice.
///   stages = Parallel `ParamStage` slice for each parameter.
///   names = Parallel parameter identifier slice.
///   variadic = Fixed or variadic calling convention.
///   stage = Function evaluation stage (`dual` or `alwaysComptime`).
///
/// Returns: Fresh `TypeId` for the parameterized function type, or `invalidType` on refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable tp = makeTypeParam(table, "T");
/// immutable TypeId[2] paramTypes = [builtinType(table, TypeKind.type_), tp];
/// immutable ParamStage[2] stages = [ParamStage.comptime_, ParamStage.runtime_];
/// fp.string.String[2] names;
/// scope(exit) { fp.string.free(names[0]); fp.string.free(names[1]); }
/// assert(fp.string.concatenate(names[0], "T"));
/// assert(fp.string.concatenate(names[1], "x"));
/// immutable fnType = makeParameterizedFunction(table, tp, paramTypes[], stages[], names[], VariadicKind.fixed, FunctionStage.dual);
/// assert(isParameterizedFunction(table, fnType));
/// ---
TypeId makeParameterizedFunction(ref TypeTable table, TypeId returnType, const(TypeId)[] parameters, const(ParamStage)[] stages, const(fp.string.String)[] names, VariadicKind variadic, FunctionStage stage) {
	assert(table.initialized, "type table initialized");
	assert(parameters.length == stages.length, "param stages match param count");
	CType created;
	created.kind = TypeKind.function_;
	created.inner = returnType;
	created.variadic = variadic;
	created.fnStage = stage;
	foreach (index; 0 .. parameters.length) {
		if (!fp.dynarray.pushBack(created.parameters, parameters[index])
			|| !fp.dynarray.pushBack(created.paramStages, stages[index])) {
			freeFunctionArrays(created);
			return invalidType;
		}
		fp.string.String nameCopy;
		if (index < names.length && fp.string.size(names[index]) > 0) {
			const cloned = fp.string.clone(fp.string.slice(names[index]));
			if (cloned.isNull) { freeFunctionArrays(created); return invalidType; }
			nameCopy = cast(fp.string.String) cloned.get;
		}
		if (!fp.dynarray.pushBack(created.paramNames, nameCopy)) {
			fp.string.free(nameCopy);
			freeFunctionArrays(created);
			return invalidType;
		}
	}
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		freeFunctionArrays(created);
		return invalidType;
	}
	return id;
}

/// Returns true when `fnType` carries at least one `comptime` or `deducedType` parameter.
///
/// Params:
///   table = Type table.
///   fnType = Function `TypeId`.
///
/// Returns: True if parameterized.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(!isParameterizedFunction(table, builtinType(table, TypeKind.int_)));
/// ---
bool isParameterizedFunction(ref const TypeTable table, TypeId fnType) {
	if (fnType >= fp.dynarray.size(table.entries)) return false;
	const entry = &table.entries[fnType];
	if (entry.kind != TypeKind.function_) return false;
	foreach (stage; fp.dynarray.slice(entry.paramStages))
		if (stage != ParamStage.runtime_) return true;
	return false;
}

/// Returns true when `fnType` has at least one runtime parameter.
///
/// Params:
///   table = Type table.
///   fnType = Function `TypeId`.
///
/// Returns: True when at least one parameter is passed at runtime.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable intId = builtinType(table, TypeKind.int_);
/// immutable TypeId[0] noParams;
/// immutable zeroFn = makeFunction(table, intId, noParams[], VariadicKind.fixed);
/// assert(!hasRuntimeParameters(table, zeroFn));
/// ---
bool hasRuntimeParameters(ref const TypeTable table, TypeId fnType) {
	if (fnType >= fp.dynarray.size(table.entries)) return false;
	const entry = &table.entries[fnType];
	if (entry.kind != TypeKind.function_) return false;
	const stages = fp.dynarray.slice(entry.paramStages);
	if (stages.length == 0) return fp.dynarray.size(entry.parameters) > 0;
	foreach (stage; stages)
		if (stage == ParamStage.runtime_) return true;
	return false;
}

// bounded: `64`, checking whether a composite type references any `TypeKind.typeParam`
/// Returns true if `id` is a `typeParam` or a composite type containing a `typeParam`.
///
/// Params:
///   table = Type table.
///   id = Canonical type id.
///   depth = Recursion depth counter.
///
/// Returns: True if `id` depends on a type parameter.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable tp = makeTypeParam(table, "T");
/// assert(containsTypeParam(table, makePointer(table, tp)));
/// assert(!containsTypeParam(table, builtinType(table, TypeKind.int_)));
/// ---
bool containsTypeParam(ref const TypeTable table, TypeId id, size_t depth = 0) {
	if (depth >= 64 || id >= fp.dynarray.size(table.entries)) return false;
	const entry = &table.entries[id];
	if (entry.kind == TypeKind.typeParam || entry.kind == TypeKind.typeCtorPattern) return true;
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.array || entry.kind == TypeKind.slice || entry.kind == TypeKind.vector_)
		return containsTypeParam(table, entry.inner, depth + 1);
	if (entry.kind == TypeKind.function_) {
		if (containsTypeParam(table, entry.inner, depth + 1)) return true;
		foreach (paramType; fp.dynarray.slice(entry.parameters))
			if (containsTypeParam(table, paramType, depth + 1)) return true;
	}
	return false;
}

// bounded: `64`, substituting concrete `TypeId`s for `TypeKind.typeParam` placeholders
/// Substitutes any `typeParam` matching `paramNames` inside `id` with its corresponding concrete `TypeId` from `replacements`.
///
/// Params:
///   table = Type table.
///   id = Potentially parameterized `TypeId`.
///   paramNames = Type parameter names to replace.
///   replacements = Concrete replacement `TypeId`s parallel to `paramNames`.
///   depth = Recursion depth counter.
///
/// Returns: Concrete substituted `TypeId`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable tp = makeTypeParam(table, "T");
/// immutable intId = builtinType(table, TypeKind.int_);
/// const(char)[][1] names = ["T"];
/// immutable TypeId[1] repl = [intId];
/// assert(substituteTypeParam(table, makePointer(table, tp), names[], repl[]) == makePointer(table, intId));
/// ---
TypeId substituteTypeParam(ref TypeTable table, TypeId id, const(char[])[] paramNames, const(TypeId)[] replacements, size_t depth = 0) {
	if (depth >= 64 || id >= fp.dynarray.size(table.entries)) return id;
	immutable kind = table.entries[id].kind;
	if (kind == TypeKind.typeParam) {
		const name = fp.string.slice(table.entries[id].tagName);
		foreach (index; 0 .. paramNames.length)
			if (index < replacements.length && paramNames[index] == name && replacements[index] != invalidType)
				return replacements[index];
		return id;
	}
	if (kind == TypeKind.pointer) {
		immutable inner = substituteTypeParam(table, table.entries[id].inner, paramNames, replacements, depth + 1);
		return inner == table.entries[id].inner ? id : makePointer(table, inner, table.entries[id].pointerQuals);
	}
	if (kind == TypeKind.array) {
		immutable inner = substituteTypeParam(table, table.entries[id].inner, paramNames, replacements, depth + 1);
		return inner == table.entries[id].inner ? id : makeArray(table, inner, table.entries[id].arraySize);
	}
	if (kind == TypeKind.slice) {
		immutable inner = substituteTypeParam(table, table.entries[id].inner, paramNames, replacements, depth + 1);
		immutable elemMut = table.entries[id].arrayConstElements ? ArrayElementMutability.constant_ : ArrayElementMutability.mutable_;
		return inner == table.entries[id].inner ? id : makeSlice(table, inner, elemMut);
	}
	if (kind == TypeKind.vector_) {
		immutable inner = substituteTypeParam(table, table.entries[id].inner, paramNames, replacements, depth + 1);
		return inner == table.entries[id].inner ? id : makeVector(table, inner, table.entries[id].arraySize);
	}
	return id;
}

/// Interns a `TypeKind.typeCtorPattern` matching calls to `templateNode` with pattern arguments (`Option(auto)`, `Result(auto, int)`).
package TypeId makeTypeCtorPattern(ref TypeTable table, ecrs.registry.EntityId templateNode, const(char)[] ctorName, const(TypeId)[] argTypes, const(long)[] argVals, const(bool)[] argIsType) {
	assert(table.initialized, "type table initialized");
	foreach (index, ref entry; fp.dynarray.slice(table.entries)) {
		if (entry.kind == TypeKind.typeCtorPattern && entry.typeCtorTemplate == templateNode
			&& fp.dynarray.slice(entry.typeCtorArgTypes) == argTypes
			&& fp.dynarray.slice(entry.typeCtorArgVals) == argVals
			&& fp.dynarray.slice(entry.typeCtorArgIsType) == argIsType)
			return cast(TypeId) index;
	}
	CType created;
	created.kind = TypeKind.typeCtorPattern;
	created.typeCtorTemplate = templateNode;
	const copy = fp.string.clone(ctorName);
	if (copy.isNull) return invalidType;
	created.tagName = cast(fp.string.String) copy.get;
	foreach (argType; argTypes)
		if (!fp.dynarray.pushBack(created.typeCtorArgTypes, argType)) { fp.string.free(created.tagName); fp.dynarray.free(created.typeCtorArgTypes); return invalidType; }
	foreach (argVal; argVals)
		if (!fp.dynarray.pushBack(created.typeCtorArgVals, argVal)) { fp.string.free(created.tagName); fp.dynarray.free(created.typeCtorArgTypes); fp.dynarray.free(created.typeCtorArgVals); return invalidType; }
	foreach (flag; argIsType)
		if (!fp.dynarray.pushBack(created.typeCtorArgIsType, flag)) { fp.string.free(created.tagName); fp.dynarray.free(created.typeCtorArgTypes); fp.dynarray.free(created.typeCtorArgVals); fp.dynarray.free(created.typeCtorArgIsType); return invalidType; }
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) {
		fp.string.free(created.tagName);
		fp.dynarray.free(created.typeCtorArgTypes);
		fp.dynarray.free(created.typeCtorArgVals);
		fp.dynarray.free(created.typeCtorArgIsType);
		return invalidType;
	}
	return id;
}

/// Records the originating `constexpr type` constructor and concrete argument tuple on an instantiated type `targetId`.
package void setTypeCtorOrigin(ref TypeTable table, TypeId targetId, ecrs.registry.EntityId templateNode, const(TypeId)[] argTypes, const(long)[] argVals, const(bool)[] argIsType) {
	if (targetId >= fp.dynarray.size(table.entries)) return;
	auto entry = &table.entries[targetId];
	if (entry.typeCtorTemplate != ecrs.registry.invalidEntity) return;
	entry.typeCtorTemplate = templateNode;
	foreach (argType; argTypes)
		cast(void) fp.dynarray.pushBack(entry.typeCtorArgTypes, argType);
	foreach (argVal; argVals)
		cast(void) fp.dynarray.pushBack(entry.typeCtorArgVals, argVal);
	foreach (flag; argIsType)
		cast(void) fp.dynarray.pushBack(entry.typeCtorArgIsType, flag);
}


// --- C23 classification, promotion, and DOIR emission ------------------------

// bounded: `64`, checking incomplete or self-recursive value types across arrays
/// Returns true if `id` is an incomplete or non-object value type (`void`, function, incomplete record, or array of an incomplete element) that cannot appear by value as a struct/union field or `enum union` payload.
///
/// Params:
///   table = Canonical type table.
///   id = Type to inspect.
///   depth = Recursion depth guard.
///
/// Returns: True when `id` has no complete finite object layout.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable rec = createRecord(table, RecordKind.struct_, "Node");
/// assert(isIncompleteValueType(table, rec));
/// assert(!isIncompleteValueType(table, makePointer(table, rec)));
/// markRecordComplete(table, rec);
/// assert(!isIncompleteValueType(table, rec));
/// ---
bool isIncompleteValueType(ref const TypeTable table, TypeId id, size_t depth = 0) {
	if (depth >= 64 || id >= fp.dynarray.size(table.entries)) return true;
	const entry = &table.entries[id];
	if (entry.kind == TypeKind.void_ || entry.kind == TypeKind.function_) return true;
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.slice || entry.kind == TypeKind.typeParam) return false;
	if (entry.kind == TypeKind.record) return !entry.recordComplete;
	if (entry.kind == TypeKind.array)
		return entry.arraySize == 0 || isIncompleteValueType(table, entry.inner, depth + 1);
	return false;
}

/// Returns true if `kind` is a C23 integer type (`bool` through `unsigned long long`).
///
/// Params:
///   kind = Type kind to classify.
///
/// Returns: True for integer types.
///
/// Examples:
/// ---
/// assert(isIntegerKind(TypeKind.int_));
/// assert(!isIntegerKind(TypeKind.double_));
/// ---
bool isIntegerKind(TypeKind kind) @safe {
	return (kind >= TypeKind.bool_ && kind <= TypeKind.uint128) || kind == TypeKind.bitInt_;
}

/// Returns true if `kind` is a signed C23 integer type.
///
/// Params:
///   kind = Type kind to classify.
///
/// Returns: True for signed integer types.
///
/// Examples:
/// ---
/// assert(isSignedKind(TypeKind.int_));
/// assert(!isSignedKind(TypeKind.uint_));
/// ---
bool isSignedKind(TypeKind kind) @safe {
	return kind == TypeKind.char_ || kind == TypeKind.schar || kind == TypeKind.short_
		|| kind == TypeKind.int_ || kind == TypeKind.long_ || kind == TypeKind.llong
		|| kind == TypeKind.int128;
}

/// Returns true if `kind` is an IEEE-754 or x87 extended floating-point type.
///
/// Params:
///   kind = Type kind to classify.
///
/// Returns: True for `float_`, `double_`, or `ldouble`.
///
/// Examples:
/// ---
/// assert(isFloatKind(TypeKind.float_));
/// assert(isFloatKind(TypeKind.ldouble));
/// assert(!isFloatKind(TypeKind.int_));
/// ---
bool isFloatKind(TypeKind kind) @safe {
	return kind == TypeKind.float16_ || kind == TypeKind.float_ || kind == TypeKind.double_ || kind == TypeKind.ldouble;
}

/// Returns true if `kind` is a C23 `_Complex` floating-point type.
///
/// Params:
///   kind = Type kind to classify.
///
/// Returns: True for `complexFloat`, `complexDouble`, or `complexLdouble`.
///
/// Examples:
/// ---
/// assert(isComplexKind(TypeKind.complexDouble));
/// assert(!isComplexKind(TypeKind.double_));
/// ---
bool isComplexKind(TypeKind kind) @safe {
	return kind == TypeKind.complexFloat || kind == TypeKind.complexDouble || kind == TypeKind.complexLdouble;
}

/// Returns the underlying real floating-point `TypeId` of a `_Complex` type.
///
/// Params:
///   table = Initialized type table.
///   complexId = Complex `TypeId`.
///
/// Returns: Real element `TypeId` (`float_`, `double_`, or `ldouble`).
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(complexElementType(table, builtinType(table, TypeKind.complexDouble)) == builtinType(table, TypeKind.double_));
/// ---
TypeId complexElementType(ref const TypeTable table, TypeId complexId) {
	immutable kind = typeOf(table, complexId).kind;
	if (kind == TypeKind.complexFloat) return builtinType(table, TypeKind.float_);
	if (kind == TypeKind.complexLdouble) return builtinType(table, TypeKind.ldouble);
	return builtinType(table, TypeKind.double_);
}

/// Returns the bit width of a scalar `TypeKind` under the given `TargetDataModel` (`machine.c_abi`).
///
/// Params:
///   kind = Scalar `TypeKind`.
///   model = Target C data model (`lp64`, `ilp32`, or `lp64DoubleLdouble`).
///
/// Returns: Bit width under `model`, or `0` for non-scalar kinds.
///
/// Examples:
/// ---
/// assert(scalarBitsForModel(TypeKind.long_, TargetDataModel.lp64) == 64);
/// assert(scalarBitsForModel(TypeKind.long_, TargetDataModel.ilp32) == 32);
/// assert(scalarBitsForModel(TypeKind.ldouble, TargetDataModel.lp64DoubleLdouble) == 64);
/// ---
uint scalarBitsForModel(TypeKind kind, TargetDataModel model) @safe {
	if (model == TargetDataModel.ilp32) {
		if (kind == TypeKind.long_ || kind == TypeKind.ulong_ || kind == TypeKind.pointer || kind == TypeKind.nullptrT) return 32;
		if (kind == TypeKind.ldouble) return 64;
		if (kind == TypeKind.complexLdouble) return 128;
	} else if (model == TargetDataModel.lp64DoubleLdouble) {
		if (kind == TypeKind.ldouble) return 64;
		if (kind == TypeKind.complexLdouble) return 128;
	}
	return scalarBits(kind);
}

/// Returns the LP64 bit width of scalar `kind` (or `64` for pointers, `0` for `void` or aggregates).
///
/// Params:
///   kind = Type kind to inspect.
///
/// Returns: Bit width under LP64 Linux x86-64.
///
/// Examples:
/// ---
/// assert(scalarBits(TypeKind.int_) == 32);
/// assert(scalarBits(TypeKind.long_) == 64);
/// ---
uint scalarBits(TypeKind kind) @safe {
	final switch (kind) {
		case TypeKind.void_, TypeKind.array, TypeKind.slice, TypeKind.vector_, TypeKind.record, TypeKind.function_, TypeKind.vaList, TypeKind.type_, TypeKind.typeParam, TypeKind.typeCtorPattern, TypeKind.doirType, TypeKind.comptimeString, TypeKind.bitInt_:
			return 0;
		case TypeKind.bool_, TypeKind.char_, TypeKind.schar, TypeKind.uchar:
			return 8;
		case TypeKind.short_, TypeKind.ushort_, TypeKind.float16_:
			return 16;
		case TypeKind.int_, TypeKind.uint_, TypeKind.float_:
			return 32;
		case TypeKind.long_, TypeKind.ulong_, TypeKind.llong, TypeKind.ullong, TypeKind.double_, TypeKind.pointer, TypeKind.nullptrT, TypeKind.complexFloat:
			return 64;
		case TypeKind.int128, TypeKind.uint128, TypeKind.ldouble, TypeKind.complexDouble:
			return 128;
		case TypeKind.complexLdouble:
			return 256;
	}
}

/// Applies C23 §6.3.1.1 integer promotion (`bool`, `char`, `short` promote to `int`).
///
/// Params:
///   table = Initialized type table.
///   id = Input type id.
///
/// Returns: Promoted `TypeId`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(integerPromote(table, builtinType(table, TypeKind.short_)) == builtinType(table, TypeKind.int_));
/// ---
TypeId integerPromote(ref const TypeTable table, TypeId id) {
	immutable kind = typeOf(table, id).kind;
	if (kind >= TypeKind.bool_ && kind <= TypeKind.ushort_)
		return builtinType(table, TypeKind.int_);
	return id;
}

/// Computes the C23 §6.3.1.8 usual arithmetic conversion type of `left` and `right`.
///
/// Params:
///   table = Initialized type table.
///   left = Left operand `TypeId`.
///   right = Right operand `TypeId`.
///
/// Returns: Unified arithmetic `TypeId`.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable intId = builtinType(table, TypeKind.int_);
/// immutable ulId = builtinType(table, TypeKind.ulong_);
/// assert(usualArithmeticType(table, intId, ulId) == ulId);
/// ---
TypeId usualArithmeticType(ref const TypeTable table, TypeId left, TypeId right) {
	immutable leftKind = typeOf(table, left).kind;
	immutable rightKind = typeOf(table, right).kind;
	if (isComplexKind(leftKind) || isComplexKind(rightKind)) {
		if (leftKind == TypeKind.complexLdouble || rightKind == TypeKind.complexLdouble || leftKind == TypeKind.ldouble || rightKind == TypeKind.ldouble)
			return builtinType(table, TypeKind.complexLdouble);
		if (leftKind == TypeKind.complexDouble || rightKind == TypeKind.complexDouble || leftKind == TypeKind.double_ || rightKind == TypeKind.double_)
			return builtinType(table, TypeKind.complexDouble);
		return builtinType(table, TypeKind.complexFloat);
	}
	if (leftKind == TypeKind.ldouble || rightKind == TypeKind.ldouble)
		return builtinType(table, TypeKind.ldouble);
	if (leftKind == TypeKind.double_ || rightKind == TypeKind.double_)
		return builtinType(table, TypeKind.double_);
	if (leftKind == TypeKind.float_ || rightKind == TypeKind.float_)
		return builtinType(table, TypeKind.float_);
	if (leftKind == TypeKind.float16_ || rightKind == TypeKind.float16_)
		return builtinType(table, TypeKind.float16_);

	immutable promotedLeft = integerPromote(table, left);
	immutable promotedRight = integerPromote(table, right);
	if (promotedLeft == promotedRight) return promotedLeft;
	immutable pLeftKind = typeOf(table, promotedLeft).kind;
	immutable pRightKind = typeOf(table, promotedRight).kind;
	if (pLeftKind == TypeKind.bitInt_ || pRightKind == TypeKind.bitInt_)
		return usualBitIntArithmeticType(table, promotedLeft, promotedRight);
	immutable leftRank = integerRank(pLeftKind);
	immutable rightRank = integerRank(pRightKind);
	immutable leftSigned = isSignedKind(pLeftKind);
	immutable rightSigned = isSignedKind(pRightKind);
	if (leftSigned == rightSigned)
		return leftRank >= rightRank ? promotedLeft : promotedRight;
	if (!leftSigned && leftRank >= rightRank) return promotedLeft;
	if (!rightSigned && rightRank >= leftRank) return promotedRight;
	if (leftSigned && scalarBits(pLeftKind) > scalarBits(pRightKind)) return promotedLeft;
	if (rightSigned && scalarBits(pRightKind) > scalarBits(pLeftKind)) return promotedRight;
	return unsignedVersionOf(table, leftSigned ? pLeftKind : pRightKind);
}

/// Applies C23 §6.5.2.2 default argument promotions for variadic call arguments (`float -> double`, narrow ints -> `int`, arrays -> pointers).
///
/// Params:
///   table = Type table.
///   id = Argument `TypeId`.
///
/// Returns: Promoted `TypeId` suitable for C-ABI variadic passing.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(defaultArgumentPromotion(table, builtinType(table, TypeKind.float_)) == builtinType(table, TypeKind.double_));
/// ---
TypeId defaultArgumentPromotion(ref TypeTable table, TypeId id) {
	immutable kind = typeOf(table, id).kind;
	if (kind == TypeKind.float_) return builtinType(table, TypeKind.double_);
	if (kind == TypeKind.array) return makePointer(table, typeOf(table, id).inner);
	if (isIntegerKind(kind)) return integerPromote(table, id);
	return id;
}

// bounded: `maxTypeRecursionDepth`, recursive composite type materialization
/// Ensures `id` has a valid DOIR type declaration inside `rootBlock` and returns its interned DOIR type name.
/// Emits composite pointer, array, struct/union, or function-pointer type declarations lazily on first use.
///
/// Params:
///   table = Type table owning `id`.
///   id = Canonical `TypeId` to materialize.
///   rootBlock = DOIR root block receiving any synthesized type declarations.
///   strings = Shared DOIR string table.
///   depth = Current recursion depth.
///
/// Returns: Interned DOIR `StringId`, or `doir.core.strings.refused` on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto root = doir.core.builders.createRoot(store);
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// immutable name = ensureDoirType(table, builtinType(table, TypeKind.int_), root, strings);
/// assert(doir.core.strings.text(strings, name) == "creek.types.c_int");
/// ---
doir.core.strings.StringId ensureDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth = 0) {
	enum size_t maxTypeRecursionDepth = 64;
	if (depth >= maxTypeRecursionDepth || id >= fp.dynarray.size(table.entries))
		return doir.core.strings.refused;
	if (table.entries[id].doirEmitted && fp.string.size(table.entries[id].doirName) > 0)
		return doir.core.strings.intern(strings, fp.string.slice(table.entries[id].doirName));

	if (table.entries[id].distinctBase != invalidType)
		return emitDistinctDoirType(table, id, rootBlock, strings, depth + 1);
	immutable kind = table.entries[id].kind;
	if (kind == TypeKind.pointer) return emitPointerDoirType(table, id, rootBlock, strings, depth + 1);
	if (kind == TypeKind.array) return emitArrayDoirType(table, id, rootBlock, strings, depth + 1);
	if (kind == TypeKind.slice) return emitSliceDoirType(table, id, rootBlock, strings, depth + 1);
	if (kind == TypeKind.vector_) return emitVectorDoirType(table, id, rootBlock, strings, depth + 1);
	if (kind == TypeKind.bitInt_) return emitBitIntDoirType(table, id, rootBlock, strings);
	if (kind == TypeKind.record) return emitRecordDoirType(table, id, rootBlock, strings, depth + 1);
	if (kind == TypeKind.function_) return emitFunctionDoirType(table, id, rootBlock, strings, depth + 1);
	return doir.core.strings.intern(strings, fp.string.slice(table.entries[id].doirName));
}

// bounded: `64`, LP64 layout size calculation
/// Computes the LP64 byte size of `id` for compile-time `sizeof` expressions.
///
/// Params:
///   table = Canonical type table.
///   id = Canonical type identifier.
///   depth = Recursion depth bound.
///
/// Returns: Byte size under LP64, or `0` for `void` or incomplete types.
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(typeSizeBytes(table, builtinType(table, TypeKind.int_)) == 4);
/// assert(typeSizeBytes(table, makePointer(table, builtinType(table, TypeKind.char_))) == 8);
/// ---
size_t typeSizeBytes(ref const TypeTable table, TypeId id, size_t depth = 0) {
	if (depth >= 64 || id >= fp.dynarray.size(table.entries)) return 0;
	const entry = &table.entries[id];
	immutable ptrBytes = table.targetModel == TargetDataModel.ilp32 ? 4 : 8;
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.nullptrT || entry.kind == TypeKind.doirType || entry.kind == TypeKind.comptimeString) return ptrBytes;
	if (entry.kind == TypeKind.bitInt_) return bitIntStorageBitsForModel(entry.bitIntWidth, bitIntLimbBits(table)) / 8;
	if (entry.kind == TypeKind.slice) return ptrBytes * 2;
	if (entry.kind == TypeKind.vaList) return table.targetModel == TargetDataModel.ilp32 ? 4 : 24;
	if (entry.kind == TypeKind.array || entry.kind == TypeKind.vector_)
		return entry.arraySize * typeSizeBytes(table, entry.inner, depth + 1);
	if (entry.kind == TypeKind.record)
		return recordSizeBytes(table, id, depth + 1);
	return scalarBitsForModel(entry.kind, table.targetModel) / 8;
}

// bounded: `64`, LP64 alignment calculation
/// Computes the LP64 byte alignment of `id` for compile-time `alignof` expressions.
///
/// Params:
///   table = Canonical type table.
///   id = Canonical type identifier.
///   depth = Recursion depth bound.
///
/// Returns: Byte alignment under LP64 (at least `1`).
///
/// Examples:
/// ---
/// TypeTable table;
/// scope(exit) free(table);
/// assert(initialize(table));
/// assert(typeAlignBytes(table, builtinType(table, TypeKind.long_)) == 8);
/// ---
size_t typeAlignBytes(ref const TypeTable table, TypeId id, size_t depth = 0) {
	if (depth >= 64 || id >= fp.dynarray.size(table.entries)) return 1;
	const entry = &table.entries[id];
	immutable ptrBytes = table.targetModel == TargetDataModel.ilp32 ? 4 : 8;
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.nullptrT || entry.kind == TypeKind.slice || entry.kind == TypeKind.vaList || entry.kind == TypeKind.doirType || entry.kind == TypeKind.comptimeString) return ptrBytes;
	if (entry.kind == TypeKind.bitInt_) {
		immutable limbBytes = bitIntLimbBits(table) / 8;
		immutable bytes = bitIntStorageBitsForModel(entry.bitIntWidth, bitIntLimbBits(table)) / 8;
		return bytes > limbBytes ? limbBytes : bytes;
	}
	if (entry.kind == TypeKind.complexFloat) return 4;
	if (entry.kind == TypeKind.complexDouble) return table.targetModel == TargetDataModel.ilp32 ? 4 : 8;
	if (entry.kind == TypeKind.complexLdouble || entry.kind == TypeKind.ldouble)
		return table.targetModel == TargetDataModel.lp64 ? 16 : (table.targetModel == TargetDataModel.ilp32 ? 4 : 8);
	if (entry.kind == TypeKind.int128 || entry.kind == TypeKind.uint128) return 16;
	if (entry.kind == TypeKind.array) return typeAlignBytes(table, entry.inner, depth + 1);
	if (entry.kind == TypeKind.vector_) {
		immutable elemAlign = typeAlignBytes(table, entry.inner, depth + 1);
		immutable totalBytes = entry.arraySize * typeSizeBytes(table, entry.inner, depth + 1);
		size_t pow2 = 1;
		while (pow2 < totalBytes && pow2 < 16) pow2 <<= 1;
		if (pow2 > 16) pow2 = 16;
		return elemAlign > pow2 ? elemAlign : pow2;
	}
	if (entry.kind == TypeKind.record) {
		if (entry.isPacked)
			return entry.recordAlignBytes > 0 ? entry.recordAlignBytes : 1;
		size_t maxAlign = entry.recordAlignBytes > 0 ? entry.recordAlignBytes : 1;
		foreach (ref field; fp.dynarray.slice(entry.fields)) {
			if (field.bitWidth > 0) continue;
			immutable natAlign = effectiveRecordFieldNatAlign(*entry, typeAlignBytes(table, field.fieldType, depth + 1));
			immutable fieldAlign = field.alignBytes > natAlign ? field.alignBytes : natAlign;
			if (fieldAlign > maxAlign) maxAlign = fieldAlign;
		}
		return maxAlign;
	}
	immutable bytes = scalarBitsForModel(entry.kind, table.targetModel) / 8;
	return bytes > 0 ? bytes : 1;
}

/// Validates structural invariants of `table`.
///
/// Params:
///   table = Type table to check.
///
/// Returns: True when `table` is either empty or holds all 22 builtin scalar slots.
///
/// Examples:
/// ---
/// TypeTable table;
/// assert(validateInvariants(table));
/// ---
bool validateInvariants(ref const TypeTable table) {
	if (!table.initialized) return fp.dynarray.size(table.entries) == 0;
	return fp.dynarray.size(table.entries) >= 25;
}

private TypeId usualBitIntArithmeticType(ref const TypeTable table, TypeId left, TypeId right) {
	immutable leftWidth = integerTypeBits(table, left);
	immutable rightWidth = integerTypeBits(table, right);
	immutable leftStd = typeOf(table, left).kind != TypeKind.bitInt_;
	immutable rightStd = typeOf(table, right).kind != TypeKind.bitInt_;
	immutable leftSigned = isSignedIntegerType(table, left);
	immutable rightSigned = isSignedIntegerType(table, right);
	immutable leftHigherOrEq = leftWidth > rightWidth || (leftWidth == rightWidth && (leftStd || !rightStd));
	immutable rightHigherOrEq = rightWidth > leftWidth || (rightWidth == leftWidth && (rightStd || !leftStd));
	if (leftSigned == rightSigned)
		return leftHigherOrEq ? left : right;
	if (!leftSigned && leftHigherOrEq) return left;
	if (!rightSigned && rightHigherOrEq) return right;
	if (leftSigned && leftWidth > rightWidth) return left;
	if (rightSigned && rightWidth > leftWidth) return right;
	immutable signedId = leftSigned ? left : right;
	return unsignedVersionOf(table, typeOf(table, signedId).kind);
}

private doir.core.strings.StringId emitBitIntDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings) {
	immutable width = table.entries[id].bitIntWidth;
	immutable isSigned = !table.entries[id].bitIntUnsigned;
	auto widthName = makeSyntheticName(table, "_c_bi_w_");
	auto signName = makeSyntheticName(table, "_c_bi_s_");
	auto typeName = makeSyntheticName(table, "_c_bi_");
	if (fp.string.size(widthName) == 0 || fp.string.size(signName) == 0 || fp.string.size(typeName) == 0) {
		fp.string.free(widthName);
		fp.string.free(signName);
		fp.string.free(typeName);
		return doir.core.strings.refused;
	}
	scope(exit) fp.string.free(widthName);
	scope(exit) fp.string.free(signName);
	immutable widthId = doir.core.strings.intern(strings, fp.string.slice(widthName));
	immutable signId = doir.core.strings.intern(strings, fp.string.slice(signName));
	immutable typeId = doir.core.strings.intern(strings, fp.string.slice(typeName));
	immutable typeKw = doir.core.strings.intern(strings, "type");
	immutable psType = doir.core.strings.intern(strings, "std.pointer_sized");
	immutable u1Type = doir.core.strings.intern(strings, "std.u1");
	immutable bitIntCtor = doir.core.strings.intern(strings, "std.arbitrarily_sized_integers.integer");
	immutable doir.core.strings.StringId[2] ctorArgs = [widthId, signId];
	if (doir.core.builders.pushConstant(rootBlock, widthId, psType, doir.core.components.ast.integerConstant(width)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(rootBlock, signId, u1Type, doir.core.components.ast.integerConstant(isSigned ? 1UL : 0UL)) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(rootBlock, typeId, typeKw, bitIntCtor, ctorArgs[]) == ecrs.registry.invalidEntity) {
		fp.string.free(typeName);
		return doir.core.strings.refused;
	}
	fp.string.free(table.entries[id].doirName);
	table.entries[id].doirName = typeName;
	table.entries[id].doirEmitted = true;
	return typeId;
}


// --- helpers -----------------------------------------------------------------

private uint integerRank(TypeKind kind) @safe {
	switch (kind) {
		case TypeKind.bool_:
			return 1;
		case TypeKind.char_, TypeKind.schar, TypeKind.uchar:
			return 2;
		case TypeKind.short_, TypeKind.ushort_:
			return 3;
		case TypeKind.int_, TypeKind.uint_:
			return 4;
		case TypeKind.long_, TypeKind.ulong_:
			return 5;
		case TypeKind.llong, TypeKind.ullong:
			return 6;
		case TypeKind.int128, TypeKind.uint128:
			return 7;
		default:
			return 0;
	}
}

private TypeId unsignedVersionOf(ref const TypeTable table, TypeKind kind) {
	switch (kind) {
		case TypeKind.int_:
			return builtinType(table, TypeKind.uint_);
		case TypeKind.long_:
			return builtinType(table, TypeKind.ulong_);
		case TypeKind.llong:
			return builtinType(table, TypeKind.ullong);
		case TypeKind.int128:
			return builtinType(table, TypeKind.uint128);
		default:
			return builtinType(table, TypeKind.uint_);
	}
}

private fp.string.String makeSyntheticName(ref TypeTable table, const(char)[] prefix) {
	fp.string.String name;
	if (!fp.string.concatenate(name, prefix) || !fp.string.numbers.appendUnsigned(name, table.nextSyntheticId++)) {
		fp.string.free(name);
		return fp.string.String.init;
	}
	return name;
}

// bounded: `64`, distinct copy type nesting (`M-Distinct`)
private doir.core.strings.StringId emitDistinctDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	immutable baseId = table.entries[id].distinctBase;
	immutable baseName = ensureDoirType(table, baseId, rootBlock, strings, depth);
	if (baseName == doir.core.strings.refused) return doir.core.strings.refused;
	auto name = makeSyntheticName(table, "_c_dist_");
	if (fp.string.size(name) == 0) return doir.core.strings.refused;
	immutable nameId = doir.core.strings.intern(strings, fp.string.slice(name));
	immutable typeId = doir.core.strings.intern(strings, "type");
	immutable baseKind = table.entries[baseId].kind;
	if (baseKind == TypeKind.record || baseKind == TypeKind.slice) {
		auto aggBlock = doir.core.builders.pushAggregate(rootBlock, nameId, typeId);
		if (aggBlock.block == ecrs.registry.invalidEntity
			|| doir.core.builders.pushValueless(aggBlock, doir.core.strings.intern(strings, "_value"), baseName) == ecrs.registry.invalidEntity) {
			fp.string.free(name);
			return doir.core.strings.refused;
		}
		table.entries[id].doirBlock = aggBlock.block;
	} else {
		immutable callee = doir.core.strings.intern(strings, "std.types.distinct_copy");
		immutable doir.core.strings.StringId[1] arguments = [baseName];
		if (doir.core.builders.pushCall(rootBlock, nameId, typeId, callee, arguments[]) == ecrs.registry.invalidEntity) {
			fp.string.free(name);
			return doir.core.strings.refused;
		}
	}
	table.entries[id].doirName = name;
	table.entries[id].doirEmitted = true;
	return nameId;
}

// bounded: `64`, pointer type nesting
private doir.core.strings.StringId emitPointerDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	immutable innerId = table.entries[id].inner;
	immutable innerKind = table.entries[innerId].kind;
	// `void*` and opaque/incomplete struct pointers map cleanly to `std.byte_pointer` (identical ABI layout).
	if (innerKind == TypeKind.void_ || (innerKind == TypeKind.record && !table.entries[innerId].recordComplete)) {
		const copy = fp.string.clone("std.byte_pointer");
		if (copy.isNull) return doir.core.strings.refused;
		table.entries[id].doirName = cast(fp.string.String) copy.get;
		table.entries[id].doirEmitted = true;
		return doir.core.strings.intern(strings, "std.byte_pointer");
	}
	if (innerKind == TypeKind.function_) {
		immutable fnTypeName = ensureDoirType(table, innerId, rootBlock, strings, depth);
		if (fnTypeName == doir.core.strings.refused) return doir.core.strings.refused;
		auto name = makeSyntheticName(table, "_c_fp_");
		if (fp.string.size(name) == 0) return doir.core.strings.refused;
		immutable nameId = doir.core.strings.intern(strings, fp.string.slice(name));
		immutable typeId = doir.core.strings.intern(strings, "type");
		immutable callee = doir.core.strings.intern(strings, "std.types.function_pointer");
		immutable doir.core.strings.StringId[1] arguments = [fnTypeName];
		if (doir.core.builders.pushCall(rootBlock, nameId, typeId, callee, arguments[]) == ecrs.registry.invalidEntity) {
			fp.string.free(name);
			return doir.core.strings.refused;
		}
		table.entries[id].doirName = name;
		table.entries[id].doirEmitted = true;
		return nameId;
	}
	immutable pointeeName = ensureDoirType(table, innerId, rootBlock, strings, depth);
	if (pointeeName == doir.core.strings.refused) return doir.core.strings.refused;
	auto name = makeSyntheticName(table, "_c_ptr_");
	if (fp.string.size(name) == 0) return doir.core.strings.refused;
	immutable nameId = doir.core.strings.intern(strings, fp.string.slice(name));
	immutable typeId = doir.core.strings.intern(strings, "type");
	immutable callee = doir.core.strings.intern(strings, "std.types.pointer");
	immutable doir.core.strings.StringId[1] arguments = [pointeeName];
	if (doir.core.builders.pushCall(rootBlock, nameId, typeId, callee, arguments[]) == ecrs.registry.invalidEntity) {
		fp.string.free(name);
		return doir.core.strings.refused;
	}
	table.entries[id].doirName = name;
	table.entries[id].doirEmitted = true;
	return nameId;
}

// bounded: `64`, array type nesting
private doir.core.strings.StringId emitArrayDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	immutable elemName = ensureDoirType(table, table.entries[id].inner, rootBlock, strings, depth);
	if (elemName == doir.core.strings.refused) return doir.core.strings.refused;
	auto countName = makeSyntheticName(table, "_c_len_");
	auto arrName = makeSyntheticName(table, "_c_arr_");
	if (fp.string.size(countName) == 0 || fp.string.size(arrName) == 0) {
		fp.string.free(countName);
		fp.string.free(arrName);
		return doir.core.strings.refused;
	}
	scope(exit) fp.string.free(countName);
	immutable countId = doir.core.strings.intern(strings, fp.string.slice(countName));
	immutable ptrSizeId = doir.core.strings.intern(strings, "std.pointer_sized");
	immutable countVal = cast(ulong) table.entries[id].arraySize;
	if (doir.core.builders.pushConstant(rootBlock, countId, ptrSizeId, doir.core.components.ast.integerConstant(countVal)) == ecrs.registry.invalidEntity) {
		fp.string.free(arrName);
		return doir.core.strings.refused;
	}
	immutable arrNameId = doir.core.strings.intern(strings, fp.string.slice(arrName));
	immutable typeId = doir.core.strings.intern(strings, "type");
	immutable callee = doir.core.strings.intern(strings, "std.types.array");
	immutable doir.core.strings.StringId[2] arguments = [elemName, countId];
	if (doir.core.builders.pushCall(rootBlock, arrNameId, typeId, callee, arguments[]) == ecrs.registry.invalidEntity) {
		fp.string.free(arrName);
		return doir.core.strings.refused;
	}
	table.entries[id].doirName = arrName;
	table.entries[id].doirEmitted = true;
	return arrNameId;
}

// bounded: `64`, SIMD vector type nesting (`SIMD-Vector`)
private doir.core.strings.StringId emitVectorDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	immutable elemName = ensureDoirType(table, table.entries[id].inner, rootBlock, strings, depth);
	if (elemName == doir.core.strings.refused) return doir.core.strings.refused;
	auto countName = makeSyntheticName(table, "_c_vlen_");
	auto vecName = makeSyntheticName(table, "_c_vec_");
	if (fp.string.size(countName) == 0 || fp.string.size(vecName) == 0) {
		fp.string.free(countName);
		fp.string.free(vecName);
		return doir.core.strings.refused;
	}
	scope(exit) fp.string.free(countName);
	immutable countId = doir.core.strings.intern(strings, fp.string.slice(countName));
	immutable ptrSizeId = doir.core.strings.intern(strings, "std.pointer_sized");
	immutable countVal = cast(ulong) table.entries[id].arraySize;
	if (doir.core.builders.pushConstant(rootBlock, countId, ptrSizeId, doir.core.components.ast.integerConstant(countVal)) == ecrs.registry.invalidEntity) {
		fp.string.free(vecName);
		return doir.core.strings.refused;
	}
	immutable vecNameId = doir.core.strings.intern(strings, fp.string.slice(vecName));
	immutable typeId = doir.core.strings.intern(strings, "type");
	immutable callee = doir.core.strings.intern(strings, "std.types.vector");
	immutable doir.core.strings.StringId[2] arguments = [elemName, countId];
	if (doir.core.builders.pushCall(rootBlock, vecNameId, typeId, callee, arguments[]) == ecrs.registry.invalidEntity) {
		fp.string.free(vecName);
		return doir.core.strings.refused;
	}
	table.entries[id].doirName = vecName;
	table.entries[id].doirEmitted = true;
	return vecNameId;
}

// bounded: `64`, first-class slice type nesting (`CK-Slice`)
private doir.core.strings.StringId emitSliceDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	immutable ptrFieldType = table.entries[id].fields[0].fieldType;
	immutable lenFieldType = table.entries[id].fields[1].fieldType;
	doir.core.strings.StringId ptrTypeDoir = doir.core.strings.refused;
	if (table.entries[ptrFieldType].kind == TypeKind.pointer && reachesEmittingRecord(table, ptrFieldType)) {
		table.entries[id].fields[0].erasedPointer = true;
		ptrTypeDoir = doir.core.strings.intern(strings, "std.byte_pointer");
	} else {
		ptrTypeDoir = ensureDoirType(table, ptrFieldType, rootBlock, strings, depth);
	}
	immutable lenTypeDoir = ensureDoirType(table, lenFieldType, rootBlock, strings, depth);
	if (ptrTypeDoir == doir.core.strings.refused || lenTypeDoir == doir.core.strings.refused)
		return doir.core.strings.refused;

	auto sliceName = makeSyntheticName(table, "_c_slice_");
	if (fp.string.size(sliceName) == 0) return doir.core.strings.refused;
	immutable nameId = doir.core.strings.intern(strings, fp.string.slice(sliceName));
	immutable typeId = doir.core.strings.intern(strings, "type");
	auto aggBlock = doir.core.builders.pushAggregate(rootBlock, nameId, typeId);
	if (aggBlock.block == ecrs.registry.invalidEntity
		|| doir.core.builders.pushValueless(aggBlock, doir.core.strings.intern(strings, "__pointer"), ptrTypeDoir) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushValueless(aggBlock, doir.core.strings.intern(strings, "__length"), lenTypeDoir) == ecrs.registry.invalidEntity) {
		fp.string.free(sliceName);
		return doir.core.strings.refused;
	}
	table.entries[id].doirName = sliceName;
	table.entries[id].doirBlock = aggBlock.block;
	table.entries[id].doirEmitted = true;
	return nameId;
}

// bounded: `64`, struct/union field type nesting
private doir.core.strings.StringId emitRecordDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	if (fp.string.size(table.entries[id].doirName) == 0) {
		auto name = makeSyntheticName(table, "_c_rec_");
		if (fp.string.size(name) == 0) return doir.core.strings.refused;
		table.entries[id].doirName = name;
	}
	// Mark emitting up front to break self-referential and mutually recursive pointer cycles (`Q-Cycle`).
	table.entries[id].doirEmitted = true;
	table.entries[id].recordEmitting = true;
	scope(exit) table.entries[id].recordEmitting = false;
	immutable fieldCount = fp.dynarray.size(table.entries[id].fields);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) fieldTypeIds;
	scope(exit) fp.dynarray.free(fieldTypeIds);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) padTypeIds;
	scope(exit) fp.dynarray.free(padTypeIds);
	size_t structOffset = 0;
	foreach (index; 0 .. fieldCount) {
		if (table.entries[id].fields[index].bitWidth > 0) {
			if (!fp.dynarray.pushBack(fieldTypeIds, doir.core.strings.unnamed)
				|| !fp.dynarray.pushBack(padTypeIds, doir.core.strings.unnamed))
				return doir.core.strings.refused;
			continue;
		}
		immutable fieldType = table.entries[id].fields[index].fieldType;
		doir.core.strings.StringId resolved = doir.core.strings.refused;
		if (table.entries[fieldType].kind == TypeKind.pointer && reachesEmittingRecord(table, fieldType)) {
			table.entries[id].fields[index].erasedPointer = true;
			resolved = doir.core.strings.intern(strings, "std.byte_pointer");
		} else {
			resolved = ensureDoirType(table, fieldType, rootBlock, strings, depth);
		}
		immutable padId = emitStructFieldPadType(table, id, index, structOffset, rootBlock, strings, depth);
		if (resolved == doir.core.strings.refused || padId == doir.core.strings.refused
			|| !fp.dynarray.pushBack(fieldTypeIds, resolved)
			|| !fp.dynarray.pushBack(padTypeIds, padId))
			return doir.core.strings.refused;
	}
	immutable nameId = doir.core.strings.intern(strings, fp.string.slice(table.entries[id].doirName));
	immutable typeId = doir.core.strings.intern(strings, "type");
	auto aggBlock = doir.core.builders.pushAggregate(rootBlock, nameId, typeId);
	if (aggBlock.block == ecrs.registry.invalidEntity) return doir.core.strings.refused;
	table.entries[id].doirBlock = aggBlock.block;
	if (!emitCxxEmptyRecordPad(table, id, aggBlock, rootBlock, strings, depth))
		return doir.core.strings.refused;
	foreach (index; 0 .. fieldCount) {
		if (table.entries[id].fields[index].bitWidth > 0) continue;
		if (padTypeIds[index] != doir.core.strings.unnamed) {
			auto padName = makeSyntheticName(table, "_pad_");
			scope(exit) fp.string.free(padName);
			if (fp.string.size(padName) == 0
				|| doir.core.builders.pushValueless(aggBlock, doir.core.strings.intern(strings, fp.string.slice(padName)), padTypeIds[index]) == ecrs.registry.invalidEntity)
				return doir.core.strings.refused;
		}
		const rawName = fp.string.slice(table.entries[id].fields[index].name);
		fp.string.String synth;
		scope(exit) fp.string.free(synth);
		doir.core.strings.StringId memberNameId;
		if (rawName.length > 0) {
			memberNameId = doir.core.strings.intern(strings, rawName);
		} else {
			synth = makeSyntheticName(table, "_anon_");
			memberNameId = doir.core.strings.intern(strings, fp.string.slice(synth));
		}
		if (doir.core.builders.pushValueless(aggBlock, memberNameId, fieldTypeIds[index]) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
	}
	if (!emitPackedRecordTailPad(table, id, structOffset, aggBlock, rootBlock, strings, depth))
		return doir.core.strings.refused;
	if (!emitRecordModifiers(table, id, nameId, typeId, rootBlock, strings))
		return doir.core.strings.refused;
	return nameId;
}

// bounded: `64`, emitting the 1-byte ABI padding member for empty `[[creek::cxx::*]]` records
private bool emitCxxEmptyRecordPad(ref TypeTable table, TypeId recordId, ref doir.core.builders.BlockBuilder aggBlock, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	if (fp.dynarray.size(table.entries[recordId].fields) != 0 || !isCxxEmptyRecord(table.entries[recordId]))
		return true;
	immutable padElem = ensureDoirType(table, builtinType(table, TypeKind.uchar), rootBlock, strings, depth);
	if (padElem == doir.core.strings.refused) return false;
	return doir.core.builders.pushValueless(aggBlock, doir.core.strings.intern(strings, "_cxx_empty_pad"), padElem) != ecrs.registry.invalidEntity;
}

// bounded: `64`, emitting trailing padding bytes for `#pragma pack(N > 1)` records lowered via `std.types.packed`
private bool emitPackedRecordTailPad(ref TypeTable table, TypeId recordId, size_t structOffset, ref doir.core.builders.BlockBuilder aggBlock, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	const entry = &table.entries[recordId];
	if (entry.recordKind != RecordKind.struct_ || entry.isPacked || entry.packAlign <= 1) return true;
	immutable targetSize = recordSizeBytes(table, recordId, depth);
	if (targetSize <= structOffset) return true;
	immutable padArr = makeArray(table, builtinType(table, TypeKind.uchar), targetSize - structOffset);
	if (padArr == invalidType) return false;
	immutable padTypeId = ensureDoirType(table, padArr, rootBlock, strings, depth);
	if (padTypeId == doir.core.strings.refused) return false;
	auto padName = makeSyntheticName(table, "_pad_tail_");
	scope(exit) fp.string.free(padName);
	return fp.string.size(padName) > 0
		&& doir.core.builders.pushValueless(aggBlock, doir.core.strings.intern(strings, fp.string.slice(padName)), padTypeId) != ecrs.registry.invalidEntity;
}

// bounded: `64`, emitting explicit byte-array padding before an over-aligned or `#pragma pack(N)` struct field
private doir.core.strings.StringId emitStructFieldPadType(ref TypeTable table, TypeId recordId, size_t fieldIndex, ref size_t structOffset, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	if (table.entries[recordId].recordKind != RecordKind.struct_) return doir.core.strings.unnamed;
	const recEntry = &table.entries[recordId];
	immutable usesPackedLayout = recEntry.isPacked || recEntry.packAlign > 1;
	immutable fieldType = recEntry.fields[fieldIndex].fieldType;
	immutable explicitAlign = recEntry.fields[fieldIndex].alignBytes;
	immutable rawNat = typeAlignBytes(table, fieldType, depth);
	immutable natAlign = effectiveRecordFieldNatAlign(*recEntry, rawNat);
	immutable effAlign = explicitAlign > natAlign ? explicitAlign : natAlign;
	immutable doirNatAlign = usesPackedLayout ? 1 : rawNat;
	immutable natOffset = (structOffset + doirNatAlign - 1) & ~(doirNatAlign - 1);
	immutable effOffset = (structOffset + effAlign - 1) & ~(effAlign - 1);
	doir.core.strings.StringId padTypeId = doir.core.strings.unnamed;
	if (effOffset > natOffset) {
		immutable padBytes = effOffset - structOffset;
		immutable padArr = makeArray(table, builtinType(table, TypeKind.uchar), padBytes);
		if (padArr == invalidType) return doir.core.strings.refused;
		padTypeId = ensureDoirType(table, padArr, rootBlock, strings, depth);
		if (padTypeId == doir.core.strings.refused) return doir.core.strings.refused;
	}
	structOffset = effOffset + typeSizeBytes(table, fieldType, depth);
	return padTypeId;
}

private bool emitRecordModifiers(ref TypeTable table, TypeId id, doir.core.strings.StringId nameId, doir.core.strings.StringId typeId, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings) @trusted {
	const tagSlice = fp.string.slice(table.entries[id].tagName);
	if (tagSlice.length > 0 && rootBlock.store !is null && table.entries[id].doirBlock != ecrs.registry.invalidEntity) {
		immutable tagId = doir.core.strings.intern(strings, tagSlice);
		if (tagId != doir.core.strings.refused)
			cast(void) ecrs.context.setComponent!(doir.core.components.types.SymbolName)(*rootBlock.store, table.entries[id].doirBlock, doir.core.components.types.SymbolName(tagId));
	}
	if (table.entries[id].recordKind == RecordKind.union_) {
		immutable unionMod = doir.core.strings.intern(strings, "std.types.union");
		immutable doir.core.strings.StringId[1] arguments = [nameId];
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, unionMod, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	if (table.entries[id].isPacked || table.entries[id].packAlign > 1) {
		immutable packedMod = doir.core.strings.intern(strings, "std.types.packed");
		immutable doir.core.strings.StringId[1] arguments = [nameId];
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, packedMod, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	if (table.entries[id].hasCxxUserCtor) {
		immutable ctorMod = doir.core.strings.intern(strings, "creek.cxx.mark_user_ctor");
		immutable doir.core.strings.StringId[1] arguments = [nameId];
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, ctorMod, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	if (table.entries[id].hasCxxNonTrivial) {
		immutable ntMod = doir.core.strings.intern(strings, "creek.cxx.mark_non_trivial");
		immutable doir.core.strings.StringId[1] arguments = [nameId];
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, ntMod, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	if (table.entries[id].isMoveOnly) {
		immutable moMod = doir.core.strings.intern(strings, "std.types.move_only");
		immutable doir.core.strings.StringId[1] arguments = [nameId];
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, moMod, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	immutable targetAlign = typeAlignBytes(table, id, 0);
	if (targetAlign > naturalEmittedRecordAlign(table, id))
		return emitRecordAlignmentModifier(table, id, targetAlign, nameId, typeId, rootBlock, strings);
	return true;
}

private size_t naturalEmittedRecordAlign(ref const TypeTable table, TypeId id) {
	const entry = &table.entries[id];
	if (entry.isPacked || entry.packAlign > 1) return 1;
	size_t maxAlign = 1;
	foreach (ref field; fp.dynarray.slice(entry.fields)) {
		if (field.bitWidth > 0) continue;
		immutable fieldAlign = typeAlignBytes(table, field.fieldType, 0);
		if (fieldAlign > maxAlign) maxAlign = fieldAlign;
	}
	return maxAlign;
}

private bool emitRecordAlignmentModifier(ref TypeTable table, TypeId id, size_t alignBytes, doir.core.strings.StringId nameId, doir.core.strings.StringId typeId, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings) {
	cast(void) id;
	auto alignName = makeSyntheticName(table, "_c_al_");
	if (fp.string.size(alignName) == 0) return false;
	scope(exit) fp.string.free(alignName);
	immutable alignConstId = doir.core.strings.intern(strings, fp.string.slice(alignName));
	immutable ptrSizeId = doir.core.strings.intern(strings, "std.pointer_sized");
	if (doir.core.builders.pushConstant(rootBlock, alignConstId, ptrSizeId, doir.core.components.ast.integerConstant(cast(ulong) alignBytes * 8UL)) == ecrs.registry.invalidEntity)
		return false;
	immutable setAlign = doir.core.strings.intern(strings, "std.types.set_alignment_bits");
	immutable doir.core.strings.StringId[2] alignArgs = [nameId, alignConstId];
	return doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, setAlign, alignArgs[]) != ecrs.registry.invalidEntity;
}

// bounded: `64`, cycle detection across pointer/function/array type graphs
private bool reachesEmittingRecord(ref const TypeTable table, TypeId id, size_t depth = 0) {
	if (depth >= 64 || id >= fp.dynarray.size(table.entries)) return false;
	const entry = &table.entries[id];
	if (entry.kind == TypeKind.record) return entry.recordEmitting;
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.array || entry.kind == TypeKind.slice || entry.kind == TypeKind.vector_)
		return reachesEmittingRecord(table, entry.inner, depth + 1);
	if (entry.kind == TypeKind.function_) {
		if (reachesEmittingRecord(table, entry.inner, depth + 1)) return true;
		foreach (paramType; fp.dynarray.slice(entry.parameters))
			if (reachesEmittingRecord(table, paramType, depth + 1)) return true;
	}
	return false;
}

private bool isCxxEmptyRecord(ref const CType entry) {
	return entry.recordComplete && fp.dynarray.size(entry.fields) == 0
		&& (entry.isCxxClass || entry.hasCxxNonTrivial || entry.hasCxxUserCtor || entry.hasCxxVtable);
}

// bounded: `64`, LP64 struct and union layout size computation
private size_t recordSizeBytes(ref const TypeTable table, TypeId id, size_t depth) {
	const entry = &table.entries[id];
	if (!entry.recordComplete) return 0;
	if (fp.dynarray.size(entry.fields) == 0) {
		if (!isCxxEmptyRecord(*entry)) return 0;
		return entry.recordAlignBytes > 0 ? entry.recordAlignBytes : 1;
	}
	size_t maxAlign = entry.recordAlignBytes > 0 ? entry.recordAlignBytes : 1;
	size_t offset = 0;
	foreach (ref field; fp.dynarray.slice(entry.fields)) {
		if (field.bitWidth > 0) continue;
		immutable natAlign = effectiveRecordFieldNatAlign(*entry, typeAlignBytes(table, field.fieldType, depth));
		immutable fieldAlign = field.alignBytes > natAlign ? field.alignBytes : natAlign;
		immutable fieldSize = typeSizeBytes(table, field.fieldType, depth);
		if (fieldAlign > maxAlign) maxAlign = fieldAlign;
		if (entry.recordKind == RecordKind.union_) {
			if (fieldSize > offset) offset = fieldSize;
		} else {
			offset = (offset + fieldAlign - 1) & ~(fieldAlign - 1);
			offset += fieldSize;
		}
	}
	return entry.isPacked ? offset : ((offset + maxAlign - 1) & ~(maxAlign - 1));
}

private void freeFunctionArrays(ref CType created) {
	fp.dynarray.free(created.parameters);
	fp.dynarray.free(created.paramStages);
	foreach (ref pname; fp.dynarray.slice(created.paramNames))
		fp.string.free(pname);
	fp.dynarray.free(created.paramNames);
}

// bounded: `64`, function signature type nesting
private doir.core.strings.StringId emitFunctionDoirType(ref TypeTable table, TypeId id, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	immutable isParam = isParameterizedFunction(table, id);
	immutable retContainsTp = isParam && containsTypeParam(table, table.entries[id].inner)
		&& table.entries[table.entries[id].inner].kind != TypeKind.typeParam;
	immutable returnName = retContainsTp
		? doir.core.strings.intern(strings, "_c_ret_t")
		: ensureDoirType(table, table.entries[id].inner, rootBlock, strings, depth);
	if (returnName == doir.core.strings.refused) return doir.core.strings.refused;

	auto name = makeSyntheticName(table, "_c_fn_");
	if (fp.string.size(name) == 0) return doir.core.strings.refused;
	immutable nameId = doir.core.strings.intern(strings, fp.string.slice(name));
	immutable typeId = doir.core.strings.intern(strings, "type");
	immutable fnEntity = doir.core.builders.pushFunctionType(rootBlock, nameId, typeId);
	if (fnEntity == ecrs.registry.invalidEntity) {
		fp.string.free(name);
		return doir.core.strings.refused;
	}
	if (retContainsTp) {
		immutable deducedId = doir.core.strings.intern(strings, doir.core.components.ast.deducedTypeName);
		if (doir.core.builders.pushParameter(*rootBlock.store, fnEntity, returnName, deducedId) == ecrs.registry.invalidEntity) {
			fp.string.free(name);
			return doir.core.strings.refused;
		}
	}
	if (!emitFunctionParameters(table, id, fnEntity, isParam, rootBlock, strings, depth)) {
		fp.string.free(name);
		return doir.core.strings.refused;
	}
	if (!doir.core.builders.setReturnType(*rootBlock.store, fnEntity, returnName)) {
		fp.string.free(name);
		return doir.core.strings.refused;
	}
	if (!emitFunctionModifiers(table, id, nameId, typeId, rootBlock, strings)) {
		fp.string.free(name);
		return doir.core.strings.refused;
	}
	table.entries[id].doirName = name;
	table.entries[id].doirBlock = fnEntity;
	table.entries[id].doirEmitted = true;
	return nameId;
}

// bounded: `64`, emitting DOIR function type parameters (normal, comptime, deduced, and `D-Assert` composite wrappers)
private bool emitFunctionParameters(ref TypeTable table, TypeId id, ecrs.registry.EntityId fnEntity, bool isParam, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings, size_t depth) {
	immutable paramCount = fp.dynarray.size(table.entries[id].parameters);
	immutable deducedId = doir.core.strings.intern(strings, doir.core.components.ast.deducedTypeName);
	foreach (index; 0 .. paramCount) {
		immutable paramType = table.entries[id].parameters[index];
		immutable stage = (isParam && index < fp.dynarray.size(table.entries[id].paramStages))
			? table.entries[id].paramStages[index]
			: ParamStage.runtime_;
		immutable paramNameId = buildDoirParamName(table, id, index, isParam && stage != ParamStage.runtime_, strings);
		if (paramNameId == doir.core.strings.refused) return false;
		doir.core.strings.StringId paramTypeId = doir.core.strings.refused;
		bool stampComptimeStage = false;
		if (stage == ParamStage.deducedType) {
			paramTypeId = deducedId;
		} else if (stage == ParamStage.comptime_ && table.entries[paramType].kind == TypeKind.type_) {
			paramTypeId = doir.core.strings.intern(strings, "type");
		} else if (stage == ParamStage.comptime_) {
			paramTypeId = ensureDoirType(table, paramType, rootBlock, strings, depth);
			stampComptimeStage = true;
		} else if (isParam && containsTypeParam(table, paramType) && table.entries[paramType].kind != TypeKind.typeParam) {
			fp.string.String dedName;
			scope(exit) fp.string.free(dedName);
			if (!fp.string.concatenate(dedName, "_pt_") || !fp.string.numbers.appendUnsigned(dedName, index)) return false;
			paramTypeId = doir.core.strings.intern(strings, fp.string.slice(dedName));
			if (doir.core.builders.pushParameter(*rootBlock.store, fnEntity, paramTypeId, deducedId) == ecrs.registry.invalidEntity)
				return false;
		} else {
			paramTypeId = ensureDoirType(table, paramType, rootBlock, strings, depth);
		}
		if (paramTypeId == doir.core.strings.refused) return false;
		immutable paramEntity = doir.core.builders.pushParameter(*rootBlock.store, fnEntity, paramNameId, paramTypeId);
		if (paramEntity == ecrs.registry.invalidEntity) return false;
		if (stampComptimeStage && !doir.core.builders.addFlags(*rootBlock.store, paramEntity, doir.core.components.ast.Flags.AlwaysComptime))
			return false;
	}
	if (table.entries[id].variadic == VariadicKind.variadic) {
		immutable packParam = doir.core.strings.intern(strings, "_va");
		immutable packType = doir.core.strings.intern(strings, "pack");
		if (doir.core.builders.pushParameter(*rootBlock.store, fnEntity, packParam, packType) == ecrs.registry.invalidEntity)
			return false;
	}
	return true;
}

private doir.core.strings.StringId buildDoirParamName(ref const TypeTable table, TypeId id, size_t index, bool useSourceName, ref doir.core.strings.Strings strings) {
	if (useSourceName && index < fp.dynarray.size(table.entries[id].paramNames)) {
		const raw = fp.string.slice(table.entries[id].paramNames[index]);
		if (raw.length > 0) return doir.core.strings.intern(strings, raw);
	}
	fp.string.String paramName;
	scope(exit) fp.string.free(paramName);
	if (!fp.string.concatenate(paramName, "_p") || !fp.string.numbers.appendUnsigned(paramName, index))
		return doir.core.strings.refused;
	return doir.core.strings.intern(strings, fp.string.slice(paramName));
}

private bool emitFunctionModifiers(ref const TypeTable table, TypeId id, doir.core.strings.StringId nameId, doir.core.strings.StringId typeId, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings) {
	immutable doir.core.strings.StringId[1] arguments = [nameId];
	if (table.entries[id].fnStage == FunctionStage.neverComptime) {
		immutable neverComptime = doir.core.strings.intern(strings, "std.types.never_comptime");
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, neverComptime, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	} else if (table.entries[id].fnStage == FunctionStage.alwaysComptime) {
		immutable alwaysComptime = doir.core.strings.intern(strings, "std.types.always_comptime");
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, alwaysComptime, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	if (table.entries[id].variadic == VariadicKind.variadic) {
		immutable runtimeVariadic = doir.core.strings.intern(strings, "std.functions.runtime_variadic");
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, runtimeVariadic, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Type table interns pointers/arrays/functions, computes C23 usual arithmetic conversions, and emits DOIR types.
	static import ecrs.context;
	TypeTable table;
	scope(exit) free(table);
	assert(initialize(table), "type table initializes");
	immutable intId = builtinType(table, TypeKind.int_);
	immutable uintId = builtinType(table, TypeKind.uint_);
	immutable longId = builtinType(table, TypeKind.long_);
	immutable doubleId = builtinType(table, TypeKind.double_);
	assert(usualArithmeticType(table, intId, uintId) == uintId, "int + unsigned -> unsigned");
	assert(usualArithmeticType(table, longId, uintId) == longId, "long + unsigned -> long on LP64");
	assert(usualArithmeticType(table, longId, doubleId) == doubleId, "long + double -> double");
	assert(makePointer(table, intId) == makePointer(table, intId), "pointer interning is idempotent");

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto root = doir.core.builders.createRoot(store);
	immutable ptrId = makePointer(table, intId);
	immutable doirPtr = ensureDoirType(table, ptrId, root, strings);
	assert(doirPtr != doir.core.strings.refused, "pointer DOIR type emits");
	immutable TypeId[1] parameterTypes = [makePointer(table, builtinType(table, TypeKind.char_))];
	immutable printfType = makeFunction(table, intId, parameterTypes[], VariadicKind.variadic);
	immutable doirFn = ensureDoirType(table, printfType, root, strings);
	assert(doirFn != doir.core.strings.refused, "variadic function DOIR type emits");
}
