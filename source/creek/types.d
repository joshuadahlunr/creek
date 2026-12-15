/// Canonical ISO C23 type table and LP64 conversion/promotion rules (`creek.spec.md` §4).
/// Maps C23 scalar, pointer, array, struct/union, and function types onto `creek.types.*` and `std.types.*` declarations emitted directly into the shared ECRS store via `doir.core.builders`.
module creek.types;

static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.registry;
static import fp.dynarray;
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
	pointer, /// `T *`
	array, /// `T[N]` (or incomplete `T[]` when `arraySize == 0`)
	record, /// `struct` or `union`
	function_, /// `(params...) -> returnType`
	typeParam, /// Unbound comptime type parameter `T` inside a parameterized function
	doirType, /// Direct DOIR type passthrough via `doir::` (such as `std.meta.entity`, `compiler.level`, `std.c_string`)
}

/// Evaluation stage constraint for a DOIR function type (`C-Call`, `C-Specialize`).
enum FunctionStage : ubyte {
	dual, /// Callable in both comptime and runtime stages (default for >= 1 non-variadic params).
	neverComptime, /// Runtime-only (`std.types.never_comptime`: `extern`, variadic, 0-param runtime).
	alwaysComptime, /// Comptime-only (`std.types.always_comptime`: `comptime` functions).
}

/// Parameter stage classification for Creek parameterized functions (`C-Specialize`, `D-Deduce`).
enum ParamStage : ubyte {
	runtime_, /// Ordinary runtime parameter (`T x`).
	comptime_, /// Explicit compile-time parameter (`comptime type T`, `comptime int N`).
	deducedType, /// Deduced compile-time type parameter (`auto type T` -> DOIR `deduced type`).
}

/// Whether a pointer's pointee carries `volatile`, `_Atomic`, and/or `const` qualifiers.
enum PointerQualifiers : ubyte {
	none = 0, /// Plain unqualified pointee.
	volatile_ = 1, /// `volatile T *`
	atomic_ = 2, /// `_Atomic T *`
	volatileAtomic = 3, /// `volatile _Atomic T *`
	const_ = 4, /// `const T *`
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

/// One named member field of a C `struct` or `union`.
struct FieldEntry {
	fp.string.String name; /// Field identifier (empty for anonymous padding/fields); owned.
	TypeId fieldType = invalidType; /// Canonical type of this field.
	size_t backingFieldIndex = fp.pointer.notFound; /// Backing storage-unit field index for bitfields, or `notFound`.
	uint bitWidth = 0; /// Bit width when this member is a C bitfield (`0` for normal fields).
	uint bitOffset = 0; /// Bit offset inside `backingFieldIndex` for bitfields.
	bool isBackingStorage = false; /// True for synthesized bitfield storage units (`_bf_*`).
	bool erasedPointer = false; /// True when emitted as `std.byte_pointer` in DOIR to break recursive record cycles.
}

/// Target attachment bitmask for `[[creek::attribute(targets, policy)]]` (`CK-Attr`).
enum AttrTarget : uint {
	none = 0, /// No targets allowed.
	function_ = 1u << 0, /// Function declaration or definition (`creek::target::function`).
	type_ = 1u << 1, /// `struct`, `union`, or `enum` definition (`creek::target::type`).
	field = 1u << 2, /// `struct` or `union` member field (`creek::target::field`).
	enumerator = 1u << 3, /// Enumerator constant (`creek::target::enumerator`).
	variable = 1u << 4, /// Global, static, or local variable (`creek::target::variable`).
	param = 1u << 5, /// Function parameter (`creek::target::param`).
	typeAlias = 1u << 6, /// `typedef` or `using Alias = T` (`creek::target::type_alias`).
	statement = 1u << 7, /// Statement (`creek::target::statement`).
	block = 1u << 8, /// Block expression or compound statement (`creek::target::block`).
	ns = 1u << 9, /// Namespace declaration (`creek::target::ns`).
	test = 1u << 10, /// `unittest` / `comptime unittest` block (`creek::target::test`).
	typeUse = 1u << 11, /// Declarator type-use position (`creek::target::type_use`).
	any = 0x7FFu, /// All entity targets (`function` through `test`; excludes `type_use`).
}

/// Duplicate-application policy for `[[creek::attribute(targets, policy)]]` (`CK-Attr`).
enum AttrPolicy : ubyte {
	unique = 0, /// Duplicate application on the same entity is a compile-time error (`creek::attr_policy::unique`).
	lastWins = 1, /// Later application overwrites earlier component (`creek::attr_policy::last_wins`).
	repeatable = 2, /// Active `comptime void` hooks only; invoked on every occurrence (`creek::attr_policy::repeatable`).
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

/// Descriptor for one canonical C23 type stored inside `TypeTable`.
struct CType {
	TypeKind kind = TypeKind.void_; /// Category of this type.
	RecordKind recordKind = RecordKind.struct_; /// Struct vs union for `TypeKind.record`.
	VariadicKind variadic = VariadicKind.fixed; /// Fixed vs variadic for `TypeKind.function_`.
	FunctionStage fnStage = FunctionStage.neverComptime; /// Comptime/runtime stage for `TypeKind.function_`.
	PointerQualifiers pointerQuals = PointerQualifiers.none; /// Pointee qualifiers for `TypeKind.pointer`.
	AttrSpecInfo attrSpec; /// `[[creek::attribute(...)]]` metadata when this `struct` is a Creek attribute.
	bool recordComplete = false; /// True once a struct/union definition body has been populated.
	bool recordEmitting = false; /// True while `emitRecordDoirType` is actively lowering this record's fields.
	bool isCxxClass = false; /// True when annotated with `[[creek::cxx_class]]` (MSVC `V` vs `U`).
	bool isPacked = false; /// True when annotated with `[[gnu::packed]]` / `__attribute__((packed))`.
	bool hasDedicatedParams = false; /// True for function types with attributed parameters so their DOIR parameter entities stay unshared.
	bool doirEmitted = false; /// True once any required DOIR type declaration has been emitted.
	TypeId inner = invalidType; /// Pointee, element, or function return type.
	TypeId distinctBase = invalidType; /// Underlying `TypeId` when created by `std.types.distinct_copy` (`M-Distinct`), or `invalidType`.
	size_t arraySize = 0; /// Element count for `TypeKind.array` (`0` for incomplete).
	size_t recordAlignBytes = 0; /// Explicit minimum record alignment from `alignas(...)`, or `0` for natural.
	size_t ownerNamespace = 0; /// Owning Creek namespace index (`0` = global root).
	fp.string.String tagName; /// Optional struct/union tag or type-parameter name; owned.
	fp.string.String doirName; /// DOIR type identifier (e.g. `"creek.types.c_int"` or `"_ct_ptr_5"`); owned.
	fp.dynarray.DynamicArray!FieldEntry fields; /// Member fields for `TypeKind.record`; owned.
	fp.dynarray.DynamicArray!TypeId parameters; /// Parameter types for `TypeKind.function_`; owned.
	fp.dynarray.DynamicArray!ParamStage paramStages; /// Per-parameter stage for parameterized functions; owned.
	fp.dynarray.DynamicArray!(fp.string.String) paramNames; /// DOIR parameter names for parameterized functions; owned.
}

/// Arena storing all canonical C23 types for a compilation session.
/// Release with `scope(exit) free(table)`.
struct TypeTable {
	fp.dynarray.DynamicArray!CType entries; /// Indexed by `TypeId`; slots 0..15 are builtin scalars.
	uint nextSyntheticId = 1; /// Monotonic counter for generated DOIR type names.
	bool initialized = false; /// True once builtin scalar slots are populated.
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
	static immutable TypeKind[23] kinds = [
		TypeKind.void_, TypeKind.bool_, TypeKind.char_, TypeKind.schar,
		TypeKind.uchar, TypeKind.short_, TypeKind.ushort_, TypeKind.int_,
		TypeKind.uint_, TypeKind.long_, TypeKind.ulong_, TypeKind.llong,
		TypeKind.ullong, TypeKind.int128, TypeKind.uint128, TypeKind.float_,
		TypeKind.double_, TypeKind.ldouble, TypeKind.complexFloat, TypeKind.complexDouble,
		TypeKind.complexLdouble, TypeKind.vaList, TypeKind.type_,
	];
	static immutable string[23] doirNames = [
		"creek.types.c_void", "creek.types.c_bool", "creek.types.c_char", "creek.types.c_schar",
		"creek.types.c_uchar", "creek.types.c_short", "creek.types.c_ushort", "creek.types.c_int",
		"creek.types.c_uint", "creek.types.c_long", "creek.types.c_ulong", "creek.types.c_llong",
		"creek.types.c_ullong", "creek.types.c_i128", "creek.types.c_u128", "creek.types.c_float",
		"creek.types.c_double", "creek.types.c_ldouble", "creek.types.c_complex_float", "creek.types.c_complex_double",
		"creek.types.c_complex_ldouble", "creek.types.c_va_list", "type",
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
	foreach (ref entry; fp.dynarray.slice(table.entries)) {
		fp.string.free(entry.tagName);
		fp.string.free(entry.doirName);
		foreach (ref field; fp.dynarray.slice(entry.fields))
			fp.string.free(field.name);
		fp.dynarray.free(entry.fields);
		fp.dynarray.free(entry.parameters);
		fp.dynarray.free(entry.paramStages);
		foreach (ref pname; fp.dynarray.slice(entry.paramNames))
			fp.string.free(pname);
		fp.dynarray.free(entry.paramNames);
	}
	fp.dynarray.free(table.entries);
	table = TypeTable.init;

	assert(!table.initialized, "freed type table is cleared");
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
	assert(cast(size_t) kind < 23, "builtinType requires a scalar TypeKind");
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
TypeId makePointer(ref TypeTable table, TypeId pointee, PointerQualifiers qualifiers = PointerQualifiers.none) {
	assert(table.initialized, "type table initialized");
	assert(pointee < fp.dynarray.size(table.entries), "valid pointee type");

	foreach (index, ref entry; fp.dynarray.slice(table.entries))
		if (entry.kind == TypeKind.pointer && entry.inner == pointee && entry.pointerQuals == qualifiers && entry.distinctBase == invalidType)
			return cast(TypeId) index;

	CType created;
	created.kind = TypeKind.pointer;
	created.inner = pointee;
	created.pointerQuals = qualifiers;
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
	return id;
}

/// Interns or returns the array type `element[count]`.
///
/// Params:
///   table = Target type table.
///   element = Element `TypeId`.
///   count = Number of elements (`0` for incomplete `T[]`).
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
TypeId makeArray(ref TypeTable table, TypeId element, size_t count) {
	assert(table.initialized, "type table initialized");
	assert(element < fp.dynarray.size(table.entries), "valid element type");

	foreach (index, ref entry; fp.dynarray.slice(table.entries))
		if (entry.kind == TypeKind.array && entry.inner == element && entry.arraySize == count && entry.distinctBase == invalidType)
			return cast(TypeId) index;

	CType created;
	created.kind = TypeKind.array;
	created.inner = element;
	created.arraySize = count;
	immutable id = cast(TypeId) fp.dynarray.size(table.entries);
	if (!fp.dynarray.pushBack(table.entries, created)) return invalidType;
	return id;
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
bool addRecordField(ref TypeTable table, TypeId recordId, const(char)[] fieldName, TypeId fieldType) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	assert(table.entries[recordId].kind == TypeKind.record, "target type is a record");

	FieldEntry field;
	field.fieldType = fieldType;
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
bool addBitfieldMember(ref TypeTable table, TypeId recordId, const(char)[] fieldName, TypeId fieldType, size_t backingFieldIndex, uint bitOffset, uint bitWidth) {
	assert(recordId < fp.dynarray.size(table.entries), "valid record id");
	assert(bitWidth > 0, "bitfield width must be positive");
	FieldEntry field;
	field.fieldType = fieldType;
	field.backingFieldIndex = backingFieldIndex;
	field.bitOffset = bitOffset;
	field.bitWidth = bitWidth;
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

/// Marks `recordId` as a C++ class (`[[creek::cxx_class]]`) for MSVC `V` vs `U` mangling.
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

/// Interns or returns a function type `(params...) -> returnType`.
///
/// Params:
///   table = Target type table.
///   returnType = Return `TypeId`.
///   parameters = Parameter `TypeId` slice.
///   variadic = Fixed or variadic calling convention.
///   stage = Function comptime evaluation stage (`dual`, `neverComptime`, or `alwaysComptime`).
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
TypeId makeFunction(ref TypeTable table, TypeId returnType, const(TypeId)[] parameters, VariadicKind variadic, FunctionStage stage = FunctionStage.dual) {
	assert(table.initialized, "type table initialized");
	assert(returnType < fp.dynarray.size(table.entries), "valid return type");

	immutable effectiveStage = (stage == FunctionStage.dual && (variadic == VariadicKind.variadic || parameters.length == 0))
		? FunctionStage.neverComptime
		: stage;
	foreach (index, ref entry; fp.dynarray.slice(table.entries)) {
		if (entry.kind != TypeKind.function_ || entry.inner != returnType || entry.variadic != variadic || entry.fnStage != effectiveStage || entry.distinctBase != invalidType || entry.hasDedicatedParams)
			continue;
		if (fp.dynarray.size(entry.paramStages) != 0) continue;
		if (fp.dynarray.slice(entry.parameters) == parameters)
			return cast(TypeId) index;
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
	return id;
}

/// Returns a function `TypeId` matching `fnType` but with its `fnStage` set to `stage`.
///
/// Params:
///   table = Target type table.
///   fnType = Existing `TypeKind.function_` type id.
///   stage = Target `FunctionStage`.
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
TypeId withFunctionStage(ref TypeTable table, TypeId fnType, FunctionStage stage) {
	assert(fnType < fp.dynarray.size(table.entries), "valid function type");
	const info = table.entries[fnType];
	assert(info.kind == TypeKind.function_, "expected function type");
	if (info.fnStage == stage) return fnType;
	if (fp.dynarray.size(info.paramStages) > 0)
		return makeParameterizedFunction(table, info.inner, fp.dynarray.slice(info.parameters), fp.dynarray.slice(info.paramStages), fp.dynarray.slice(info.paramNames), info.variadic, stage);
	return makeFunction(table, info.inner, fp.dynarray.slice(info.parameters), info.variadic, stage);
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
		return emitRecordAlignmentModifier(table, recordId, nameId, typeId, typesBlock, strings);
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
	created.recordComplete = source.recordComplete;
	created.isCxxClass = source.isCxxClass;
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
		fieldCopy.bitOffset = field.bitOffset;
		fieldCopy.bitWidth = field.bitWidth;
		fieldCopy.isBackingStorage = field.isBackingStorage;
		fieldCopy.erasedPointer = field.erasedPointer;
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
	if (entry.kind == TypeKind.typeParam) return true;
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.array)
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
TypeId substituteTypeParam(ref TypeTable table, TypeId id, const(char)[][] paramNames, const(TypeId)[] replacements, size_t depth = 0) {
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
	return id;
}

/// Returns the `creek.types.ct_*` always-comptime distinct wrapper type name for scalar `kind`, or empty slice if unsupported.
///
/// Params:
///   kind = Scalar `TypeKind` for a `comptime` value parameter.
///
/// Returns: DOIR type name string (e.g. `"creek.types.ct_int"`), or `""`.
///
/// Examples:
/// ---
/// assert(comptimeValueDoirName(TypeKind.int_) == "creek.types.ct_int");
/// assert(comptimeValueDoirName(TypeKind.double_) == "creek.types.ct_double");
/// ---
string comptimeValueDoirName(TypeKind kind) @safe {
	switch (kind) {
		case TypeKind.bool_: return "creek.types.ct_bool";
		case TypeKind.char_: return "creek.types.ct_char";
		case TypeKind.schar: return "creek.types.ct_schar";
		case TypeKind.uchar: return "creek.types.ct_uchar";
		case TypeKind.short_: return "creek.types.ct_short";
		case TypeKind.ushort_: return "creek.types.ct_ushort";
		case TypeKind.int_: return "creek.types.ct_int";
		case TypeKind.uint_: return "creek.types.ct_uint";
		case TypeKind.long_: return "creek.types.ct_long";
		case TypeKind.ulong_: return "creek.types.ct_ulong";
		case TypeKind.llong: return "creek.types.ct_llong";
		case TypeKind.ullong: return "creek.types.ct_ullong";
		case TypeKind.int128: return "creek.types.ct_i128";
		case TypeKind.uint128: return "creek.types.ct_u128";
		case TypeKind.float_: return "creek.types.ct_float";
		case TypeKind.double_: return "creek.types.ct_double";
		case TypeKind.ldouble: return "creek.types.ct_ldouble";
		default: return "";
	}
}


// --- C23 classification, promotion, and DOIR emission ------------------------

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
	return kind >= TypeKind.bool_ && kind <= TypeKind.uint128;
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
	return kind == TypeKind.float_ || kind == TypeKind.double_ || kind == TypeKind.ldouble;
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
		case TypeKind.void_, TypeKind.array, TypeKind.record, TypeKind.function_, TypeKind.vaList, TypeKind.type_, TypeKind.typeParam, TypeKind.doirType:
			return 0;
		case TypeKind.bool_, TypeKind.char_, TypeKind.schar, TypeKind.uchar:
			return 8;
		case TypeKind.short_, TypeKind.ushort_:
			return 16;
		case TypeKind.int_, TypeKind.uint_, TypeKind.float_:
			return 32;
		case TypeKind.long_, TypeKind.ulong_, TypeKind.llong, TypeKind.ullong, TypeKind.double_, TypeKind.pointer, TypeKind.complexFloat:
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

	immutable promotedLeft = integerPromote(table, left);
	immutable promotedRight = integerPromote(table, right);
	if (promotedLeft == promotedRight) return promotedLeft;
	immutable pLeftKind = typeOf(table, promotedLeft).kind;
	immutable pRightKind = typeOf(table, promotedRight).kind;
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
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.doirType) return 8;
	if (entry.kind == TypeKind.vaList) return 24;
	if (entry.kind == TypeKind.array)
		return (entry.arraySize == 0 ? 1 : entry.arraySize) * typeSizeBytes(table, entry.inner, depth + 1);
	if (entry.kind == TypeKind.record)
		return recordSizeBytes(table, id, depth + 1);
	return scalarBits(entry.kind) / 8;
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
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.vaList || entry.kind == TypeKind.doirType) return 8;
	if (entry.kind == TypeKind.complexFloat) return 4;
	if (entry.kind == TypeKind.complexDouble) return 8;
	if (entry.kind == TypeKind.complexLdouble || entry.kind == TypeKind.ldouble || entry.kind == TypeKind.int128 || entry.kind == TypeKind.uint128) return 16;
	if (entry.kind == TypeKind.array) return typeAlignBytes(table, entry.inner, depth + 1);
	if (entry.kind == TypeKind.record) {
		if (entry.isPacked)
			return entry.recordAlignBytes > 0 ? entry.recordAlignBytes : 1;
		size_t maxAlign = entry.recordAlignBytes > 0 ? entry.recordAlignBytes : 1;
		foreach (ref field; fp.dynarray.slice(entry.fields)) {
			if (field.bitWidth > 0) continue;
			immutable fieldAlign = typeAlignBytes(table, field.fieldType, depth + 1);
			if (fieldAlign > maxAlign) maxAlign = fieldAlign;
		}
		return maxAlign;
	}
	immutable bytes = scalarBits(entry.kind) / 8;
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
	return fp.dynarray.size(table.entries) >= 23;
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
	immutable baseName = ensureDoirType(table, table.entries[id].distinctBase, rootBlock, strings, depth);
	if (baseName == doir.core.strings.refused) return doir.core.strings.refused;
	auto name = makeSyntheticName(table, "_c_dist_");
	if (fp.string.size(name) == 0) return doir.core.strings.refused;
	immutable nameId = doir.core.strings.intern(strings, fp.string.slice(name));
	immutable typeId = doir.core.strings.intern(strings, "type");
	immutable callee = doir.core.strings.intern(strings, "std.types.distinct_copy");
	immutable doir.core.strings.StringId[1] arguments = [baseName];
	if (doir.core.builders.pushCall(rootBlock, nameId, typeId, callee, arguments[]) == ecrs.registry.invalidEntity) {
		fp.string.free(name);
		return doir.core.strings.refused;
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
	immutable countVal = table.entries[id].arraySize == 0 ? 1UL : cast(ulong) table.entries[id].arraySize;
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
	foreach (index; 0 .. fieldCount) {
		if (table.entries[id].fields[index].bitWidth > 0) {
			if (!fp.dynarray.pushBack(fieldTypeIds, doir.core.strings.unnamed))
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
		if (resolved == doir.core.strings.refused || !fp.dynarray.pushBack(fieldTypeIds, resolved))
			return doir.core.strings.refused;
	}
	immutable nameId = doir.core.strings.intern(strings, fp.string.slice(table.entries[id].doirName));
	immutable typeId = doir.core.strings.intern(strings, "type");
	auto aggBlock = doir.core.builders.pushAggregate(rootBlock, nameId, typeId);
	if (aggBlock.block == ecrs.registry.invalidEntity) return doir.core.strings.refused;
	foreach (index; 0 .. fieldCount) {
		if (table.entries[id].fields[index].bitWidth > 0) continue;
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
	if (!emitRecordModifiers(table, id, nameId, typeId, rootBlock, strings))
		return doir.core.strings.refused;
	return nameId;
}

private bool emitRecordModifiers(ref TypeTable table, TypeId id, doir.core.strings.StringId nameId, doir.core.strings.StringId typeId, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings) {
	if (table.entries[id].recordKind == RecordKind.union_) {
		immutable unionMod = doir.core.strings.intern(strings, "std.types.union");
		immutable doir.core.strings.StringId[1] arguments = [nameId];
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, unionMod, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	if (table.entries[id].isPacked) {
		immutable packedMod = doir.core.strings.intern(strings, "std.types.packed");
		immutable doir.core.strings.StringId[1] arguments = [nameId];
		if (doir.core.builders.pushCall(rootBlock, doir.core.strings.unnamed, typeId, packedMod, arguments[]) == ecrs.registry.invalidEntity)
			return false;
	}
	if (table.entries[id].recordAlignBytes > 0)
		return emitRecordAlignmentModifier(table, id, nameId, typeId, rootBlock, strings);
	return true;
}

private bool emitRecordAlignmentModifier(ref TypeTable table, TypeId id, doir.core.strings.StringId nameId, doir.core.strings.StringId typeId, ref doir.core.builders.BlockBuilder rootBlock, ref doir.core.strings.Strings strings) {
	auto alignName = makeSyntheticName(table, "_c_al_");
	if (fp.string.size(alignName) == 0) return false;
	scope(exit) fp.string.free(alignName);
	immutable alignConstId = doir.core.strings.intern(strings, fp.string.slice(alignName));
	immutable ptrSizeId = doir.core.strings.intern(strings, "std.pointer_sized");
	if (doir.core.builders.pushConstant(rootBlock, alignConstId, ptrSizeId, doir.core.components.ast.integerConstant(cast(ulong) table.entries[id].recordAlignBytes * 8UL)) == ecrs.registry.invalidEntity)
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
	if (entry.kind == TypeKind.pointer || entry.kind == TypeKind.array)
		return reachesEmittingRecord(table, entry.inner, depth + 1);
	if (entry.kind == TypeKind.function_) {
		if (reachesEmittingRecord(table, entry.inner, depth + 1)) return true;
		foreach (paramType; fp.dynarray.slice(entry.parameters))
			if (reachesEmittingRecord(table, paramType, depth + 1)) return true;
	}
	return false;
}

// bounded: `64`, LP64 struct and union layout size computation
private size_t recordSizeBytes(ref const TypeTable table, TypeId id, size_t depth) {
	const entry = &table.entries[id];
	if (!entry.recordComplete || fp.dynarray.size(entry.fields) == 0) return 0;
	size_t maxAlign = entry.recordAlignBytes > 0 ? entry.recordAlignBytes : 1;
	size_t offset = 0;
	foreach (ref field; fp.dynarray.slice(entry.fields)) {
		if (field.bitWidth > 0) continue;
		immutable fieldAlign = entry.isPacked ? 1 : typeAlignBytes(table, field.fieldType, depth);
		immutable fieldSize = typeSizeBytes(table, field.fieldType, depth);
		if (!entry.isPacked && fieldAlign > maxAlign) maxAlign = fieldAlign;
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
		if (stage == ParamStage.deducedType) {
			paramTypeId = deducedId;
		} else if (stage == ParamStage.comptime_ && table.entries[paramType].kind == TypeKind.type_) {
			paramTypeId = doir.core.strings.intern(strings, "type");
		} else if (stage == ParamStage.comptime_) {
			const ctName = comptimeValueDoirName(table.entries[paramType].kind);
			paramTypeId = ctName.length > 0
				? doir.core.strings.intern(strings, ctName)
				: ensureDoirType(table, paramType, rootBlock, strings, depth);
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
		if (paramTypeId == doir.core.strings.refused
			|| doir.core.builders.pushParameter(*rootBlock.store, fnEntity, paramNameId, paramTypeId) == ecrs.registry.invalidEntity)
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
