/// C++ ABI interop (`[[creek::cxx::*]]`), C++ references (`ref`/`rref`), split special-member validation, `[[creek::cxx::template]]` provenance, virtual dispatch & `.data.rel.ro` vtable generation, and explicit-RAII missing-`defer` static warnings (`creek.spec.md` §5.11).
module creek.emit_cxx;

static import creek.emit_attr;
static import creek.emit_expr;
static import creek.emit_lambda;
static import creek.emit_ns;
static import creek.emit_state;
static import creek.emit_types;
static import creek.types;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import parse.cst;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Extracted `[[creek::cxx::*]]` traits on a `struct` or `union` declaration.
struct CxxRecordAttrs {
	bool isClass = false; /// `[[creek::cxx::class]]` / `[[creek::cxx_class]]`.
	bool isNonTrivial = false; /// `[[creek::cxx::non_trivial]]`.
	bool hasVtable = false; /// `[[creek::cxx::vtable]]`.
	bool isMoveOnly = false; /// `[[creek::move_only]]`.
}

/// Extracted `[[creek::cxx::*]]` traits on a function or `comptime type` declaration.
/// Release with `scope(exit) freeCxxFunctionAttrs(attrs)`.
struct CxxFunctionAttrs {
	creek.types.CxxSpecialKind specialKind = creek.types.CxxSpecialKind.none; /// C++ constructor/destructor role.
	int virtualSlot = -1; /// Slot index from `[[creek::cxx::virtual(slot)]]`, or `-1`.
	bool isVirtual = false; /// True when `[[creek::cxx::virtual(slot)]]` was present.
	bool isNoexcept = false; /// True when `[[creek::cxx::noexcept]]` was present.
	bool isTemplate = false; /// True when `[[creek::cxx::template]]` was present on a `comptime type` fn.
	fp.string.String templateName; /// Optional explicit `"Name"` from `[[creek::cxx::template("Name")]]`; owned.
}

/// Outcome of resolving a built-in pointer reference attribute (`[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]`).
enum RefAttrOutcome : ubyte {
	notRefAttr = 0, /// Token is not a built-in C++ reference attribute.
	matched = 1, /// Token matched `ref` or `rref` and populated `refKindOut`.
	failed = 2, /// Token matched a reference attribute but had invalid arguments or target.
}

/// Outcome of converting a call argument for a C++ reference parameter.
enum RefConvertOutcome : ubyte {
	notRef = 0, /// Target parameter is not a `[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]` type.
	matched = 1, /// Successfully converted and wrote DOIR value name to `outName`.
	failed = 2, /// Target is a C++ reference and argument failed validation (error emitted).
}

/// Access syntax used at a virtual method call site (`obj.m(...)` vs `ptr->m(...)`).
enum VirtualAccessKind : ubyte {
	dot = 0, /// Value receiver (`obj.m(...)`).
	arrow = 1, /// Pointer receiver (`ptr->m(...)`).
}

/// Outcome of attempting dynamic vtable dispatch for a `[[creek::cxx::virtual(slot)]]` call.
enum VirtualDispatchOutcome : ubyte {
	notVirtual = 0, /// Callee is not a virtual method.
	matched = 1, /// Emitted indirect vtable call and stored result in `resultOut`.
	failed = 2, /// Error emitted while lowering the virtual call.
}

/// Scope-exit kind passed to `checkRaiiLocalsOnScopeExit`.
enum RaiiExitKind : ubyte {
	normal = 0, /// Reaching the end of a lexical block normally.
	earlyExit = 1, /// Exiting via `return`, `break`, `continue`, or `goto`.
}

/// Bitwise copy vs assignment classification for `warnBitwiseRaiiCopyOrAssign`.
enum RaiiCopyKind : ubyte {
	copyInit = 0, /// Local variable initialization (`T b = a;`).
	assignment = 1, /// Assignment expression (`a = b;`).
}

/// Branch control shape for `mergeRaiiBranchStates`.
enum RaiiBranchShape : ubyte {
	ifOnly = 0, /// `if (cond) thenBranch` without `else`.
	ifElse = 1, /// `if (cond) thenBranch else elseBranch`.
}

/// Suppression mode for `trackRaiiLocal` (`[[maybe_unused]]` discharges missing-`defer` warning).
enum RaiiTrackMode : ubyte {
	tracked = 0, /// Track normally and warn if not destroyed before scope exit.
	suppressed = 1, /// Explicitly marked `[[maybe_unused]]`; do not warn.
}

/// Releases owned buffers inside `attrs`.
///
/// Params:
///   attrs = `CxxFunctionAttrs` instance to free.
///
/// Examples:
/// ---
/// CxxFunctionAttrs attrs;
/// freeCxxFunctionAttrs(attrs);
/// assert(!attrs.isVirtual);
/// ---
void freeCxxFunctionAttrs(ref CxxFunctionAttrs attrs) {
	fp.string.free(attrs.templateName);
	attrs = CxxFunctionAttrs.init;
}


// --- public API: `[[creek::cxx::*]]` normalization & extraction --------------

/// Normalizes a `creek::*` or namespace-aliased (`namespace cxx = creek::cxx; [[cxx::...]]`) attribute token to the suffix after `creek::`.
///
/// Params:
///   state = Emitter state holding active namespace aliases.
///   rawToken = Raw attribute token text (with or without leading `::`).
///   leafOut = Receives normalized suffix after `creek::` (e.g. `"cxx::destructor"`).
///
/// Returns: True if `rawToken` refers to a built-in `creek::` or `creek::cxx::` attribute, or false otherwise.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import fp.string;
/// creek.emit_state.EmitState state;
/// fp.string.String leaf;
/// scope(exit) fp.string.free(leaf);
/// assert(normalizeBuiltinCreekAttr(state, "creek::cxx::destructor", leaf));
/// assert(fp.string.slice(leaf) == "cxx::destructor");
/// ---
bool normalizeBuiltinCreekAttr(ref const creek.emit_state.EmitState state, const(char)[] rawToken, ref fp.string.String leafOut) {
	fp.string.free(leafOut);
	const clean = fp.string.startsWith(rawToken, "::") ? rawToken[2 .. $] : rawToken;
	if (fp.string.startsWith(clean, "creek::")) {
		const copy = fp.string.clone(clean["creek::".length .. $]);
		if (copy.isNull) return false;
		leafOut = cast(fp.string.String) copy.get;
		return true;
	}
	size_t lastSep = findLastDoubleColon(clean);
	if (lastSep == fp.pointer.notFound || fp.dynarray.size(state.namespaces) == 0) return false;
	const prefix = clean[0 .. lastSep];
	const leaf = clean[lastSep + 2 .. $];
	immutable nsIndex = creek.emit_ns.resolveStaticNamespacePath(state, prefix);
	if (nsIndex == fp.pointer.notFound || nsIndex >= fp.dynarray.size(state.namespaces)) return false;
	const fullPath = fp.string.slice(state.namespaces[nsIndex].fullPath);
	if (fullPath == "creek") {
		const copy = fp.string.clone(leaf);
		if (copy.isNull) return false;
		leafOut = cast(fp.string.String) copy.get;
		return true;
	}
	if (fullPath == "creek::cxx") {
		if (!fp.string.append(leafOut, "cxx::", leaf)) return false;
		return true;
	}
	return false;
}

/// Extracts `[[creek::cxx::class]]`, `[[creek::cxx::non_trivial]]`, and `[[creek::cxx::vtable]]` from `rawAttrs`.
///
/// Params:
///   state = Emitter state for diagnostics and namespace alias resolution.
///   rawAttrs = Collected raw attributes on a `struct` / `union` declaration.
///   attrsOut = Populated with extracted record traits.
///
/// Returns: True on success, or false on malformed arguments.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// CxxRecordAttrs attrs;
/// assert(extractCxxRecordAttrs(state, null, attrs));
/// assert(!attrs.isClass);
/// ---
bool extractCxxRecordAttrs(ref creek.emit_state.EmitState state, const(creek.emit_attr.RawAttribute)[] rawAttrs, ref CxxRecordAttrs attrsOut) {
	attrsOut = CxxRecordAttrs.init;
	foreach (ref item; rawAttrs) {
		fp.string.String leaf;
		scope(exit) fp.string.free(leaf);
		if (!normalizeBuiltinCreekAttr(state, fp.string.slice(item.token), leaf)) continue;
		const name = fp.string.slice(leaf);
		if (name == "cxx::class") {
			if (item.hasArgs) return creek.emit_state.failEmit(state, "`[[creek::cxx::class]]` takes no arguments");
			attrsOut.isClass = true;
		} else if (name == "cxx::non_trivial") {
			if (item.hasArgs) return creek.emit_state.failEmit(state, "`[[creek::cxx::non_trivial]]` takes no arguments");
			attrsOut.isNonTrivial = true;
		} else if (name == "cxx::vtable") {
			if (item.hasArgs) return creek.emit_state.failEmit(state, "`[[creek::cxx::vtable]]` takes no arguments");
			attrsOut.hasVtable = true;
		} else if (name == "move_only") {
			if (item.hasArgs) return creek.emit_state.failEmit(state, "`[[creek::move_only]]` takes no arguments");
			attrsOut.isMoveOnly = true;
		}
	}
	return true;
}

/// Extracts `[[creek::cxx::constructor|copy_constructor|move_constructor|destructor|virtual|noexcept|template]]` from `rawAttrs`.
///
/// Params:
///   state = Emitter state for diagnostics and namespace alias resolution.
///   rawAttrs = Collected raw attributes on a function declaration.
///   attrsOut = Populated with extracted function traits (release with `freeCxxFunctionAttrs`).
///
/// Returns: True on success, or false on conflicting or malformed attributes.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// CxxFunctionAttrs attrs;
/// scope(exit) freeCxxFunctionAttrs(attrs);
/// assert(extractCxxFunctionAttrs(state, null, attrs));
/// assert(attrs.specialKind == creek.types.CxxSpecialKind.none);
/// ---
bool extractCxxFunctionAttrs(ref creek.emit_state.EmitState state, const(creek.emit_attr.RawAttribute)[] rawAttrs, ref CxxFunctionAttrs attrsOut) {
	freeCxxFunctionAttrs(attrsOut);
	foreach (ref item; rawAttrs) {
		fp.string.String leaf;
		scope(exit) fp.string.free(leaf);
		if (!normalizeBuiltinCreekAttr(state, fp.string.slice(item.token), leaf)) continue;
		if (!applyOneCxxFunctionAttr(state, fp.string.slice(leaf), fp.string.slice(item.argsText), item.hasArgs, attrsOut))
			return false;
	}
	return true;
}

/// Resolves `[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]` (or aliased `cxx::reference`) on a pointer type-use node.
///
/// Params:
///   state = Emitter state.
///   rawToken = Raw attribute token text.
///   baseType = Pointer `TypeId` being annotated.
///   refKindOut = Receives `RefKind.lvalueRef` or `RefKind.rvalueRef` on match.
///   argsText = Raw argument text inside `(...)` if present (must be empty).
///
/// Returns: `RefAttrOutcome.matched`, `RefAttrOutcome.notRefAttr`, or `RefAttrOutcome.failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// creek.types.RefKind refKind = creek.types.RefKind.pointer;
/// assert(resolveCxxPointerRefAttr(state, "nodiscard", creek.types.invalidType, refKind) == RefAttrOutcome.notRefAttr);
/// ---
RefAttrOutcome resolveCxxPointerRefAttr(ref creek.emit_state.EmitState state, const(char)[] rawToken, creek.types.TypeId baseType, ref creek.types.RefKind refKindOut, const(char)[] argsText = "") {
	fp.string.String leaf;
	scope(exit) fp.string.free(leaf);
	if (!normalizeBuiltinCreekAttr(state, rawToken, leaf)) return RefAttrOutcome.notRefAttr;
	const name = fp.string.slice(leaf);
	creek.types.RefKind kind = creek.types.RefKind.pointer;
	if (name == "cxx::reference") kind = creek.types.RefKind.lvalueRef;
	else if (name == "cxx::rvalue_reference") kind = creek.types.RefKind.rvalueRef;
	else return RefAttrOutcome.notRefAttr;

	if (argsText.length > 0) {
		cast(void) creek.emit_state.failEmit(state, "`[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]` take no arguments");
		return RefAttrOutcome.failed;
	}
	if (baseType == creek.types.invalidType || creek.types.typeOf(*state.types, baseType).kind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "`[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]` may only annotate pointer types (`T *`)");
		return RefAttrOutcome.failed;
	}
	refKindOut = kind;
	return RefAttrOutcome.matched;
}

/// Returns true when `rawAttrs` contains `[[maybe_unused]]` or `[[gnu::unused]]`.
///
/// Params:
///   rawAttrs = Collected declaration attributes.
///
/// Returns: True when unused/RAII suppression attribute is present.
///
/// Examples:
/// ---
/// assert(!hasMaybeUnusedAttr(null));
/// ---
bool hasMaybeUnusedAttr(const(creek.emit_attr.RawAttribute)[] rawAttrs) @safe {
	foreach (ref item; rawAttrs) {
		const token = fp.string.slice(item.token);
		if (token == "maybe_unused" || token == "__maybe_unused__" || token == "gnu::unused" || token == "unused")
			return true;
	}
	return false;
}


// --- public API: special member validation & DOIR ABI stamping ---------------

/// Validates a `[[creek::cxx::constructor|copy_constructor|move_constructor|destructor]]` signature and stamps C++ ABI flags onto `ownerRecord`.
///
/// Params:
///   state = Emitter state.
///   specialKind = C++ special member role.
///   ownerRecord = Owning `TypeKind.record` type id (`invalidType` triggers diagnostic).
///   fnType = Declared function `TypeId`.
///   cName = Creek function name (saved on `ownerRecord` for destructor diagnostics).
///
/// Returns: True on valid signature, or false on diagnostic error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// assert(validateCxxSpecialMember(state, creek.types.CxxSpecialKind.none, creek.types.invalidType, creek.types.invalidType, ""));
/// ---
bool validateCxxSpecialMember(ref creek.emit_state.EmitState state, creek.types.CxxSpecialKind specialKind, creek.types.TypeId ownerRecord, creek.types.TypeId fnType, const(char)[] cName) @trusted {
	if (specialKind == creek.types.CxxSpecialKind.none) return true;
	if (ownerRecord == creek.types.invalidType || creek.types.typeOf(*state.types, ownerRecord).kind != creek.types.TypeKind.record)
		return creek.emit_state.failEmit(state, "`[[creek::cxx::constructor|copy_constructor|move_constructor|destructor]]` must belong to a `struct` or `union`");
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	if (creek.types.typeOf(*state.types, fnInfo.inner).kind != creek.types.TypeKind.void_)
		return creek.emit_state.failEmit(state, "C++ constructor and destructor functions must return `void`");

	fp.dynarray.DynamicArray!(creek.types.TypeId) rtParams;
	scope(exit) fp.dynarray.free(rtParams);
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage == creek.types.ParamStage.runtime_)
			cast(void) fp.dynarray.pushBack(rtParams, fnInfo.parameters[index]);
	}
	const runtimeSlice = fp.dynarray.slice(rtParams);
	if (!validateSpecialReceiver(state, ownerRecord, runtimeSlice)) return false;
	if (!validateSpecialExtraParams(state, specialKind, ownerRecord, runtimeSlice)) return false;

	creek.types.markRecordCxxSpecial(*state.types, ownerRecord, specialKind, cName);
	return stampRecordCxxAbiFlags(state, ownerRecord);
}

/// Stamps `creek.cxx.mark_user_ctor` and `creek.cxx.mark_non_trivial` onto `recordId` in DOIR when the record type is already emitted.
///
/// Params:
///   state = Emitter state.
///   recordId = Target `TypeKind.record` type id.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// assert(stampRecordCxxAbiFlags(state, creek.types.invalidType));
/// ---
bool stampRecordCxxAbiFlags(ref creek.emit_state.EmitState state, creek.types.TypeId recordId) @trusted {
	if (recordId == creek.types.invalidType || state.types is null) return true;
	const rec = &creek.types.typeOf(*state.types, recordId);
	if (!rec.doirEmitted || fp.string.size(rec.doirName) == 0) return true;
	immutable recDoir = doir.core.strings.intern(*state.strings, fp.string.slice(rec.doirName));
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable doir.core.strings.StringId[1] arguments = [recDoir];
	if (rec.hasCxxUserCtor) {
		if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "creek.cxx.mark_user_ctor"), arguments[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory stamping `creek.cxx.mark_user_ctor`");
	}
	if (rec.hasCxxNonTrivial) {
		if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "creek.cxx.mark_non_trivial"), arguments[]) == ecrs.registry.invalidEntity)
			return creek.emit_state.failEmit(state, "out of memory stamping `creek.cxx.mark_non_trivial`");
	}
	return true;
}

/// Returns true when `specialKind` is a C++ constructor (`constructor`, `copyConstructor`, or `moveConstructor`).
///
/// Params:
///   specialKind = C++ special-member classification.
///
/// Returns: True for constructor kinds.
///
/// Examples:
/// ---
/// static import creek.types;
/// assert(isCxxConstructor(creek.types.CxxSpecialKind.constructor));
/// assert(!isCxxConstructor(creek.types.CxxSpecialKind.destructor));
/// ---
bool isCxxConstructor(creek.types.CxxSpecialKind specialKind) @safe {
	return specialKind == creek.types.CxxSpecialKind.constructor
		|| specialKind == creek.types.CxxSpecialKind.copyConstructor
		|| specialKind == creek.types.CxxSpecialKind.moveConstructor;
}

/// Returns the DOIR function type name for `fnType`, substituting `Self *` as the DOIR return type for C++ constructors so MSVC x64 returns `this` in `rax`.
///
/// Params:
///   state = Emitter state.
///   fnType = Canonical Creek function `TypeId`.
///   specialKind = C++ special-member role.
///
/// Returns: Interned DOIR function type name, or `doir.core.strings.refused` on failure.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(ensureCxxSpecialFnDoirType(state, creek.types.invalidType, creek.types.CxxSpecialKind.none) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId ensureCxxSpecialFnDoirType(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, creek.types.CxxSpecialKind specialKind) @trusted {
	if (fnType == creek.types.invalidType || state.types is null) return doir.core.strings.refused;
	creek.types.TypeId effectiveType = fnType;
	if (isCxxConstructor(specialKind)) {
		const fnInfo = &creek.types.typeOf(*state.types, fnType);
		if (fnInfo.kind == creek.types.TypeKind.function_) {
			foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
				immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
				if (stage == creek.types.ParamStage.runtime_) {
					immutable selfPtrType = fnInfo.parameters[index];
					immutable ctorFn = creek.types.withReturnType(*state.types, fnType, selfPtrType);
					if (ctorFn != creek.types.invalidType) effectiveType = ctorFn;
					break;
				}
			}
		}
	}
	return creek.types.ensureDoirType(*state.types, effectiveType, state.typesBlock, *state.strings);
}

/// Unwraps a `[[creek::cxx::reference]]` return type to its pointee type `T` for side-effect-free expression type inference.
///
/// Params:
///   types = Session type table.
///   retType = Inferred function return `TypeId`.
///
/// Returns: Pointee type `T` if `retType` is `T * [[creek::cxx::reference]]`, otherwise `retType`.
///
/// Examples:
/// ---
/// static import creek.types;
/// creek.types.TypeTable types;
/// scope(exit) creek.types.free(types);
/// assert(creek.types.initialize(types));
/// immutable intId = creek.types.builtinType(types, creek.types.TypeKind.int_);
/// immutable refId = creek.types.makePointer(types, intId, creek.types.PointerQualifiers.none, creek.types.RefKind.lvalueRef);
/// assert(unwrapCxxRefReturnType(types, refId) == intId);
/// ---
creek.types.TypeId unwrapCxxRefReturnType(ref const creek.types.TypeTable types, creek.types.TypeId retType) {
	if (retType == creek.types.invalidType) return retType;
	const info = &creek.types.typeOf(types, retType);
	if (info.kind == creek.types.TypeKind.pointer && info.refKind == creek.types.RefKind.lvalueRef)
		return info.inner;
	return retType;
}

/// Returns the DOIR call return type for invoking `fnType` with C++ special-member role `specialKind` (`Self *` for constructors, else normal return type).
///
/// Params:
///   state = Emitter state.
///   fnType = Called Creek function `TypeId`.
///   specialKind = Callee's C++ special-member role.
///
/// Returns: Interned DOIR return type name for `doir.core.builders.pushCall`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(callDoirReturnType(state, creek.types.invalidType, creek.types.CxxSpecialKind.none) == doir.core.strings.refused);
/// ---
doir.core.strings.StringId callDoirReturnType(ref creek.emit_state.EmitState state, creek.types.TypeId fnType, creek.types.CxxSpecialKind specialKind) @trusted {
	if (fnType == creek.types.invalidType || state.types is null) return doir.core.strings.refused;
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	if (isCxxConstructor(specialKind)) {
		foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
			immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
			if (stage == creek.types.ParamStage.runtime_)
				return creek.emit_state.emitTypeName(state, fnInfo.parameters[index]);
		}
	}
	immutable retType = fnInfo.inner;
	if (creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_)
		return doir.core.strings.intern(*state.strings, "void");
	return creek.emit_state.emitTypeName(state, retType);
}

/// Stamps `std.symbols.mark_no_unwind` or `creek.cxx.mark_member` onto a DOIR function declaration (`[[creek::cxx::noexcept]]` / member ABI).
///
/// Params:
///   state = Emitter state.
///   fnDoirId = Interned DOIR function name.
///   markCallee = DOIR modifier path (`"std.symbols.mark_no_unwind"` or `"creek.cxx.mark_member"`).
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(emitFunctionFlagMark(state, doir.core.strings.unnamed, "std.symbols.mark_no_unwind"));
/// ---
bool emitFunctionFlagMark(ref creek.emit_state.EmitState state, doir.core.strings.StringId fnDoirId, const(char)[] markCallee) @trusted {
	if (fnDoirId == doir.core.strings.unnamed || state.store is null) return true;
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	immutable doir.core.strings.StringId[1] arguments = [fnDoirId];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, markCallee), arguments[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory marking C++ function flag in DOIR");
	return true;
}


// --- public API: C++ reference call conversion, lvalue return & builtins -----

/// Converts a raw call argument to a `[[creek::cxx::reference]]` or `[[creek::cxx::rvalue_reference]]` parameter (auto-address-of for lvalues, temp spill for `const T&`, reject `nullptr` and silent moves).
///
/// Params:
///   state = Emitter state.
///   rawArg = Unevaluated lvalue or rvalue argument expression.
///   targetType = Expected parameter `TypeId`.
///   outDoirName = Receives converted DOIR pointer name on `RefConvertOutcome.matched`.
///   argNode = Optional argument CST node for move-out RAII local tracking.
///
/// Returns: `RefConvertOutcome.matched`, `RefConvertOutcome.notRef`, or `RefConvertOutcome.failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue value;
/// doir.core.strings.StringId outId = doir.core.strings.unnamed;
/// assert(tryConvertArgForCxxRef(state, value, creek.types.invalidType, outId) == RefConvertOutcome.notRef);
/// ---
RefConvertOutcome tryConvertArgForCxxRef(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawArg, creek.types.TypeId targetType, ref doir.core.strings.StringId outDoirName, ecrs.registry.EntityId argNode = ecrs.registry.invalidEntity) @trusted {
	if (targetType == creek.types.invalidType || state.types is null) return RefConvertOutcome.notRef;
	const targetInfo = &creek.types.typeOf(*state.types, targetType);
	if (targetInfo.kind != creek.types.TypeKind.pointer || targetInfo.refKind == creek.types.RefKind.pointer)
		return RefConvertOutcome.notRef;

	if (argNode != ecrs.registry.invalidEntity) {
		const rawArgText = creek.emit_types.cstTrimmedText(state, argNode);
		if (rawArgText == "nullptr" || rawArgText == "NULL") {
			cast(void) creek.emit_state.failEmit(state, "cannot bind `nullptr` to C++ reference parameter (`[[creek::cxx::reference]]` / `[[creek::cxx::rvalue_reference]]`)");
			return RefConvertOutcome.failed;
		}
	}
	immutable paramConst = (cast(ubyte) targetInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	if (creek.types.typeOf(*state.types, rawArg.typeId).kind == creek.types.TypeKind.pointer)
		return convertPointerToCxxRef(state, rawArg, targetType, targetInfo.refKind, paramConst, argNode, outDoirName);

	if (targetInfo.refKind == creek.types.RefKind.rvalueRef) {
		cast(void) creek.emit_state.failEmit(state, "cannot bind value directly to `[[creek::cxx::rvalue_reference]]` parameter; pass `&x` or `creek::move(&x)`");
		return RefConvertOutcome.failed;
	}
	if (rawArg.isLvalue && rawArg.typeId == targetInfo.inner) {
		if (rawArg.isConst && !paramConst) {
			cast(void) creek.emit_state.failEmit(state, "cannot bind `const` lvalue to mutable `[[creek::cxx::reference]]` parameter");
			return RefConvertOutcome.failed;
		}
		outDoirName = rawArg.doirName;
		return RefConvertOutcome.matched;
	}
	if (!paramConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot bind rvalue temporary to mutable `[[creek::cxx::reference]]` parameter");
		return RefConvertOutcome.failed;
	}
	return spillRvalueForConstRef(state, rawArg, targetInfo.inner, targetType, outDoirName);
}

/// Converts a call argument targeting a by-value `[[creek::cxx::non_trivial]]` record parameter (Law 2: rejects plain lvalue copy; accepts `creek::move(&x)` or fresh rvalues via `std.move` and queues caller-side destruction).
///
/// Params:
///   state = Emitter state.
///   rawArg = Unevaluated lvalue or rvalue argument expression.
///   targetType = Expected parameter `TypeId`.
///   outDoirName = Receives the moved DOIR value binding on `RefConvertOutcome.matched`.
///
/// Returns: `RefConvertOutcome.matched`, `RefConvertOutcome.notRef` when `targetType` is not a `non_trivial` record, or `RefConvertOutcome.failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue value;
/// doir.core.strings.StringId outId = doir.core.strings.unnamed;
/// assert(tryConvertArgForNonTrivialByVal(state, value, creek.types.invalidType, outId) == RefConvertOutcome.notRef);
/// ---
RefConvertOutcome tryConvertArgForNonTrivialByVal(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawArg, creek.types.TypeId targetType, ref doir.core.strings.StringId outDoirName) @trusted {
	if (targetType == creek.types.invalidType || state.types is null || !rawArg.valid) return RefConvertOutcome.notRef;
	const targetInfo = &creek.types.typeOf(*state.types, targetType);
	if (targetInfo.kind != creek.types.TypeKind.record || (!targetInfo.hasCxxNonTrivial && !targetInfo.isMoveOnly))
		return RefConvertOutcome.notRef;

	const srcInfo = &creek.types.typeOf(*state.types, rawArg.typeId);
	immutable targetDoir = creek.emit_state.emitTypeName(state, targetType);
	if (srcInfo.kind == creek.types.TypeKind.pointer && srcInfo.refKind == creek.types.RefKind.rvalueRef && srcInfo.inner == targetType) {
		if ((cast(ubyte) srcInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0) {
			cast(void) creek.emit_state.failEmit(state, "cannot move from `const` object into by-value parameter");
			return RefConvertOutcome.failed;
		}
		immutable ptrVal = rawArg.isLvalue ? creek.emit_expr.toRvalue(state, rawArg).doirName : rawArg.doirName;
		immutable loaded = creek.emit_state.emitUnaryCall(state, targetDoir, "std.pointers.load", ptrVal);
		immutable moved = loaded != doir.core.strings.refused ? creek.emit_state.emitUnaryCall(state, targetDoir, "std.move", loaded) : doir.core.strings.refused;
		if (moved == doir.core.strings.refused) return RefConvertOutcome.failed;
		if (fp.string.size(targetInfo.cxxDestructorName) == 0) {
			outDoirName = moved;
			return RefConvertOutcome.matched;
		}
		return stageNonTrivialCallSlot(state, targetType, targetDoir, moved, outDoirName);
	}
	if (rawArg.isLvalue && rawArg.typeId == targetType) {
		const message = targetInfo.isMoveOnly
			? "cannot copy `[[creek::move_only]]` value; pass `creek::move(&x)` to transfer ownership"
			: "cannot pass `[[creek::cxx::non_trivial]]` value by plain copy (Law 2); pass `creek::move(&x)` to transfer ownership";
		cast(void) creek.emit_state.failEmit(state, message);
		return RefConvertOutcome.failed;
	}
	if (!rawArg.isLvalue && rawArg.typeId == targetType) {
		if (fp.string.size(targetInfo.cxxDestructorName) == 0) {
			outDoirName = rawArg.doirName;
			return RefConvertOutcome.matched;
		}
		return stageNonTrivialCallSlot(state, targetType, targetDoir, rawArg.doirName, outDoirName);
	}
	return RefConvertOutcome.notRef;
}

private RefConvertOutcome stageNonTrivialCallSlot(ref creek.emit_state.EmitState state, creek.types.TypeId targetType, doir.core.strings.StringId targetDoir, doir.core.strings.StringId valueName, ref doir.core.strings.StringId outDoirName) @trusted {
	immutable slotPtrDoir = creek.emit_state.emitTypeName(state, creek.types.makePointer(*state.types, targetType));
	immutable slotPtr = creek.emit_state.emitUnaryCall(state, slotPtrDoir, "std.stack.allocate", targetDoir);
	if (slotPtr == doir.core.strings.refused || creek.emit_state.emitBinaryCall(state, targetDoir, "std.pointers.store", slotPtr, valueName) == doir.core.strings.refused)
		return RefConvertOutcome.failed;
	immutable loaded = creek.emit_state.emitUnaryCall(state, targetDoir, "std.pointers.load", slotPtr);
	if (loaded == doir.core.strings.refused) return RefConvertOutcome.failed;
	if (!fp.dynarray.pushBack(state.pendingCallDtors, creek.emit_state.NonTrivialDtorCleanup(slotPtr, targetType)))
		return RefConvertOutcome.failed;
	outDoirName = loaded;
	return RefConvertOutcome.matched;
}

/// Drops any queued caller-side destructor entries above `dtorMark` without emitting calls (used on early-return error paths).
///
/// Params:
///   state = Emitter state.
///   dtorMark = Saved length of `state.pendingCallDtors`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// discardPendingNonTrivialDtors(state, 0);
/// ---
void discardPendingNonTrivialDtors(ref creek.emit_state.EmitState state, size_t dtorMark) {
	immutable currentLen = fp.dynarray.size(state.pendingCallDtors);
	if (currentLen > dtorMark)
		cast(void) fp.dynarray.removeLast(state.pendingCallDtors, currentLen - dtorMark);
}

/// Emits target-guarded (`!machine.cxx_abi.callee_destroys_params`) caller-side destructor calls for any `[[creek::cxx::non_trivial]]` by-value arguments queued since `dtorMark`.
///
/// Params:
///   state = Emitter state.
///   dtorMark = Saved length of `state.pendingCallDtors` before argument emission.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(flushPendingNonTrivialDtors(state, 0));
/// ---
bool flushPendingNonTrivialDtors(ref creek.emit_state.EmitState state, size_t dtorMark) @trusted {
	immutable currentLen = fp.dynarray.size(state.pendingCallDtors);
	if (currentLen <= dtorMark) return true;
	fp.dynarray.DynamicArray!(creek.emit_state.NonTrivialDtorCleanup) pending;
	scope(exit) fp.dynarray.free(pending);
	foreach (index; dtorMark .. currentLen) {
		if (!fp.dynarray.pushBack(pending, state.pendingCallDtors[index]))
			return creek.emit_state.failEmit(state, "out of memory flushing caller-side C++ destructors");
	}
	cast(void) fp.dynarray.removeLast(state.pendingCallDtors, currentLen - dtorMark);
	for (size_t index = fp.dynarray.size(pending); index > 0; --index) {
		immutable item = pending[index - 1];
		if (!emitOneCallerSideDtor(state, item.slotPtr, item.recordType))
			return false;
	}
	return true;
}

private creek.emit_state.SymbolEntry* findRecordDestructorSymbol(ref creek.emit_state.EmitState state, creek.types.TypeId recordType) {
	const rec = &creek.types.typeOf(*state.types, recordType);
	const dtorName = fp.string.slice(rec.cxxDestructorName);
	if (dtorName.length == 0) return null;
	immutable typeNs = creek.emit_state.lookupTypeNamespace(state, recordType);
	if (typeNs != 0 && typeNs < fp.dynarray.size(state.namespaces)) {
		foreach (ref sym; fp.dynarray.slice(state.namespaces[typeNs].symbols)) {
			if (sym.cxxSpecialKind == creek.types.CxxSpecialKind.destructor && fp.string.slice(sym.name) == dtorName)
				return &sym;
		}
	}
	return creek.emit_state.lookupSymbol(state, dtorName);
}

private bool emitOneCallerSideDtor(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotPtr, creek.types.TypeId recordType) @trusted {
	auto dtorSym = findRecordDestructorSymbol(state, recordType);
	if (dtorSym is null) return true;
	if (!creek.emit_state.materializeExternSymbol(state, *dtorSym)) return false;
	const dtorText = fp.string.size(dtorSym.rootDoirName) > 0 ? fp.string.slice(dtorSym.rootDoirName) : fp.string.slice(dtorSym.doirName);
	if (dtorText.length == 0) return true;

	immutable zeroConst = creek.emit_state.freshName(state, "_ntd_z_");
	immutable condName = creek.emit_state.freshName(state, "_ntd_c_");
	immutable yesName = creek.emit_state.freshName(state, "_ntd_y_");
	immutable noName = creek.emit_state.freshName(state, "_ntd_n_");
	immutable u64Id = doir.core.strings.intern(*state.strings, "compiler.u64");
	immutable u1Id = doir.core.strings.intern(*state.strings, "std.u1");
	immutable blockId = doir.core.strings.intern(*state.strings, "block");
	immutable voidId = doir.core.strings.intern(*state.strings, "void");
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	if (doir.core.builders.pushConstant(state.activeBlock, zeroConst, u64Id, doir.core.components.ast.integerConstant(0UL)) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting caller-side destructor guard");
	immutable doir.core.strings.StringId[2] eqArgs = [doir.core.strings.intern(*state.strings, "machine.cxx_abi.callee_destroys_params"), zeroConst];
	if (doir.core.builders.pushCall(state.activeBlock, condName, u1Id, doir.core.strings.intern(*state.strings, "std.integer.is_equal"), eqArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting caller-side destructor condition");
	auto yesBlk = doir.core.builders.pushBlock(state.activeBlock, yesName, blockId);
	auto noBlk = doir.core.builders.pushBlock(state.activeBlock, noName, blockId);
	if (yesBlk.block == ecrs.registry.invalidEntity || noBlk.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting caller-side destructor blocks");
	immutable doir.core.strings.StringId[1] dtorArgs = [slotPtr];
	immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
	immutable blockRes = doir.core.strings.intern(*state.strings, "std.block_result");
	if (doir.core.builders.pushCall(yesBlk, doir.core.strings.unnamed, voidId, doir.core.strings.intern(*state.strings, dtorText), dtorArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(yesBlk, doir.core.strings.unnamed, infer, blockRes, nothingArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(noBlk, doir.core.strings.unnamed, infer, blockRes, nothingArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting caller-side destructor body");
	immutable doir.core.strings.StringId[3] ifArgs = [condName, yesName, noName];
	if (doir.core.builders.pushCall(state.activeBlock, doir.core.strings.unnamed, voidId, doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting caller-side destructor dispatch");
	return true;
}

/// Converts a call result whose return type is `T * [[creek::cxx::reference]]` into an addressable Creek lvalue (`v.at(i) = 5;`).
///
/// Params:
///   state = Emitter state.
///   callResult = Emitted call result value.
///
/// Returns: Lvalue `EmittedValue` of pointee type `T` when `callResult` returns `RefKind.lvalueRef`, otherwise `callResult` unchanged.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.EmittedValue result;
/// assert(!applyCxxRefReturn(state, result).valid);
/// ---
creek.emit_state.EmittedValue applyCxxRefReturn(ref const creek.emit_state.EmitState state, const creek.emit_state.EmittedValue callResult) {
	if (!callResult.valid || callResult.isLvalue || callResult.typeId == creek.types.invalidType || state.types is null)
		return callResult;
	const retInfo = &creek.types.typeOf(*state.types, callResult.typeId);
	if (retInfo.kind != creek.types.TypeKind.pointer || retInfo.refKind != creek.types.RefKind.lvalueRef)
		return callResult;
	immutable pointeeConst = (cast(ubyte) retInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	immutable pointeeVol = (cast(ubyte) retInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.volatile_) != 0;
	auto lval = creek.emit_state.EmittedValue(callResult.doirName, retInfo.inner, true, false, true, pointeeVol, false);
	lval.isConst = pointeeConst;
	return lval;
}

/// Lowers `creek::move(&x)` into a `T * [[creek::cxx::rvalue_reference]]` value and marks local `x` as ownership-transferred for RAII tracking.
///
/// Params:
///   state = Emitter state.
///   argNodes = Call argument CST nodes (must have length 1 and evaluate to a pointer `&x`).
///   depth = Recursion depth counter.
///
/// Returns: Emitted `T * [[creek::cxx::rvalue_reference]]` value, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!emitCreekMoveBuiltin(state, null, 0).valid);
/// ---
creek.emit_state.EmittedValue emitCreekMoveBuiltin(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	if (argNodes.length != 1) {
		cast(void) creek.emit_state.failEmit(state, "`creek::move` expects exactly 1 pointer argument (`creek::move(&x)`)");
		return creek.emit_state.EmittedValue.init;
	}
	immutable rawArg = creek.emit_expr.emitExpression(state, argNodes[0], depth + 1);
	if (!rawArg.valid) return creek.emit_state.EmittedValue.init;

	const argInfo = &creek.types.typeOf(*state.types, rawArg.typeId);
	if (argInfo.kind != creek.types.TypeKind.pointer) {
		cast(void) creek.emit_state.failEmit(state, "`creek::move` requires a pointer `&x` (use `creek::move(&x)`)");
		return creek.emit_state.EmittedValue.init;
	}
	markRaiiTransferredFromExprNode(state, argNodes[0]);
	const movedName = extractLocalIdentFromTarget(state, argNodes[0]);
	if (movedName.length > 0) {
		if (auto movedSym = creek.emit_state.lookupSymbol(state, movedName)) {
			if (movedSym.kind == creek.emit_state.SymbolKind.localSlot
				&& creek.types.typeOf(*state.types, movedSym.typeId).isMoveOnly) {
				if (movedSym.isMoved) {
					cast(void) creek.emit_state.failEmit(state, "use of moved `[[creek::move_only]]` value");
					return creek.emit_state.EmittedValue.init;
				}
				movedSym.isMoved = true;
			}
		}
	}
	immutable rval = creek.emit_expr.toRvalue(state, rawArg);
	if (!rval.valid) return creek.emit_state.EmittedValue.init;
	immutable rrefType = creek.types.makePointer(*state.types, argInfo.inner, argInfo.pointerQuals, creek.types.RefKind.rvalueRef);
	return creek.emit_state.EmittedValue(rval.doirName, rrefType, false, false, rrefType != creek.types.invalidType);
}

/// Validates and lowers ownership transfer into a `[[creek::move_only]]` destination (init, assignment, or return), rejecting plain lvalue copies.
package bool emitMoveOnlyTransfer(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawVal, creek.types.TypeId targetType, ref doir.core.strings.StringId outDoirName) @trusted {
	if (!rawVal.valid) return false;
	const srcInfo = &creek.types.typeOf(*state.types, rawVal.typeId);
	immutable targetDoir = creek.emit_state.emitTypeName(state, targetType);
	if (srcInfo.kind == creek.types.TypeKind.pointer && srcInfo.refKind == creek.types.RefKind.rvalueRef && srcInfo.inner == targetType) {
		if ((cast(ubyte) srcInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0)
			return creek.emit_state.failEmit(state, "cannot move from `const` `[[creek::move_only]]` object");
		immutable ptrVal = rawVal.isLvalue ? creek.emit_expr.toRvalue(state, rawVal).doirName : rawVal.doirName;
		immutable loaded = creek.emit_state.emitUnaryCall(state, targetDoir, "std.pointers.load", ptrVal);
		immutable moved = loaded != doir.core.strings.refused ? creek.emit_state.emitUnaryCall(state, targetDoir, "std.move", loaded) : doir.core.strings.refused;
		if (moved == doir.core.strings.refused) return false;
		outDoirName = moved;
		return true;
	}
	if (rawVal.isLvalue && rawVal.typeId == targetType)
		return creek.emit_state.failEmit(state, "cannot copy `[[creek::move_only]]` value; use `creek::move(&x)` to transfer ownership");
	immutable rval = creek.emit_expr.toRvalue(state, rawVal);
	if (!rval.valid) return false;
	immutable conv = creek.emit_state.emitConvertValue(state, rval, targetType);
	if (conv == doir.core.strings.refused) return false;
	outDoirName = conv;
	return true;
}

/// Infers the result type of `creek::move(&x)` without emitting IR.
///
/// Params:
///   state = Emitter state.
///   argNodes = Call argument CST nodes.
///   depth = Recursion depth counter.
///
/// Returns: Inferred `T * [[creek::cxx::rvalue_reference]]` type, or `invalidType`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// assert(inferCreekMoveType(state, null, 0) == creek.types.invalidType);
/// ---
creek.types.TypeId inferCreekMoveType(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	if (argNodes.length != 1 || state.types is null) return creek.types.invalidType;
	immutable innerType = creek.emit_types.inferExpressionType(state, argNodes[0], depth + 1);
	if (innerType == creek.types.invalidType) return creek.types.invalidType;
	const info = &creek.types.typeOf(*state.types, innerType);
	if (info.kind == creek.types.TypeKind.pointer)
		return creek.types.makePointer(*state.types, info.inner, info.pointerQuals, creek.types.RefKind.rvalueRef);
	return creek.types.invalidType;
}

/// Lowers `creek::cxx::vtable_pointer(TypeName)` to `&_ZTV<TypeName>[2]` (`const void * const *`) for installing a C++ vptr in a Creek constructor.
///
/// Params:
///   state = Emitter state.
///   argNodes = Call argument CST nodes (must have length 1 naming a `[[creek::cxx::vtable]]` record type).
///   depth = Recursion depth counter.
///
/// Returns: Emitted `const void * const *` value pointing to vtable slot 0, or invalid on error.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// assert(!emitCreekCxxVptrBuiltin(state, null, 0).valid);
/// ---
creek.emit_state.EmittedValue emitCreekCxxVptrBuiltin(ref creek.emit_state.EmitState state, const(ecrs.registry.EntityId)[] argNodes, size_t depth) @trusted {
	if (argNodes.length != 1) {
		cast(void) creek.emit_state.failEmit(state, "`creek::cxx::vtable_pointer(Type)` expects exactly 1 record type argument");
		return creek.emit_state.EmittedValue.init;
	}
	immutable recType = resolveTypeFromArgNode(state, argNodes[0], depth + 1);
	if (recType == creek.types.invalidType || creek.types.typeOf(*state.types, recType).kind != creek.types.TypeKind.record
		|| fp.string.size(creek.types.typeOf(*state.types, recType).cxxVtableDoirName) == 0) {
		cast(void) creek.emit_state.failEmit(state, "`creek::cxx::vtable_pointer` requires a completed `[[creek::cxx::vtable]]` struct/class");
		return creek.emit_state.EmittedValue.init;
	}
	immutable voidPtr = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_), creek.types.PointerQualifiers.const_);
	immutable vptrType = creek.types.makePointer(*state.types, voidPtr, creek.types.PointerQualifiers.const_);
	immutable vptrDoir = creek.types.ensureDoirType(*state.types, vptrType, state.typesBlock, *state.strings);
	immutable vtSym = doir.core.strings.intern(*state.strings, fp.string.slice(creek.types.typeOf(*state.types, recType).cxxVtableDoirName));
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	immutable rtVt = creek.emit_state.emitUnaryCall(state, infer, "std.comptime_to_runtime", vtSym);
	if (rtVt == doir.core.strings.refused) return creek.emit_state.EmittedValue.init;
	immutable rawPtr = creek.emit_state.emitUnaryCall(state, vptrDoir, "std.reinterpret_bits", rtVt);
	immutable twoIdx = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_), 2UL, creek.emit_state.SignKind.positive);
	immutable slot0Ptr = creek.emit_state.emitBinaryCall(state, vptrDoir, "std.pointers.element_pointer", rawPtr, twoIdx);
	return creek.emit_state.EmittedValue(slot0Ptr, vptrType, false, false, slot0Ptr != doir.core.strings.refused);
}


// --- public API: virtual dispatch & vtable emission --------------------------

/// Lowers a dynamic virtual call through `self->vptr[slot]` when `calleeSym` carries `[[creek::cxx::virtual(slot)]]`.
///
/// Params:
///   state = Emitter state.
///   calleeSym = Matched virtual method symbol.
///   receiver = Member-call receiver (`obj` or `ptr`).
///   accessKind = Dot (`obj.m(...)`) vs arrow (`ptr->m(...)`).
///   argNodes = Remaining explicit call arguments.
///   depth = Recursion depth counter.
///   resultOut = Receives call result on `VirtualDispatchOutcome.matched`.
///
/// Returns: `VirtualDispatchOutcome.matched`, `VirtualDispatchOutcome.notVirtual`, or `VirtualDispatchOutcome.failed`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry sym;
/// creek.emit_state.EmittedValue recv;
/// creek.emit_state.EmittedValue result;
/// assert(tryEmitVirtualMethodCall(state, sym, recv, VirtualAccessKind.arrow, null, 0, result) == VirtualDispatchOutcome.notVirtual);
/// ---
VirtualDispatchOutcome tryEmitVirtualMethodCall(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry calleeSym, const creek.emit_state.EmittedValue receiver, VirtualAccessKind accessKind, const(ecrs.registry.EntityId)[] argNodes, size_t depth, ref creek.emit_state.EmittedValue resultOut) @trusted {
	if (!calleeSym.isCxxVirtual || calleeSym.cxxVirtualSlot < 0) return VirtualDispatchOutcome.notVirtual;
	immutable fnType = calleeSym.typeId;
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	immutable fixedCount = fp.dynarray.size(fnInfo.parameters);
	if (fixedCount == 0 || argNodes.length + 1 < fixedCount) {
		cast(void) creek.emit_state.failEmit(state, "wrong number of arguments in `[[creek::cxx::virtual]]` call");
		return VirtualDispatchOutcome.failed;
	}
	immutable selfPtr = prepareVirtualReceiverPtr(state, receiver, accessKind, fnInfo.parameters[0]);
	if (selfPtr == doir.core.strings.refused) return VirtualDispatchOutcome.failed;

	immutable fnPtrVal = loadVirtualSlotFnPtr(state, selfPtr, fnType, cast(ulong) calleeSym.cxxVirtualSlot);
	if (fnPtrVal == doir.core.strings.refused) return VirtualDispatchOutcome.failed;

	immutable dtorMark = fp.dynarray.size(state.pendingCallDtors);
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	if (!fp.dynarray.pushBack(callArgs, selfPtr)) return VirtualDispatchOutcome.failed;
	foreach (index, argNode; argNodes) {
		immutable rawArg = creek.emit_expr.emitExpression(state, argNode, depth + 1);
		if (!rawArg.valid) return VirtualDispatchOutcome.failed;
		immutable converted = (index + 1) < fixedCount
			? creek.emit_lambda.convertArgPreservingFnRef(state, rawArg, fnInfo.parameters[index + 1], argNode, creek.emit_lambda.ArgConvertContext.callArg)
			: creek.emit_lambda.convertVariadicCallArg(state, rawArg, fnInfo.variadic);
		if (converted == doir.core.strings.refused || !fp.dynarray.pushBack(callArgs, converted))
			return VirtualDispatchOutcome.failed;
	}
	immutable retType = fnInfo.inner;
	immutable isVoid = creek.types.typeOf(*state.types, retType).kind == creek.types.TypeKind.void_;
	immutable resName = isVoid ? doir.core.strings.unnamed : creek.emit_state.freshName(state, "_vcall_");
	immutable retDoir = isVoid ? doir.core.strings.intern(*state.strings, "void") : creek.emit_state.emitTypeName(state, retType);
	if (doir.core.builders.pushCall(state.activeBlock, resName, retDoir, fnPtrVal, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return VirtualDispatchOutcome.failed;
	if (!flushPendingNonTrivialDtors(state, dtorMark)) return VirtualDispatchOutcome.failed;
	resultOut = applyCxxRefReturn(state, creek.emit_state.EmittedValue(resName, retType, false, isVoid, true));
	return VirtualDispatchOutcome.matched;
}

/// Emits `.rodata` `_ZTS`, `.data.rel.ro` `_ZTI`, and `.data.rel.ro` `_ZTV` (or MSVC `??_7`) vtable symbols in weak COMDAT for a `[[creek::cxx::vtable]]` record.
///
/// Params:
///   state = Emitter state.
///   recordId = Completed `TypeKind.record` type id marked with `hasCxxVtable`.
///
/// Returns: True on success, or false on error or allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// assert(emitRecordVtable(state, creek.types.invalidType));
/// ---
bool emitRecordVtable(ref creek.emit_state.EmitState state, creek.types.TypeId recordId) @trusted {
	if (recordId == creek.types.invalidType || state.types is null) return true;
	const rec = &creek.types.typeOf(*state.types, recordId);
	immutable recTypeNs = creek.emit_state.lookupTypeNamespace(state, recordId);
	if (!rec.hasCxxVtable || recTypeNs == 0)
		return true;

	fp.dynarray.DynamicArray!(creek.emit_state.SymbolEntry*) slots;
	scope(exit) fp.dynarray.free(slots);
	if (!collectVirtualSlots(state, recTypeNs, slots)) return false;
	if (fp.dynarray.size(slots) == 0) return true;
	foreach (sym; fp.dynarray.slice(slots)) {
		if (sym !is null && !sym.isDefined && !sym.doirMaterialized) {
			if (!creek.emit_state.materializeExternSymbol(state, *sym)) return false;
		}
	}

	immutable ztsName = emitVtableZtsSymbol(state, recordId);
	if (ztsName == doir.core.strings.refused) return false;
	immutable ztiName = emitVtableZtiSymbol(state, recordId, ztsName);
	if (ztiName == doir.core.strings.refused) return false;
	immutable ztvName = emitVtableZtvSymbol(state, recordId, ztiName, slots);
	if (ztvName == doir.core.strings.refused) return false;

	creek.types.markRecordCxxVtable(*state.types, recordId, doir.core.strings.text(*state.strings, ztvName));
	return true;
}

/// Linkage mode for Itanium `C2`/`D2` companion special-member wrappers.
enum CxxSpecialLinkage : ubyte {
	external_ = 0, /// Regular external definition.
	inlineWeak = 1, /// Header/inline definition requiring weak COMDAT linkage.
}

/// Emits a non-exported companion `C2` (base constructor) or `D2` (base destructor) forwarding wrapper that activates `Export` + Itanium `C2`/`D2` symbol naming when `machine.cxx_abi.is_itanium != 0`.
///
/// Params:
///   state = Emitter state.
///   primaryDoirId = Interned DOIR name of the primary `C1`/`D1` function.
///   ownerRecord = Owning `TypeKind.record` type id.
///   fnType = Function `TypeId`.
///   specialKind = C++ constructor/destructor role.
///   linkage = External vs inline weak COMDAT linkage.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import doir.core.strings;
/// creek.emit_state.EmitState state;
/// assert(emitItaniumCompanionSpecial(state, doir.core.strings.unnamed, creek.types.invalidType, creek.types.invalidType, creek.types.CxxSpecialKind.none, CxxSpecialLinkage.external_));
/// ---
bool emitItaniumCompanionSpecial(ref creek.emit_state.EmitState state, doir.core.strings.StringId primaryDoirId, creek.types.TypeId ownerRecord, creek.types.TypeId fnType, creek.types.CxxSpecialKind specialKind, CxxSpecialLinkage linkage) @trusted {
	if (specialKind == creek.types.CxxSpecialKind.none || ownerRecord == creek.types.invalidType || primaryDoirId == doir.core.strings.unnamed)
		return true;
	immutable isCtor = specialKind != creek.types.CxxSpecialKind.destructor;
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	immutable wrapperName = creek.emit_state.freshName(state, isCtor ? "_ck_c2_" : "_ck_d2_");
	immutable fnTypeDoir = emitSpecialWrapperFnType(state, ownerRecord, fnType, isCtor);
	if (fnTypeDoir == doir.core.strings.refused) return false;

	auto wrapperBody = doir.core.builders.pushBlock(state.rootBlock, wrapperName, fnTypeDoir);
	if (wrapperBody.block == ecrs.registry.invalidEntity)
		return creek.emit_state.failEmit(state, "out of memory emitting Itanium C2/D2 wrapper");

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) forwardArgs;
	scope(exit) fp.dynarray.free(forwardArgs);
	size_t paramOrdinal = 0;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		fp.string.String pName;
		scope(exit) fp.string.free(pName);
		cast(void) fp.string.concatenate(pName, "_wp");
		cast(void) fp.string.numbers.appendUnsigned(pName, paramOrdinal++);
		if (!fp.dynarray.pushBack(forwardArgs, doir.core.strings.intern(*state.strings, fp.string.slice(pName))))
			return false;
	}
	immutable callRetType = isCtor
		? creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, ownerRecord), state.typesBlock, *state.strings)
		: doir.core.strings.intern(*state.strings, "void");
	immutable callRes = isCtor ? creek.emit_state.freshName(state, "_wret_") : doir.core.strings.unnamed;
	if (doir.core.builders.pushCall(wrapperBody, callRes, callRetType, primaryDoirId, fp.dynarray.slice(forwardArgs)) == ecrs.registry.invalidEntity)
		return false;
	if (isCtor) {
		immutable doir.core.strings.StringId[1] retArgs = [callRes];
		if (doir.core.builders.pushCall(wrapperBody, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity)
			return false;
	} else {
		immutable doir.core.strings.StringId[1] retArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
		if (doir.core.builders.pushCall(wrapperBody, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity)
			return false;
	}
	return emitConditionalItaniumExport(state, wrapperName, fnTypeDoir, ownerRecord, fnType, isCtor ? 1UL : 3UL, linkage);
}


// --- public API: explicit-RAII missing-`defer` static warning pass -----------

/// Registers a newly declared local variable `name` of type `varType` for missing-`defer` RAII tracking when `varType` carries `[[creek::cxx::destructor]]`.
///
/// Params:
///   state = Emitter state.
///   name = Local variable identifier.
///   varType = Local variable canonical `TypeId`.
///   trackMode = `tracked` normally, or `suppressed` when `[[maybe_unused]]` was specified.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// trackRaiiLocal(state, "b", creek.types.invalidType, RaiiTrackMode.tracked);
/// assert(fp.dynarray.size(state.raiiLocals) == 0);
/// ---
void trackRaiiLocal(ref creek.emit_state.EmitState state, const(char)[] name, creek.types.TypeId varType, RaiiTrackMode trackMode) {
	if (!state.inFunction || state.deducingReturnType || state.types is null) return;
	if (!creek.types.recordNeedsDestruction(*state.types, varType)) return;
	const copy = fp.string.clone(name);
	if (copy.isNull) return;
	creek.emit_state.TrackedRaiiLocal entry;
	entry.name = cast(fp.string.String) copy.get;
	entry.typeId = varType;
	entry.scopeDepth = fp.dynarray.size(state.scopes);
	entry.transferredOut = trackMode == RaiiTrackMode.suppressed;
	if (!fp.dynarray.pushBack(state.raiiLocals, entry))
		fp.string.free(entry.name);
}

// wrapper: convenience overload accepting a `SymbolEntry` directly for call sites with resolved symbols
/// Records an invocation of a `[[creek::cxx::destructor]]` on local `targetName` (discharging its warning via `defer` or current-path explicit destroy).
///
/// Params:
///   state = Emitter state.
///   calleeSym = Called function symbol (ignored unless `cxxSpecialKind == destructor`).
///   targetExprNode = CST node representing the receiver or first argument (`x`, `&x`).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// creek.emit_state.SymbolEntry sym;
/// recordRaiiDestructorCall(state, sym, ecrs.registry.invalidEntity);
/// ---
void recordRaiiDestructorCall(ref creek.emit_state.EmitState state, ref const creek.emit_state.SymbolEntry calleeSym, ecrs.registry.EntityId targetExprNode) @trusted {
	recordRaiiDestructorCallByKind(state, calleeSym.cxxSpecialKind, targetExprNode);
}

/// Records an invocation of a `[[creek::cxx::destructor]]` given its `CxxSpecialKind` directly (used by `emitCall` when calling via `EmittedValue`).
///
/// Params:
///   state = Emitter state.
///   specialKind = Callee's C++ special-member role.
///   targetExprNode = CST node representing the receiver or first argument (`x`, `&x`).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// recordRaiiDestructorCallByKind(state, creek.types.CxxSpecialKind.none, ecrs.registry.invalidEntity);
/// ---
void recordRaiiDestructorCallByKind(ref creek.emit_state.EmitState state, creek.types.CxxSpecialKind specialKind, ecrs.registry.EntityId targetExprNode) @trusted {
	if (specialKind != creek.types.CxxSpecialKind.destructor || fp.dynarray.size(state.raiiLocals) == 0)
		return;
	const targetName = extractLocalIdentFromTarget(state, targetExprNode);
	if (targetName.length == 0) return;
	auto locals = fp.dynarray.slice(state.raiiLocals);
	for (size_t index = locals.length; index > 0; --index) {
		if (fp.string.slice(locals[index - 1].name) != targetName) continue;
		if (state.inDeferBody) locals[index - 1].hasDeferDestroy = true;
		else locals[index - 1].destroyedOnCurrentPath = true;
		return;
	}
}

/// Marks a tracked RAII local named `localName` as ownership-transferred (on `return x;`, `creek::move(&x)`, or passing `&x` to `[[creek::cxx::rvalue_reference]]`).
///
/// Params:
///   state = Emitter state.
///   localName = Local variable identifier.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// markRaiiLocalTransferred(state, "buf");
/// ---
void markRaiiLocalTransferred(ref creek.emit_state.EmitState state, const(char)[] localName) {
	if (localName.length == 0 || fp.dynarray.size(state.raiiLocals) == 0) return;
	auto locals = fp.dynarray.slice(state.raiiLocals);
	for (size_t index = locals.length; index > 0; --index) {
		if (fp.string.slice(locals[index - 1].name) != localName) continue;
		locals[index - 1].transferredOut = true;
		return;
	}
}

/// Marks a tracked RAII local as ownership-transferred when `exprNode` is an identifier `x`, `&x`, or parenthesized form thereof.
///
/// Params:
///   state = Emitter state.
///   exprNode = Expression CST node (`return expr;`, `creek::move(expr)`, or `rref` argument).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import ecrs.registry;
/// creek.emit_state.EmitState state;
/// markRaiiTransferredFromExprNode(state, ecrs.registry.invalidEntity);
/// ---
void markRaiiTransferredFromExprNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId exprNode) @trusted {
	if (exprNode == ecrs.registry.invalidEntity || fp.dynarray.size(state.raiiLocals) == 0) return;
	const name = extractLocalIdentFromTarget(state, exprNode);
	if (name.length > 0) markRaiiLocalTransferred(state, name);
}

/// Snapshots the current `destroyedOnCurrentPath` bits of every active RAII local before branching (`if` / `else`).
///
/// Params:
///   state = Emitter state.
///   snapshotOut = Dynamic array receiving current destroyed-on-path bits.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// fp.dynarray.DynamicArray!bool snap;
/// scope(exit) fp.dynarray.free(snap);
/// snapshotRaiiDestroyedStates(state, snap);
/// assert(fp.dynarray.size(snap) == 0);
/// ---
void snapshotRaiiDestroyedStates(ref const creek.emit_state.EmitState state, ref fp.dynarray.DynamicArray!bool snapshotOut) {
	foreach (ref item; fp.dynarray.slice(state.raiiLocals))
		cast(void) fp.dynarray.pushBack(snapshotOut, item.destroyedOnCurrentPath);
}

/// Restores `destroyedOnCurrentPath` bits from `snapshot` (used before lowering the `else` branch).
///
/// Params:
///   state = Emitter state.
///   snapshot = Previously captured destroyed-on-path bits.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// restoreRaiiDestroyedStates(state, null);
/// ---
void restoreRaiiDestroyedStates(ref creek.emit_state.EmitState state, const(bool)[] snapshot) {
	auto locals = fp.dynarray.slice(state.raiiLocals);
	foreach (index; 0 .. snapshot.length)
		if (index < locals.length) locals[index].destroyedOnCurrentPath = snapshot[index];
}

/// Merges `destroyedOnCurrentPath` across an `if` / `else` join point: a local stays explicitly destroyed only if destroyed on ALL reachable paths.
///
/// Params:
///   state = Emitter state.
///   beforeBranch = State captured before the `if`.
///   afterThen = State captured at the end of the `then` branch.
///   branchShape = `ifOnly` (restores `beforeBranch`) vs `ifElse` (intersects `afterThen` and current `else` state).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// mergeRaiiBranchStates(state, null, null, RaiiBranchShape.ifOnly);
/// ---
void mergeRaiiBranchStates(ref creek.emit_state.EmitState state, const(bool)[] beforeBranch, const(bool)[] afterThen, RaiiBranchShape branchShape) {
	auto locals = fp.dynarray.slice(state.raiiLocals);
	foreach (index; 0 .. beforeBranch.length) {
		if (index >= locals.length) break;
		if (branchShape == RaiiBranchShape.ifOnly)
			locals[index].destroyedOnCurrentPath = beforeBranch[index];
		else
			locals[index].destroyedOnCurrentPath = (index < afterThen.length && afterThen[index]) && locals[index].destroyedOnCurrentPath;
	}
}

/// Emits static missing-`defer` warnings for any tracked RAII locals at `scopeDepth >= exitingToDepth` that were not destroyed or transferred on exit.
///
/// Params:
///   state = Emitter state.
///   exitingToDepth = Target lexical scope depth being exited down to.
///   exitKind = Normal block fallthrough vs early exit (`return`/`break`/`continue`/`goto`).
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// checkRaiiLocalsOnScopeExit(state, 1, RaiiExitKind.normal);
/// ---
void checkRaiiLocalsOnScopeExit(ref creek.emit_state.EmitState state, size_t exitingToDepth, RaiiExitKind exitKind) {
	if (state.deducingReturnType || fp.dynarray.size(state.raiiLocals) == 0) return;
	auto locals = fp.dynarray.slice(state.raiiLocals);
	for (size_t index = locals.length; index > 0; --index) {
		auto entry = &locals[index - 1];
		if (entry.scopeDepth < exitingToDepth) continue;
		if (entry.hasDeferDestroy || entry.destroyedOnCurrentPath || entry.transferredOut || entry.warned)
			continue;
		emitMissingDeferWarning(state, *entry, exitKind);
		entry.warned = true;
	}
}

/// Pops all tracked RAII locals belonging to lexical scopes deeper than or equal to `exitingScopeDepth`.
///
/// Params:
///   state = Emitter state.
///   exitingScopeDepth = Lexical scope depth being popped.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// creek.emit_state.EmitState state;
/// popRaiiLocalsAtDepth(state, 1);
/// ---
void popRaiiLocalsAtDepth(ref creek.emit_state.EmitState state, size_t exitingScopeDepth) {
	while (fp.dynarray.size(state.raiiLocals) > 0) {
		immutable lastIndex = fp.dynarray.size(state.raiiLocals) - 1;
		if (state.raiiLocals[lastIndex].scopeDepth < exitingScopeDepth) break;
		fp.string.free(state.raiiLocals[lastIndex].name);
		cast(void) fp.dynarray.removeLast(state.raiiLocals, 1);
	}
}

/// Emits a companion warning when a call produces an unnamed rvalue temporary of a `[[creek::cxx::destructor]]` type that cannot be `defer`-destroyed.
///
/// Params:
///   state = Emitter state.
///   tempType = Returned canonical `TypeId`.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// warnUnnamedRaiiTemporary(state, creek.types.invalidType);
/// ---
void warnUnnamedRaiiTemporary(ref creek.emit_state.EmitState state, creek.types.TypeId tempType) {
	if (!state.warnings.wRaii || !state.inFunction || state.deducingReturnType || state.suppressRaiiTempWarning || state.types is null)
		return;
	if (!creek.types.recordNeedsDestruction(*state.types, tempType)) return;
	const typeName = formatRaiiTypeName(*state.types, tempType);
	fp.string.String message;
	scope(exit) fp.string.free(message);
	cast(void) fp.string.append(message, "unnamed temporary of RAII type `", typeName, "` cannot be `defer`-destroyed; bind it to a local variable with `defer`");
	creek.emit_state.emitWarning(state, fp.string.slice(message));
}

/// Emits a companion warning when bitwise copy-initialization or bitwise assignment copies a `[[creek::cxx::destructor]]` struct lacking `copy_constructor`/`operator=`.
///
/// Params:
///   state = Emitter state.
///   recordType = Copied or assigned `TypeId`.
///   copyKind = Initialization copy vs assignment copy.
///
/// Examples:
/// ---
/// static import creek.emit_state;
/// static import creek.types;
/// static import fp.dynarray;
/// creek.emit_state.EmitState state;
/// warnBitwiseRaiiCopyOrAssign(state, creek.types.invalidType, RaiiCopyKind.assignment);
/// ---
void warnBitwiseRaiiCopyOrAssign(ref creek.emit_state.EmitState state, creek.types.TypeId recordType, RaiiCopyKind copyKind) {
	if (!state.warnings.wRaii || !state.inFunction || state.deducingReturnType || state.types is null) return;
	if (!creek.types.recordNeedsDestruction(*state.types, recordType)) return;
	const typeName = formatRaiiTypeName(*state.types, recordType);
	fp.string.String message;
	scope(exit) fp.string.free(message);
	if (copyKind == RaiiCopyKind.copyInit)
		cast(void) fp.string.append(message, "bitwise copy of RAII type `", typeName, "` with `[[creek::cxx::destructor]]` risks double-free");
	else
		cast(void) fp.string.append(message, "bitwise assignment to RAII type `", typeName, "` without `operator=` risks resource leak or double-free");
	creek.emit_state.emitWarning(state, fp.string.slice(message));
}


// --- internal helpers: attribute & special-member parsing --------------------

private size_t findLastDoubleColon(const(char)[] text) @safe {
	size_t found = fp.pointer.notFound;
	for (size_t index = 0; index + 1 < text.length; ++index) {
		if (text[index] == ':' && text[index + 1] == ':') {
			found = index;
			++index;
		}
	}
	return found;
}

private bool applyOneCxxFunctionAttr(ref creek.emit_state.EmitState state, const(char)[] leaf, const(char)[] argsSlice, bool hasArgs, ref CxxFunctionAttrs attrsOut) {
	if (leaf == "cxx::constructor" || leaf == "cxx::copy_constructor"
		|| leaf == "cxx::move_constructor" || leaf == "cxx::destructor") {
		if (hasArgs) return creek.emit_state.failEmit(state, "C++ constructor/destructor attributes take no arguments");
		if (attrsOut.specialKind != creek.types.CxxSpecialKind.none)
			return creek.emit_state.failEmit(state, "conflicting C++ constructor/destructor attributes on the same function");
		if (leaf == "cxx::constructor") attrsOut.specialKind = creek.types.CxxSpecialKind.constructor;
		else if (leaf == "cxx::copy_constructor") attrsOut.specialKind = creek.types.CxxSpecialKind.copyConstructor;
		else if (leaf == "cxx::move_constructor") attrsOut.specialKind = creek.types.CxxSpecialKind.moveConstructor;
		else attrsOut.specialKind = creek.types.CxxSpecialKind.destructor;
		return true;
	}
	if (leaf == "cxx::noexcept") {
		if (hasArgs) return creek.emit_state.failEmit(state, "`[[creek::cxx::noexcept]]` takes no arguments");
		attrsOut.isNoexcept = true;
		return true;
	}
	if (leaf == "cxx::virtual")
		return parseVirtualSlotAttr(state, argsSlice, hasArgs, attrsOut);
	if (leaf == "cxx::template")
		return parseTemplateAttr(state, argsSlice, hasArgs, attrsOut);
	return true;
}

private bool parseVirtualSlotAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs, ref CxxFunctionAttrs attrsOut) {
	if (!hasArgs || argsSlice.length == 0)
		return creek.emit_state.failEmit(state, "`[[creek::cxx::virtual(slot)]]` requires a non-negative integer slot index");
	const parsed = fp.string.numbers.parseSigned(argsSlice);
	if (parsed.isNull || parsed.get.value < 0 || parsed.get.value > 1024)
		return creek.emit_state.failEmit(state, "`[[creek::cxx::virtual(slot)]]` slot index must be a non-negative integer");
	attrsOut.isVirtual = true;
	attrsOut.virtualSlot = cast(int) parsed.get.value;
	return true;
}

private bool parseTemplateAttr(ref creek.emit_state.EmitState state, const(char)[] argsSlice, bool hasArgs, ref CxxFunctionAttrs attrsOut) {
	attrsOut.isTemplate = true;
	if (!hasArgs || argsSlice.length == 0) return true;
	if (argsSlice.length < 2 || argsSlice[0] != '"' || argsSlice[$ - 1] != '"')
		return creek.emit_state.failEmit(state, "`[[creek::cxx::template(\"Name\")]]` expects a string literal template name");
	fp.string.free(attrsOut.templateName);
	const copy = fp.string.clone(argsSlice[1 .. $ - 1]);
	if (copy.isNull) return creek.emit_state.failEmit(state, "out of memory copying `[[creek::cxx::template]]` name");
	attrsOut.templateName = cast(fp.string.String) copy.get;
	return true;
}

private bool validateSpecialReceiver(ref creek.emit_state.EmitState state, creek.types.TypeId ownerRecord, const(creek.types.TypeId)[] rtParams) {
	if (rtParams.length == 0)
		return creek.emit_state.failEmit(state, "C++ constructor/destructor must take `mutable Self *` as its first parameter");
	const firstInfo = &creek.types.typeOf(*state.types, rtParams[0]);
	if (firstInfo.kind != creek.types.TypeKind.pointer || firstInfo.inner != ownerRecord)
		return creek.emit_state.failEmit(state, "first parameter of C++ constructor/destructor must point to its owning struct/class");
	if ((cast(ubyte) firstInfo.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0)
		return creek.emit_state.failEmit(state, "first parameter of C++ constructor/destructor cannot be `const`");
	return true;
}

private bool validateSpecialExtraParams(ref creek.emit_state.EmitState state, creek.types.CxxSpecialKind specialKind, creek.types.TypeId ownerRecord, const(creek.types.TypeId)[] rtParams) {
	if (specialKind == creek.types.CxxSpecialKind.destructor) {
		if (rtParams.length != 1)
			return creek.emit_state.failEmit(state, "`[[creek::cxx::destructor]]` must take exactly one parameter `(mutable Self *self)`");
		return true;
	}
	if (specialKind == creek.types.CxxSpecialKind.copyConstructor) {
		if (rtParams.length != 2)
			return creek.emit_state.failEmit(state, "`[[creek::cxx::copy_constructor]]` must take `(mutable Self *, const Self * [[creek::cxx::reference]])`");
		const other = &creek.types.typeOf(*state.types, rtParams[1]);
		immutable isConst = (cast(ubyte) other.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (other.kind != creek.types.TypeKind.pointer || other.inner != ownerRecord || !isConst || other.refKind != creek.types.RefKind.lvalueRef)
			return creek.emit_state.failEmit(state, "`[[creek::cxx::copy_constructor]]` second parameter must be `const Self * [[creek::cxx::reference]]`");
		return true;
	}
	if (specialKind == creek.types.CxxSpecialKind.moveConstructor) {
		if (rtParams.length != 2)
			return creek.emit_state.failEmit(state, "`[[creek::cxx::move_constructor]]` must take `(mutable Self *, Self * [[creek::cxx::rvalue_reference]])`");
		const other = &creek.types.typeOf(*state.types, rtParams[1]);
		immutable isConst = (cast(ubyte) other.pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
		if (other.kind != creek.types.TypeKind.pointer || other.inner != ownerRecord || isConst || other.refKind != creek.types.RefKind.rvalueRef)
			return creek.emit_state.failEmit(state, "`[[creek::cxx::move_constructor]]` second parameter must be mutable `Self * [[creek::cxx::rvalue_reference]]`");
		return true;
	}
	return true;
}


// --- internal helpers: reference conversions & virtual/vtable lowering -------

private RefConvertOutcome convertPointerToCxxRef(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawArg, creek.types.TypeId targetType, creek.types.RefKind targetRef, bool paramConst, ecrs.registry.EntityId argNode, ref doir.core.strings.StringId outDoirName) @trusted {
	immutable rval = creek.emit_expr.toRvalue(state, rawArg);
	if (!rval.valid) return RefConvertOutcome.failed;
	const srcInfo = &creek.types.typeOf(*state.types, rval.typeId);
	if (targetRef == creek.types.RefKind.rvalueRef && srcInfo.refKind == creek.types.RefKind.lvalueRef) {
		cast(void) creek.emit_state.failEmit(state, "cannot bind lvalue reference to `[[creek::cxx::rvalue_reference]]` parameter; use `creek::move`");
		return RefConvertOutcome.failed;
	}
	if (targetRef == creek.types.RefKind.lvalueRef && srcInfo.refKind == creek.types.RefKind.rvalueRef && !paramConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot bind rvalue reference to mutable `[[creek::cxx::reference]]` parameter");
		return RefConvertOutcome.failed;
	}
	if (targetRef == creek.types.RefKind.rvalueRef)
		markRaiiTransferredFromExprNode(state, argNode);
	outDoirName = creek.emit_state.emitConvertValue(state, rval, targetType);
	return outDoirName != doir.core.strings.refused ? RefConvertOutcome.matched : RefConvertOutcome.failed;
}

private RefConvertOutcome spillRvalueForConstRef(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue rawArg, creek.types.TypeId pointeeType, creek.types.TypeId targetType, ref doir.core.strings.StringId outDoirName) @trusted {
	immutable rval = creek.emit_expr.toRvalue(state, rawArg);
	if (!rval.valid) return RefConvertOutcome.failed;
	immutable converted = creek.emit_state.emitConvertValue(state, rval, pointeeType);
	if (converted == doir.core.strings.refused) return RefConvertOutcome.failed;
	immutable valDoir = creek.types.ensureDoirType(*state.types, pointeeType, state.typesBlock, *state.strings);
	immutable ptrDoir = creek.types.ensureDoirType(*state.types, targetType, state.typesBlock, *state.strings);
	immutable slot = creek.emit_state.emitUnaryCall(state, ptrDoir, "std.stack.allocate", valDoir);
	if (slot == doir.core.strings.refused
		|| creek.emit_state.emitBinaryCall(state, valDoir, "std.pointers.store", slot, converted) == doir.core.strings.refused)
		return RefConvertOutcome.failed;
	outDoirName = slot;
	return RefConvertOutcome.matched;
}

private creek.types.TypeId resolveTypeFromArgNode(ref creek.emit_state.EmitState state, ecrs.registry.EntityId argNode, size_t depth) @trusted {
	const text = creek.emit_types.cstTrimmedText(state, argNode);
	immutable foundTypedef = creek.emit_state.lookupTypedef(state, text);
	if (foundTypedef != creek.types.invalidType) return foundTypedef;
	immutable foundTag = creek.emit_state.lookupTag(state, text);
	if (foundTag != creek.types.invalidType) return foundTag;
	return creek.emit_types.resolveTypeName(state, argNode, depth);
}

private doir.core.strings.StringId prepareVirtualReceiverPtr(ref creek.emit_state.EmitState state, const creek.emit_state.EmittedValue receiver, VirtualAccessKind accessKind, creek.types.TypeId param0Type) @trusted {
	immutable recvIsPtr = creek.types.typeOf(*state.types, receiver.typeId).kind == creek.types.TypeKind.pointer;
	if (recvIsPtr) {
		if (accessKind != VirtualAccessKind.arrow) {
			cast(void) creek.emit_state.failEmit(state, "cannot auto-dereference pointer receiver with `.`; use `->`");
			return doir.core.strings.refused;
		}
		immutable ptrVal = creek.emit_expr.toRvalue(state, receiver);
		if (!ptrVal.valid) return doir.core.strings.refused;
		return creek.emit_state.emitConvert(state, ptrVal.doirName, ptrVal.typeId, param0Type);
	}
	immutable paramConst = (cast(ubyte) creek.types.typeOf(*state.types, param0Type).pointerQuals & cast(ubyte) creek.types.PointerQualifiers.const_) != 0;
	if (accessKind == VirtualAccessKind.dot && !paramConst) {
		cast(void) creek.emit_state.failEmit(state, "mutating UFCS call on value requires `->` (write `obj->method(...)`)");
		return doir.core.strings.refused;
	}
	if (accessKind == VirtualAccessKind.arrow && paramConst) {
		cast(void) creek.emit_state.failEmit(state, "read-only UFCS call on value requires `.` instead of `->`");
		return doir.core.strings.refused;
	}
	if (!receiver.isLvalue) {
		cast(void) creek.emit_state.failEmit(state, "cannot invoke `[[creek::cxx::virtual]]` method on an rvalue");
		return doir.core.strings.refused;
	}
	if (!paramConst && receiver.isConst) {
		cast(void) creek.emit_state.failEmit(state, "cannot invoke mutating `->` method on `const` object");
		return doir.core.strings.refused;
	}
	immutable ptrQuals = (receiver.isConst || paramConst) ? creek.types.PointerQualifiers.const_ : creek.types.PointerQualifiers.none;
	immutable recvPtrType = creek.types.makePointer(*state.types, receiver.typeId, ptrQuals);
	return creek.emit_state.emitConvert(state, receiver.doirName, recvPtrType, param0Type);
}

private doir.core.strings.StringId loadVirtualSlotFnPtr(ref creek.emit_state.EmitState state, doir.core.strings.StringId selfPtr, creek.types.TypeId fnType, ulong slotIndex) @trusted {
	immutable bytePtrType = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	immutable vptrType = creek.types.makePointer(*state.types, bytePtrType);
	immutable vptrPtrType = creek.types.makePointer(*state.types, vptrType);
	immutable bytePtrDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable vptrDoir = creek.types.ensureDoirType(*state.types, vptrType, state.typesBlock, *state.strings);
	immutable vptrPtrDoir = creek.types.ensureDoirType(*state.types, vptrPtrType, state.typesBlock, *state.strings);
	immutable asVptrPtr = creek.emit_state.emitUnaryCall(state, vptrPtrDoir, "std.reinterpret_bits", selfPtr);
	immutable vptrVal = creek.emit_state.emitUnaryCall(state, vptrDoir, "std.pointers.load", asVptrPtr);
	immutable slotConst = creek.emit_state.emitRuntimeInteger(state, creek.types.builtinType(*state.types, creek.types.TypeKind.ulong_), slotIndex, creek.emit_state.SignKind.positive);
	immutable slotAddr = creek.emit_state.emitBinaryCall(state, vptrDoir, "std.pointers.element_pointer", vptrVal, slotConst);
	immutable rawFnAddr = creek.emit_state.emitUnaryCall(state, bytePtrDoir, "std.pointers.load", slotAddr);
	immutable fnPtrType = creek.types.makePointer(*state.types, fnType);
	immutable fnPtrDoir = creek.types.ensureDoirType(*state.types, fnPtrType, state.typesBlock, *state.strings);
	return creek.emit_state.emitUnaryCall(state, fnPtrDoir, "std.reinterpret_bits", rawFnAddr);
}

private bool collectVirtualSlots(ref creek.emit_state.EmitState state, size_t typeNs, ref fp.dynarray.DynamicArray!(creek.emit_state.SymbolEntry*) slotsOut) {
	int maxSlot = -1;
	foreach (ref sym; fp.dynarray.slice(state.namespaces[typeNs].symbols)) {
		if (sym.kind == creek.emit_state.SymbolKind.functionDecl && sym.isCxxVirtual && sym.cxxVirtualSlot > maxSlot)
			maxSlot = sym.cxxVirtualSlot;
		if (sym.kind == creek.emit_state.SymbolKind.overloadSet && sym.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
			foreach (ref member; fp.dynarray.slice(state.overloadSets[sym.overloadSetIndex].members))
				if (member.isCxxVirtual && member.cxxVirtualSlot > maxSlot) maxSlot = member.cxxVirtualSlot;
		}
	}
	if (maxSlot < 0) return true;
	foreach (slotIndex; 0 .. cast(size_t) (maxSlot + 1)) {
		if (!fp.dynarray.pushBack(slotsOut, cast(creek.emit_state.SymbolEntry*) null)) return false;
	}
	auto outSlice = fp.dynarray.slice(slotsOut);
	foreach (index; 0 .. fp.dynarray.size(state.namespaces[typeNs].symbols)) {
		auto sym = &state.namespaces[typeNs].symbols[index];
		if (sym.kind == creek.emit_state.SymbolKind.functionDecl && sym.isCxxVirtual && sym.cxxVirtualSlot >= 0)
			outSlice[sym.cxxVirtualSlot] = sym;
		else if (sym.kind == creek.emit_state.SymbolKind.overloadSet && sym.overloadSetIndex < fp.dynarray.size(state.overloadSets)) {
			const members = fp.dynarray.slice(state.overloadSets[sym.overloadSetIndex].members);
			foreach (memIndex; 0 .. members.length)
				if (members[memIndex].isCxxVirtual && members[memIndex].cxxVirtualSlot >= 0)
					outSlice[members[memIndex].cxxVirtualSlot] = &state.overloadSets[sym.overloadSetIndex].members[memIndex];
		}
	}
	return true;
}

private doir.core.strings.StringId emitVtableZtsSymbol(ref creek.emit_state.EmitState state, creek.types.TypeId recordId) @trusted {
	auto typeNameText = buildItaniumTypeinfoName(state, recordId);
	scope(exit) fp.string.free(typeNameText);
	immutable litName = creek.emit_state.freshName(state, "_c_zts_lit_");
	immutable slotName = creek.emit_state.freshName(state, "_c_zts_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable bpType = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable textId = doir.core.strings.intern(*state.strings, fp.string.slice(typeNameText));
	if (doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(textId)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable doir.core.strings.StringId[1] roArgs = [litName];
	immutable slotEnt = doir.core.builders.pushCall(state.rootBlock, slotName, bpType, doir.core.strings.intern(*state.strings, "std.static.allocate_read_only"), roArgs[]);
	if (slotEnt == ecrs.registry.invalidEntity
		|| !doir.core.builders.addFlags(*state.store, slotEnt, doir.core.components.ast.Flags.Export))
		return doir.core.strings.refused;
	if (!creek.emit_ns.applyCxxVtableSymbolName(state, slotName, bpType, recordId, 2UL))
		return doir.core.strings.refused;
	return slotName;
}

private doir.core.strings.StringId ensureCxxAbiClassTypeInfoVptr(ref creek.emit_state.EmitState state) @trusted {
	if (state.cxxAbiClassTypeInfoSym != doir.core.strings.unnamed)
		return state.cxxAbiClassTypeInfoSym;
	immutable bpType = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	immutable bpPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, bpType), state.typesBlock, *state.strings);
	immutable ptrSizeId = doir.core.strings.intern(*state.strings, "std.pointer_sized");
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");

	immutable rawSym = creek.emit_state.freshName(state, "_c_cxxabi_cti_");
	immutable litName = creek.emit_state.freshName(state, "_c_cxxabi_cti_nm_");
	immutable litText = doir.core.strings.intern(*state.strings, "_ZTVN10__cxxabiv117__class_type_infoE");
	if (doir.core.builders.pushValueless(state.rootBlock, rawSym, bpPtrDoir) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(litText)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable doir.core.strings.StringId[2] renameArgs = [rawSym, litName];
	immutable doir.core.strings.StringId[1] weakArgs = [rawSym];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, bpPtrDoir, doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name"), renameArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_weak"), weakArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;

	immutable helperTy = creek.emit_state.freshName(state, "_c_cti_off_t_");
	immutable helperFn = creek.emit_state.freshName(state, "_c_cti_off_");
	immutable vptrSym = creek.emit_state.freshName(state, "_c_cxxabi_cti_vptr_");
	immutable twoConst = creek.emit_state.freshName(state, "_c_cti_two_");
	immutable fnEnt = doir.core.builders.pushFunctionType(state.rootBlock, helperTy, typeId);
	immutable baseP = doir.core.strings.intern(*state.strings, "_b");
	immutable idxP = doir.core.strings.intern(*state.strings, "_i");
	if (fnEnt == ecrs.registry.invalidEntity
		|| doir.core.builders.pushParameter(*state.store, fnEnt, baseP, bpPtrDoir) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushParameter(*state.store, fnEnt, idxP, ptrSizeId) == ecrs.registry.invalidEntity
		|| !doir.core.builders.setReturnType(*state.store, fnEnt, bpPtrDoir))
		return doir.core.strings.refused;
	immutable doir.core.strings.StringId[1] acArgs = [helperTy];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, typeId, doir.core.strings.intern(*state.strings, "std.types.always_comptime"), acArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	auto helperBlk = doir.core.builders.pushBlock(state.rootBlock, helperFn, helperTy);
	immutable resName = creek.emit_state.freshName(state, "_co_");
	immutable doir.core.strings.StringId[2] epArgs = [baseP, idxP];
	immutable doir.core.strings.StringId[1] retArgs = [resName];
	if (helperBlk.block == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(helperBlk, resName, bpPtrDoir, doir.core.strings.intern(*state.strings, "std.pointers.element_pointer"), epArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(helperBlk, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	if (doir.core.builders.pushConstant(state.rootBlock, twoConst, ptrSizeId, doir.core.components.ast.integerConstant(2UL)) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable doir.core.strings.StringId[2] callArgs = [rawSym, twoConst];
	if (doir.core.builders.pushCall(state.rootBlock, vptrSym, bpPtrDoir, helperFn, callArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	state.cxxAbiClassTypeInfoSym = vptrSym;
	return vptrSym;
}

private doir.core.strings.StringId ensureCxxOperatorDelete(ref creek.emit_state.EmitState state) @trusted {
	if (state.cxxOperatorDeleteSym != doir.core.strings.unnamed)
		return state.cxxOperatorDeleteSym;
	immutable voidType = creek.types.builtinType(*state.types, creek.types.TypeKind.void_);
	immutable bpType = creek.types.makePointer(*state.types, voidType);
	immutable creek.types.TypeId[1] delParams = [bpType];
	immutable delFnType = creek.types.makeFunction(*state.types, voidType, delParams[], creek.types.VariadicKind.fixed);
	immutable delDoirType = creek.types.ensureDoirType(*state.types, delFnType, state.typesBlock, *state.strings);
	immutable delSym = creek.emit_state.freshName(state, "_c_zdlpv_");
	immutable litName = creek.emit_state.freshName(state, "_c_zdlpv_nm_");
	immutable cstrType = doir.core.strings.intern(*state.strings, "std.null_terminated_string");
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	if (delDoirType == doir.core.strings.refused
		|| doir.core.builders.pushValueless(state.rootBlock, delSym, delDoirType) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushConstant(state.rootBlock, litName, cstrType, doir.core.components.ast.bytesConstant(doir.core.strings.intern(*state.strings, "_ZdlPv"))) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	immutable doir.core.strings.StringId[2] renameArgs = [delSym, litName];
	immutable doir.core.strings.StringId[1] weakArgs = [delSym];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, delDoirType, doir.core.strings.intern(*state.strings, "std.symbols.set_symbol_name"), renameArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, infer, doir.core.strings.intern(*state.strings, "std.symbols.set_weak"), weakArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	state.cxxOperatorDeleteSym = delSym;
	return delSym;
}

private doir.core.strings.StringId emitDeletingDtorWrapper(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ref const creek.emit_state.SymbolEntry d1Sym) @trusted {
	immutable delSym = ensureCxxOperatorDelete(state);
	if (delSym == doir.core.strings.refused) return doir.core.strings.refused;
	immutable fnType = d1Sym.typeId;
	immutable d0FnType = emitSpecialWrapperFnType(state, recordId, fnType, false);
	if (d0FnType == doir.core.strings.refused) return doir.core.strings.refused;
	immutable d0Name = creek.emit_state.freshName(state, "_c_d0_");
	auto d0Blk = doir.core.builders.pushBlock(state.rootBlock, d0Name, d0FnType);
	if (d0Blk.block == ecrs.registry.invalidEntity
		|| !doir.core.builders.addFlags(*state.store, d0Blk.block, doir.core.components.ast.Flags.Export))
		return doir.core.strings.refused;
	immutable selfParam = doir.core.strings.intern(*state.strings, "_wp0");
	const d1Text = fp.string.size(d1Sym.rootDoirName) > 0 ? fp.string.slice(d1Sym.rootDoirName) : fp.string.slice(d1Sym.doirName);
	immutable voidId = doir.core.strings.intern(*state.strings, "void");
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable rawPtr = creek.emit_state.freshName(state, "_d0_raw_");
	immutable doir.core.strings.StringId[1] selfArgs = [selfParam];
	immutable doir.core.strings.StringId[1] rawArgs = [rawPtr];
	immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
	if (doir.core.builders.pushCall(d0Blk, doir.core.strings.unnamed, voidId, doir.core.strings.intern(*state.strings, d1Text), selfArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(d0Blk, rawPtr, bpDoir, doir.core.strings.intern(*state.strings, "std.reinterpret_bits"), selfArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(d0Blk, doir.core.strings.unnamed, voidId, delSym, rawArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(d0Blk, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.return"), nothingArgs[]) == ecrs.registry.invalidEntity)
		return doir.core.strings.refused;
	if (!creek.emit_ns.applyCxxSpecialManglingInBlock(state, state.rootBlock, d0Name, d0FnType, recordId, fnType, 4UL, creek.emit_ns.MangleComdatMode.weakComdat, creek.emit_ns.MangleVirtualMode.virtual_))
		return doir.core.strings.refused;
	return d0Name;
}

private doir.core.strings.StringId emitVtableZtiSymbol(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, doir.core.strings.StringId ztsName) @trusted {
	immutable bpType = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	immutable bpPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, bpType), state.typesBlock, *state.strings);
	immutable ctiVptr = ensureCxxAbiClassTypeInfoVptr(state);
	if (ctiVptr == doir.core.strings.refused) return doir.core.strings.refused;
	immutable arrType = creek.types.makeArray(*state.types, bpType, 2);
	immutable arrPtrType = creek.types.makePointer(*state.types, arrType);
	immutable arrDoir = creek.types.ensureDoirType(*state.types, arrType, state.typesBlock, *state.strings);
	immutable arrPtrDoir = creek.types.ensureDoirType(*state.types, arrPtrType, state.typesBlock, *state.strings);
	immutable slotName = creek.emit_state.freshName(state, "_c_zti_");
	immutable doir.core.strings.StringId[1] allocArgs = [arrDoir];
	immutable slotEnt = doir.core.builders.pushCall(state.rootBlock, slotName, arrPtrDoir, doir.core.strings.intern(*state.strings, "std.static.allocate"), allocArgs[]);
	if (slotEnt == ecrs.registry.invalidEntity
		|| !doir.core.builders.addFlags(*state.store, slotEnt, doir.core.components.ast.Flags.Export))
		return doir.core.strings.refused;
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable doir.core.strings.StringId[2] entries = [ctiVptr, ztsName];
	immutable doir.core.strings.StringId[2] entryTypes = [bpPtrDoir, bpDoir];
	if (!emitStaticPtrArrayInit(state, slotName, arrPtrDoir, entries[], entryTypes[])) return doir.core.strings.refused;
	if (!creek.emit_ns.applyCxxVtableSymbolName(state, slotName, arrPtrDoir, recordId, 1UL))
		return doir.core.strings.refused;
	return slotName;
}

private struct VtableDeletingDtorInfo {
	size_t dtorSlotIndex = fp.pointer.notFound;
	doir.core.strings.StringId d0WrapperName = doir.core.strings.unnamed;
	creek.types.TypeId d0FnType = creek.types.invalidType;
	bool ok = true;
}

private VtableDeletingDtorInfo prepareVtableDeletingDtor(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, ref fp.dynarray.DynamicArray!(creek.emit_state.SymbolEntry*) slotsArr) @trusted {
	VtableDeletingDtorInfo info;
	foreach (slotIdx, sym; fp.dynarray.slice(slotsArr)) {
		if (sym !is null && sym.cxxSpecialKind == creek.types.CxxSpecialKind.destructor) {
			info.dtorSlotIndex = slotIdx;
			break;
		}
	}
	if (info.dtorSlotIndex == fp.pointer.notFound) return info;
	if (info.dtorSlotIndex + 1 == fp.dynarray.size(slotsArr)) {
		if (!fp.dynarray.pushBack(slotsArr, cast(creek.emit_state.SymbolEntry*) null)) { info.ok = false; return info; }
	} else if (slotsArr[info.dtorSlotIndex + 1] !is null) {
		cast(void) creek.emit_state.failEmit(state, "virtual destructor occupies two Itanium vtable slots (D1 at slot N, D0 at slot N+1); slot N+1 is already taken");
		info.ok = false;
		return info;
	}
	info.d0FnType = slotsArr[info.dtorSlotIndex].typeId;
	info.d0WrapperName = emitDeletingDtorWrapper(state, recordId, *slotsArr[info.dtorSlotIndex]);
	info.ok = info.d0WrapperName != doir.core.strings.refused;
	return info;
}

private doir.core.strings.StringId emitVtableZtvSymbol(ref creek.emit_state.EmitState state, creek.types.TypeId recordId, doir.core.strings.StringId ztiName, ref fp.dynarray.DynamicArray!(creek.emit_state.SymbolEntry*) slotsArr) @trusted {
	immutable d0Info = prepareVtableDeletingDtor(state, recordId, slotsArr);
	if (!d0Info.ok) return doir.core.strings.refused;
	const slots = fp.dynarray.slice(slotsArr);
	immutable bpType = creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_));
	immutable ztiArrType = creek.types.makeArray(*state.types, bpType, 2);
	immutable ztiPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, ztiArrType), state.typesBlock, *state.strings);
	immutable arrType = creek.types.makeArray(*state.types, bpType, 2 + slots.length);
	immutable arrPtrType = creek.types.makePointer(*state.types, arrType);
	immutable arrDoir = creek.types.ensureDoirType(*state.types, arrType, state.typesBlock, *state.strings);
	immutable arrPtrDoir = creek.types.ensureDoirType(*state.types, arrPtrType, state.typesBlock, *state.strings);
	const reserved = fp.string.slice(creek.types.typeOf(*state.types, recordId).cxxVtableDoirName);
	immutable slotName = reserved.length > 0
		? doir.core.strings.intern(*state.strings, reserved)
		: creek.emit_state.freshName(state, "_c_ztv_");
	immutable doir.core.strings.StringId[1] allocArgs = [arrDoir];
	immutable slotEnt = doir.core.builders.pushCall(state.rootBlock, slotName, arrPtrDoir, doir.core.strings.intern(*state.strings, "std.static.allocate"), allocArgs[]);
	if (slotEnt == ecrs.registry.invalidEntity
		|| !doir.core.builders.addFlags(*state.store, slotEnt, doir.core.components.ast.Flags.Export))
		return doir.core.strings.refused;

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) entries;
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) entryTypes;
	scope(exit) { fp.dynarray.free(entries); fp.dynarray.free(entryTypes); }
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	if (!fp.dynarray.pushBack(entries, doir.core.strings.unnamed) || !fp.dynarray.pushBack(entries, ztiName)
		|| !fp.dynarray.pushBack(entryTypes, bpDoir) || !fp.dynarray.pushBack(entryTypes, ztiPtrDoir))
		return doir.core.strings.refused;
	foreach (slotIdx, sym; slots) {
		if (d0Info.dtorSlotIndex != fp.pointer.notFound && slotIdx == d0Info.dtorSlotIndex + 1 && d0Info.d0WrapperName != doir.core.strings.unnamed) {
			immutable fnPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, d0Info.d0FnType), state.typesBlock, *state.strings);
			immutable addrName = creek.emit_state.freshName(state, "_c_fp_addr_vt_");
			immutable doir.core.strings.StringId[1] fnArgs = [d0Info.d0WrapperName];
			if (doir.core.builders.pushCall(state.rootBlock, addrName, fnPtrDoir, doir.core.strings.intern(*state.strings, "std.functions.address"), fnArgs[]) == ecrs.registry.invalidEntity
				|| !fp.dynarray.pushBack(entries, addrName) || !fp.dynarray.pushBack(entryTypes, fnPtrDoir))
				return doir.core.strings.refused;
			continue;
		}
		if (sym is null) {
			if (!fp.dynarray.pushBack(entries, doir.core.strings.unnamed) || !fp.dynarray.pushBack(entryTypes, bpDoir)) return doir.core.strings.refused;
			continue;
		}
		immutable fnPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, sym.typeId), state.typesBlock, *state.strings);
		const fnRef = fp.string.size(sym.rootDoirName) > 0 ? fp.string.slice(sym.rootDoirName) : fp.string.slice(sym.doirName);
		immutable addrName = creek.emit_state.freshName(state, "_c_fp_addr_vt_");
		immutable doir.core.strings.StringId[1] fnArgs = [doir.core.strings.intern(*state.strings, fnRef)];
		if (doir.core.builders.pushCall(state.rootBlock, addrName, fnPtrDoir, doir.core.strings.intern(*state.strings, "std.functions.address"), fnArgs[]) == ecrs.registry.invalidEntity
			|| !fp.dynarray.pushBack(entries, addrName) || !fp.dynarray.pushBack(entryTypes, fnPtrDoir))
			return doir.core.strings.refused;
	}
	if (!emitStaticPtrArrayInit(state, slotName, arrPtrDoir, fp.dynarray.slice(entries), fp.dynarray.slice(entryTypes)))
		return doir.core.strings.refused;
	if (!creek.emit_ns.applyCxxVtableSymbolName(state, slotName, arrPtrDoir, recordId, 0UL))
		return doir.core.strings.refused;
	return slotName;
}

private bool emitStaticPtrArrayInit(ref creek.emit_state.EmitState state, doir.core.strings.StringId slotName, doir.core.strings.StringId slotPtrDoir, const(doir.core.strings.StringId)[] entryRefs, const(doir.core.strings.StringId)[] entryTypes) @trusted {
	immutable initTypeName = creek.emit_state.freshName(state, "_c_ginit_vt_t_");
	immutable initFnName = creek.emit_state.freshName(state, "_c_ginit_vt_");
	immutable voidId = doir.core.strings.intern(*state.strings, "void");
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable bpDoir = doir.core.strings.intern(*state.strings, "std.byte_pointer");
	immutable bpPtrDoir = creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, creek.types.makePointer(*state.types, creek.types.builtinType(*state.types, creek.types.TypeKind.void_))), state.typesBlock, *state.strings);

	immutable fnEnt = doir.core.builders.pushFunctionType(state.rootBlock, initTypeName, typeId);
	if (fnEnt == ecrs.registry.invalidEntity) return false;
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) callArgs;
	scope(exit) fp.dynarray.free(callArgs);
	immutable dstParam = doir.core.strings.intern(*state.strings, "_dst");
	if (doir.core.builders.pushParameter(*state.store, fnEnt, dstParam, slotPtrDoir) == ecrs.registry.invalidEntity
		|| !fp.dynarray.pushBack(callArgs, slotName))
		return false;
	foreach (index, entryRef; entryRefs) {
		if (entryRef == doir.core.strings.unnamed) continue;
		fp.string.String pName;
		scope(exit) fp.string.free(pName);
		cast(void) fp.string.concatenate(pName, "_e");
		cast(void) fp.string.numbers.appendUnsigned(pName, index);
		immutable pId = doir.core.strings.intern(*state.strings, fp.string.slice(pName));
		if (doir.core.builders.pushParameter(*state.store, fnEnt, pId, entryTypes[index]) == ecrs.registry.invalidEntity
			|| !fp.dynarray.pushBack(callArgs, entryRef))
			return false;
	}
	if (!doir.core.builders.setReturnType(*state.store, fnEnt, voidId))
		return false;
	immutable doir.core.strings.StringId[1] acArgs = [initTypeName];
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "type"), doir.core.strings.intern(*state.strings, "std.types.always_comptime"), acArgs[]) == ecrs.registry.invalidEntity)
		return false;
	auto bodyBlock = doir.core.builders.pushBlock(state.rootBlock, initFnName, initTypeName);
	if (bodyBlock.block == ecrs.registry.invalidEntity) return false;
	if (!populatePtrArrayInitBody(state, bodyBlock, dstParam, bpDoir, bpPtrDoir, entryRefs)) return false;
	if (doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, voidId, initFnName, fp.dynarray.slice(callArgs)) == ecrs.registry.invalidEntity)
		return false;
	immutable doir.core.strings.StringId[1] frArgs = [slotName];
	return doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, slotPtrDoir, doir.core.strings.intern(*state.strings, "std.static.freeze_read_only"), frArgs[]) != ecrs.registry.invalidEntity;
}

private bool populatePtrArrayInitBody(ref creek.emit_state.EmitState state, doir.core.builders.BlockBuilder bodyBlock, doir.core.strings.StringId dstParam, doir.core.strings.StringId bpDoir, doir.core.strings.StringId bpPtrDoir, const(doir.core.strings.StringId)[] entryRefs) @trusted {
	immutable baseName = creek.emit_state.freshName(state, "_vb_");
	immutable doir.core.strings.StringId[1] baseArgs = [dstParam];
	if (doir.core.builders.pushCall(bodyBlock, baseName, bpPtrDoir, doir.core.strings.intern(*state.strings, "std.reinterpret_bits"), baseArgs[]) == ecrs.registry.invalidEntity)
		return false;
	immutable ptrSizeId = doir.core.strings.intern(*state.strings, "std.pointer_sized");
	foreach (index, entryRef; entryRefs) {
		if (entryRef == doir.core.strings.unnamed) continue;
		fp.string.String pName;
		scope(exit) fp.string.free(pName);
		cast(void) fp.string.concatenate(pName, "_e");
		cast(void) fp.string.numbers.appendUnsigned(pName, index);
		immutable pId = doir.core.strings.intern(*state.strings, fp.string.slice(pName));
		immutable idxConst = creek.emit_state.freshName(state, "_vi_");
		immutable elemPtr = creek.emit_state.freshName(state, "_vp_");
		immutable castVal = creek.emit_state.freshName(state, "_vv_");
		if (doir.core.builders.pushConstant(bodyBlock, idxConst, ptrSizeId, doir.core.components.ast.integerConstant(index)) == ecrs.registry.invalidEntity)
			return false;
		immutable doir.core.strings.StringId[2] epArgs = [baseName, idxConst];
		immutable doir.core.strings.StringId[1] cvArgs = [pId];
		immutable doir.core.strings.StringId[2] stArgs = [elemPtr, castVal];
		if (doir.core.builders.pushCall(bodyBlock, elemPtr, bpPtrDoir, doir.core.strings.intern(*state.strings, "std.pointers.element_pointer"), epArgs[]) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(bodyBlock, castVal, bpDoir, doir.core.strings.intern(*state.strings, "std.reinterpret_bits"), cvArgs[]) == ecrs.registry.invalidEntity
			|| doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, bpDoir, doir.core.strings.intern(*state.strings, "std.pointers.store"), stArgs[]) == ecrs.registry.invalidEntity)
			return false;
	}
	immutable doir.core.strings.StringId[1] retArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
	return doir.core.builders.pushCall(bodyBlock, doir.core.strings.unnamed, doir.core.strings.intern(*state.strings, "_"), doir.core.strings.intern(*state.strings, "std.return"), retArgs[]) != ecrs.registry.invalidEntity;
}

private fp.string.String buildItaniumTypeinfoName(ref const creek.emit_state.EmitState state, creek.types.TypeId recordId) {
	const rec = &creek.types.typeOf(*state.types, recordId);
	fp.string.String result;
	fp.dynarray.DynamicArray!size_t chain;
	scope(exit) fp.dynarray.free(chain);
	size_t cursor = rec.ownerNamespace;
	while (cursor != 0 && cursor < fp.dynarray.size(state.namespaces)) {
		cast(void) fp.dynarray.pushBack(chain, cursor);
		cursor = state.namespaces[cursor].parentIndex;
	}
	if (fp.dynarray.size(chain) > 0) cast(void) fp.string.concatenate(result, "N");
	for (size_t index = fp.dynarray.size(chain); index > 0; --index) {
		const seg = fp.string.slice(state.namespaces[chain[index - 1]].name);
		cast(void) fp.string.numbers.appendUnsigned(result, seg.length);
		cast(void) fp.string.concatenate(result, seg);
	}
	const tag = fp.string.slice(rec.tagName);
	cast(void) fp.string.numbers.appendUnsigned(result, tag.length);
	cast(void) fp.string.concatenate(result, tag);
	if (fp.dynarray.size(chain) > 0) cast(void) fp.string.concatenate(result, "E");
	return result;
}

private doir.core.strings.StringId emitSpecialWrapperFnType(ref creek.emit_state.EmitState state, creek.types.TypeId ownerRecord, creek.types.TypeId fnType, bool isCtor) @trusted {
	const fnInfo = &creek.types.typeOf(*state.types, fnType);
	immutable typeName = creek.emit_state.freshName(state, "_ck_spw_t_");
	immutable typeId = doir.core.strings.intern(*state.strings, "type");
	immutable retDoir = isCtor
		? creek.types.ensureDoirType(*state.types, creek.types.makePointer(*state.types, ownerRecord), state.typesBlock, *state.strings)
		: doir.core.strings.intern(*state.strings, "void");
	immutable fnEnt = doir.core.builders.pushFunctionType(state.rootBlock, typeName, typeId);
	if (fnEnt == ecrs.registry.invalidEntity) return doir.core.strings.refused;
	size_t paramOrdinal = 0;
	foreach (index; 0 .. fp.dynarray.size(fnInfo.parameters)) {
		immutable stage = index < fp.dynarray.size(fnInfo.paramStages) ? fnInfo.paramStages[index] : creek.types.ParamStage.runtime_;
		if (stage != creek.types.ParamStage.runtime_) continue;
		fp.string.String pName;
		scope(exit) fp.string.free(pName);
		cast(void) fp.string.concatenate(pName, "_wp");
		cast(void) fp.string.numbers.appendUnsigned(pName, paramOrdinal++);
		immutable pDoir = creek.types.ensureDoirType(*state.types, fnInfo.parameters[index], state.typesBlock, *state.strings);
		if (pDoir == doir.core.strings.refused
			|| doir.core.builders.pushParameter(*state.store, fnEnt, doir.core.strings.intern(*state.strings, fp.string.slice(pName)), pDoir) == ecrs.registry.invalidEntity)
			return doir.core.strings.refused;
	}
	if (!doir.core.builders.setReturnType(*state.store, fnEnt, retDoir))
		return doir.core.strings.refused;
	return typeName;
}

private bool emitConditionalItaniumExport(ref creek.emit_state.EmitState state, doir.core.strings.StringId wrapperName, doir.core.strings.StringId wrapperFnType, creek.types.TypeId ownerRecord, creek.types.TypeId fnType, ulong specialCode, CxxSpecialLinkage linkage) @trusted {
	immutable zeroConst = creek.emit_state.freshName(state, "_ck_iz_");
	immutable condName = creek.emit_state.freshName(state, "_ck_isit_");
	immutable yesName = creek.emit_state.freshName(state, "_ck_ity_");
	immutable noName = creek.emit_state.freshName(state, "_ck_itn_");
	immutable u64Id = doir.core.strings.intern(*state.strings, "compiler.u64");
	immutable u1Id = doir.core.strings.intern(*state.strings, "std.u1");
	immutable blockId = doir.core.strings.intern(*state.strings, "block");
	immutable voidId = doir.core.strings.intern(*state.strings, "void");
	if (doir.core.builders.pushConstant(state.rootBlock, zeroConst, u64Id, doir.core.components.ast.integerConstant(0UL)) == ecrs.registry.invalidEntity)
		return false;
	immutable doir.core.strings.StringId[2] neArgs = [doir.core.strings.intern(*state.strings, "machine.cxx_abi.is_itanium"), zeroConst];
	if (doir.core.builders.pushCall(state.rootBlock, condName, u1Id, doir.core.strings.intern(*state.strings, "std.integer.is_not_equal"), neArgs[]) == ecrs.registry.invalidEntity)
		return false;

	auto yesBlk = doir.core.builders.pushBlock(state.rootBlock, yesName, blockId);
	auto noBlk = doir.core.builders.pushBlock(state.rootBlock, noName, blockId);
	if (yesBlk.block == ecrs.registry.invalidEntity || noBlk.block == ecrs.registry.invalidEntity) return false;

	immutable entName = creek.emit_state.freshName(state, "_ck_we_");
	immutable entType = doir.core.strings.intern(*state.strings, "compiler.entity");
	immutable doir.core.strings.StringId[1] entArgs = [wrapperName];
	immutable doir.core.strings.StringId[2] flagArgs = [entName, doir.core.strings.intern(*state.strings, "compiler.attributes.flag_bits.export_flag")];
	if (doir.core.builders.pushCall(yesBlk, entName, entType, doir.core.strings.intern(*state.strings, "compiler.entity_of"), entArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(yesBlk, doir.core.strings.unnamed, entType, doir.core.strings.intern(*state.strings, "compiler.builder.apply_flag"), flagArgs[]) == ecrs.registry.invalidEntity)
		return false;

	immutable weakComdat = linkage == CxxSpecialLinkage.inlineWeak ? creek.emit_ns.MangleComdatMode.weakComdat : creek.emit_ns.MangleComdatMode.none;
	if (!creek.emit_ns.applyCxxSpecialManglingInBlock(state, yesBlk, wrapperName, wrapperFnType, ownerRecord, fnType, specialCode, weakComdat))
		return false;
	immutable infer = doir.core.strings.intern(*state.strings, "_");
	immutable blockResCallee = doir.core.strings.intern(*state.strings, "std.block_result");
	immutable doir.core.strings.StringId[1] nothingArgs = [doir.core.strings.intern(*state.strings, "std.nothing")];
	if (doir.core.builders.pushCall(yesBlk, doir.core.strings.unnamed, infer, blockResCallee, nothingArgs[]) == ecrs.registry.invalidEntity
		|| doir.core.builders.pushCall(noBlk, doir.core.strings.unnamed, infer, blockResCallee, nothingArgs[]) == ecrs.registry.invalidEntity)
		return false;
	immutable doir.core.strings.StringId[3] ifArgs = [condName, yesName, noName];
	return doir.core.builders.pushCall(state.rootBlock, doir.core.strings.unnamed, voidId, doir.core.strings.intern(*state.strings, "std.if"), ifArgs[]) != ecrs.registry.invalidEntity;
}


// --- internal helpers: RAII diagnostic formatting ----------------------------

private const(char)[] extractLocalIdentFromTarget(ref const creek.emit_state.EmitState state, ecrs.registry.EntityId node) @trusted {
	if (node == ecrs.registry.invalidEntity || state.store is null) return "";
	const raw = creek.emit_types.cstTrimmedText(state, node);
	const(char)[] slice = raw;
	while (slice.length > 0) {
		while (slice.length > 0 && (slice[0] == ' ' || slice[0] == '\t' || slice[0] == '\n')) slice = slice[1 .. $];
		while (slice.length > 0 && (slice[$ - 1] == ' ' || slice[$ - 1] == '\t' || slice[$ - 1] == '\n')) slice = slice[0 .. $ - 1];
		if (slice.length >= 2 && slice[0] == '(' && slice[$ - 1] == ')') {
			slice = slice[1 .. $ - 1];
			continue;
		}
		if (slice.length > 1 && slice[0] == '&') {
			slice = slice[1 .. $];
			continue;
		}
		break;
	}
	if (slice.length == 0) return "";
	foreach (index, byteChar; slice) {
		immutable isAlpha = (byteChar >= 'a' && byteChar <= 'z') || (byteChar >= 'A' && byteChar <= 'Z') || byteChar == '_';
		immutable isDigit = byteChar >= '0' && byteChar <= '9';
		if (index == 0 && !isAlpha) return "";
		if (!isAlpha && !isDigit) return "";
	}
	return slice;
}

private const(char)[] formatRaiiTypeName(ref const creek.types.TypeTable types, creek.types.TypeId typeId) {
	if (typeId == creek.types.invalidType) return "<record>";
	const info = &creek.types.typeOf(types, typeId);
	if (info.kind == creek.types.TypeKind.array) return formatRaiiTypeName(types, info.inner);
	if (fp.string.size(info.cxxTemplateName) > 0) return fp.string.slice(info.cxxTemplateName);
	if (fp.string.size(info.tagName) > 0) return fp.string.slice(info.tagName);
	return "<record>";
}

private void emitMissingDeferWarning(ref creek.emit_state.EmitState state, ref const creek.emit_state.TrackedRaiiLocal entry, RaiiExitKind exitKind) {
	if (!state.warnings.wRaii) return;
	const typeName = formatRaiiTypeName(*state.types, entry.typeId);
	const localName = fp.string.slice(entry.name);
	const hasDtorName = entry.typeId != creek.types.invalidType
		&& fp.string.size(creek.types.typeOf(*state.types, entry.typeId).cxxDestructorName) > 0;
	const dtorName = hasDtorName
		? fp.string.slice(creek.types.typeOf(*state.types, entry.typeId).cxxDestructorName)
		: "destroy";
	fp.string.String message;
	scope(exit) fp.string.free(message);
	if (exitKind == RaiiExitKind.earlyExit)
		cast(void) fp.string.append(message, "local `", localName, "` of RAII type `", typeName, "` is not destroyed on early scope exit; add `defer ", localName, "->", dtorName, "();`");
	else
		cast(void) fp.string.append(message, "local `", localName, "` of RAII type `", typeName, "` has `[[creek::cxx::destructor]]` but no matching `defer`; add `defer ", localName, "->", dtorName, "();`");
	creek.emit_state.emitWarning(state, fp.string.slice(message));
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Attribute normalization, reference kinds, special member validation, and RAII warning tracking work cleanly.
	static import creek.driver;
	static import creek.syntax.grammar;
	static import ecrs.context;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	creek.syntax.grammar.CreekGrammar grammar;
	scope(exit) creek.syntax.grammar.free(grammar);
	assert(creek.syntax.grammar.loadGrammar(grammar, creek.driver.Dialect.creek), "loads creek grammar");
	creek.types.TypeTable types;
	scope(exit) creek.types.free(types);
	assert(creek.types.initialize(types), "initializes type table");
	auto root = doir.core.builders.createRoot(store);
	creek.emit_state.EmitState state;
	scope(exit) creek.emit_state.free(state);
	assert(creek.emit_state.initializeEmitState(state, store, strings, grammar, types, root, creek.emit_state.EmitMode.executable), "initializes emit state");

	immutable rec = creek.types.createRecord(types, creek.types.RecordKind.struct_, "Handle");
	creek.types.markRecordCxxSpecial(types, rec, creek.types.CxxSpecialKind.destructor, "close");
	assert(creek.types.recordNeedsDestruction(types, rec), "destructor record requires destruction");

	state.inFunction = true;
	trackRaiiLocal(state, "h", rec, RaiiTrackMode.tracked);
	checkRaiiLocalsOnScopeExit(state, 1, RaiiExitKind.normal);
	assert(fp.string.contains(fp.string.slice(state.warningText), "defer h->close();"), "warns with concrete defer suggestion");
	popRaiiLocalsAtDepth(state, 1);
	assert(fp.dynarray.size(state.raiiLocals) == 0, "pops tracked RAII local cleanly");
}
