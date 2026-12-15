/// Canonical `libparse` PEG + Pratt grammar loader for Creek and strict ISO C23.
/// Loads [creek.peg](../../creek.peg) once per dialect via `parse.peg.parsePegInto` and parses preprocessed source directly into a shared `ecrs.context.Context`.
module creek.syntax.grammar;

static import creek.driver;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.string;
static import parse.cst;
static import parse.grammar;
static import parse.peg;
static import parse.vm;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Embedded canonical PEG grammar text from `creek.peg`.
enum string creekPegSource = import("creek.peg");

/// Strict C23 dialect overlay keeping plain Creek extension words as ordinary C identifiers.
enum string strictC23Overlay =
	"CreekOnlyKeywords <- !. .\n" ~
	"standalone_type_definition <- !. .\n" ~
	"kw_comptime <- '_Comptime' !IdentContinue _\n" ~
	"kw_defer <- '_Defer' !IdentContinue _\n" ~
	"kw_import <- '_Import' !IdentContinue _\n" ~
	"kw_language <- '_Language' !IdentContinue _\n" ~
	"kw_namespace <- '_Namespace' !IdentContinue _\n" ~
	"kw_type <- '_Type' !IdentContinue _\n" ~
	"kw_unittest <- '_Unittest' !IdentContinue _\n" ~
	"kw_using <- '_Using' !IdentContinue _\n";

/// Start rule selector for parsing a Creek or C23 source buffer.
enum GrammarEntry : ubyte {
	translationUnit, /// Full Phase-7 translation unit (`translation_unit`).
	standaloneExpression, /// Single expression (`standalone_expression`), used for macro promotion.
	standaloneTypeName, /// Single type name (`standalone_type_name`), used for type-macro promotion.
	preprocessingFile, /// Phase-4 preprocessing directive structure (`preprocessing_file`).
}

/// Cached `libparse` rule ids for declarations, types, statements, expressions, and operators.
struct RuleIds {
	parse.grammar.RuleId translationUnit = parse.grammar.invalidRule; /// `translation_unit` rule id.
	parse.grammar.RuleId standaloneExpression = parse.grammar.invalidRule; /// `standalone_expression` rule id.
	parse.grammar.RuleId standaloneTypeName = parse.grammar.invalidRule; /// `standalone_type_name` rule id.
	parse.grammar.RuleId preprocessingFile = parse.grammar.invalidRule; /// `preprocessing_file` rule id.
	parse.grammar.RuleId externalDeclaration = parse.grammar.invalidRule; /// `external_declaration` rule id.
	parse.grammar.RuleId functionDefinition = parse.grammar.invalidRule; /// `function_definition` rule id.
	parse.grammar.RuleId declaration = parse.grammar.invalidRule; /// `declaration` rule id.
	parse.grammar.RuleId staticAssertDeclaration = parse.grammar.invalidRule; /// `static_assert_declaration` rule id.
	parse.grammar.RuleId declarationSpecifiers = parse.grammar.invalidRule; /// `declaration_specifiers` rule id.
	parse.grammar.RuleId storageClassSpecifier = parse.grammar.invalidRule; /// `storage_class_specifier` rule id.
	parse.grammar.RuleId functionSpecifier = parse.grammar.invalidRule; /// `function_specifier` rule id.
	parse.grammar.RuleId alignmentSpecifier = parse.grammar.invalidRule; /// `alignment_specifier` rule id.
	parse.grammar.RuleId concreteTypeSpecifier = parse.grammar.invalidRule; /// `concrete_type_specifier` rule id.
	parse.grammar.RuleId bitintSpecifier = parse.grammar.invalidRule; /// `bitint_specifier` rule id.
	parse.grammar.RuleId atomicTypeSpecifier = parse.grammar.invalidRule; /// `atomic_type_specifier` rule id.
	parse.grammar.RuleId typeofSpecifier = parse.grammar.invalidRule; /// `typeof_specifier` rule id.
	parse.grammar.RuleId typedefOrTypeCall = parse.grammar.invalidRule; /// `typedef_or_type_call` rule id.
	parse.grammar.RuleId structOrUnionSpecifier = parse.grammar.invalidRule; /// `struct_or_union_specifier` rule id.
	parse.grammar.RuleId structOrUnionDefinition = parse.grammar.invalidRule; /// `struct_or_union_definition` rule id.
	parse.grammar.RuleId structOrUnion = parse.grammar.invalidRule; /// `struct_or_union` rule id.
	parse.grammar.RuleId memberDeclaration = parse.grammar.invalidRule; /// `member_declaration` rule id.
	parse.grammar.RuleId memberDeclarator = parse.grammar.invalidRule; /// `member_declarator` rule id.
	parse.grammar.RuleId specifierQualifierList = parse.grammar.invalidRule; /// `specifier_qualifier_list` rule id.
	parse.grammar.RuleId enumSpecifier = parse.grammar.invalidRule; /// `enum_specifier` rule id.
	parse.grammar.RuleId enumDefinition = parse.grammar.invalidRule; /// `enum_definition` rule id.
	parse.grammar.RuleId enumTypeSpecifier = parse.grammar.invalidRule; /// `enum_type_specifier` rule id.
	parse.grammar.RuleId enumerator = parse.grammar.invalidRule; /// `enumerator` rule id.
	parse.grammar.RuleId typeQualifier = parse.grammar.invalidRule; /// `type_qualifier` rule id.
	parse.grammar.RuleId declarator = parse.grammar.invalidRule; /// `declarator` rule id.
	parse.grammar.RuleId directDeclarator = parse.grammar.invalidRule; /// `direct_declarator` rule id.
	parse.grammar.RuleId pointer = parse.grammar.invalidRule; /// `pointer` rule id.
	parse.grammar.RuleId declaratorSuffix = parse.grammar.invalidRule; /// `declarator_suffix` rule id.
	parse.grammar.RuleId arrayDeclaratorSuffix = parse.grammar.invalidRule; /// `array_declarator_suffix` rule id.
	parse.grammar.RuleId functionDeclaratorSuffix = parse.grammar.invalidRule; /// `function_declarator_suffix` rule id.
	parse.grammar.RuleId parameterTypeList = parse.grammar.invalidRule; /// `parameter_type_list` rule id.
	parse.grammar.RuleId parameterDeclaration = parse.grammar.invalidRule; /// `parameter_declaration` rule id.
	parse.grammar.RuleId abstractDeclarator = parse.grammar.invalidRule; /// `abstract_declarator` rule id.
	parse.grammar.RuleId directAbstractDeclarator = parse.grammar.invalidRule; /// `direct_abstract_declarator` rule id.
	parse.grammar.RuleId typeName = parse.grammar.invalidRule; /// `type_name` rule id.
	parse.grammar.RuleId initDeclarator = parse.grammar.invalidRule; /// `init_declarator` rule id.
	parse.grammar.RuleId gnuAsmLabel = parse.grammar.invalidRule; /// `gnu_asm_label` rule id.
	parse.grammar.RuleId initializer = parse.grammar.invalidRule; /// `initializer` rule id.
	parse.grammar.RuleId bracedInitializer = parse.grammar.invalidRule; /// `braced_initializer` rule id.
	parse.grammar.RuleId initializerList = parse.grammar.invalidRule; /// `initializer_list` rule id.
	parse.grammar.RuleId designation = parse.grammar.invalidRule; /// `designation` rule id.
	parse.grammar.RuleId designator = parse.grammar.invalidRule; /// `designator` rule id.
	parse.grammar.RuleId blockExpression = parse.grammar.invalidRule; /// `block_expression` rule id.
	parse.grammar.RuleId blockItem = parse.grammar.invalidRule; /// `block_item` rule id.
	parse.grammar.RuleId labeledItem = parse.grammar.invalidRule; /// `labeled_item` rule id.
	parse.grammar.RuleId label = parse.grammar.invalidRule; /// `label` rule id.
	parse.grammar.RuleId statement = parse.grammar.invalidRule; /// `statement` rule id.
	parse.grammar.RuleId unlabeledStatement = parse.grammar.invalidRule; /// `unlabeled_statement` rule id.
	parse.grammar.RuleId expressionStatement = parse.grammar.invalidRule; /// `expression_statement` rule id.
	parse.grammar.RuleId selectionStatement = parse.grammar.invalidRule; /// `selection_statement` rule id.
	parse.grammar.RuleId iterationStatement = parse.grammar.invalidRule; /// `iteration_statement` rule id.
	parse.grammar.RuleId forHeader = parse.grammar.invalidRule; /// `for_header` rule id.
	parse.grammar.RuleId forInit = parse.grammar.invalidRule; /// `for_init` rule id.
	parse.grammar.RuleId jumpStatement = parse.grammar.invalidRule; /// `jump_statement` rule id.
	parse.grammar.RuleId tailExpression = parse.grammar.invalidRule; /// `tail_expression` rule id.
	parse.grammar.RuleId expression = parse.grammar.invalidRule; /// `expression` rule id.
	parse.grammar.RuleId assignmentExpression = parse.grammar.invalidRule; /// `assignment_expression` rule id.
	parse.grammar.RuleId assignmentOperator = parse.grammar.invalidRule; /// `assignment_operator` rule id.
	parse.grammar.RuleId conditionalExpression = parse.grammar.invalidRule; /// `conditional_expression` rule id.
	parse.grammar.RuleId constantExpression = parse.grammar.invalidRule; /// `constant_expression` rule id.
	parse.grammar.RuleId binaryExpression = parse.grammar.invalidRule; /// `binary_expression` rule id.
	parse.grammar.RuleId castExpression = parse.grammar.invalidRule; /// `cast_expression` rule id.
	parse.grammar.RuleId unaryExpression = parse.grammar.invalidRule; /// `unary_expression` rule id.
	parse.grammar.RuleId unaryOperator = parse.grammar.invalidRule; /// `unary_operator` rule id.
	parse.grammar.RuleId postfixExpression = parse.grammar.invalidRule; /// `postfix_expression` rule id.
	parse.grammar.RuleId compoundLiteral = parse.grammar.invalidRule; /// `compound_literal` rule id.
	parse.grammar.RuleId postfixSuffix = parse.grammar.invalidRule; /// `postfix_suffix` rule id.
	parse.grammar.RuleId argumentExpression = parse.grammar.invalidRule; /// `argument_expression` rule id.
	parse.grammar.RuleId typeArgument = parse.grammar.invalidRule; /// `type_argument` rule id.
	parse.grammar.RuleId concreteTypeName = parse.grammar.invalidRule; /// `concrete_type_name` rule id.
	parse.grammar.RuleId typeCallArgument = parse.grammar.invalidRule; /// `type_call_argument` rule id.
	parse.grammar.RuleId primaryExpression = parse.grammar.invalidRule; /// `primary_expression` rule id.
	parse.grammar.RuleId genericSelection = parse.grammar.invalidRule; /// `generic_selection` rule id.
	parse.grammar.RuleId genericAssociation = parse.grammar.invalidRule; /// `generic_association` rule id.
	parse.grammar.RuleId ifExpression = parse.grammar.invalidRule; /// `if_expression` rule id.
	parse.grammar.RuleId branchExpression = parse.grammar.invalidRule; /// `branch_expression` rule id.
	parse.grammar.RuleId loopExpression = parse.grammar.invalidRule; /// `loop_expression` rule id.
	parse.grammar.RuleId labeledExpression = parse.grammar.invalidRule; /// `labeled_expression` rule id.
	parse.grammar.RuleId deferStatement = parse.grammar.invalidRule; /// `defer_statement` rule id.
	parse.grammar.RuleId importDeclaration = parse.grammar.invalidRule; /// `import_declaration` rule id.
	parse.grammar.RuleId namespaceDeclaration = parse.grammar.invalidRule; /// `namespace_declaration` rule id.
	parse.grammar.RuleId usingDeclaration = parse.grammar.invalidRule; /// `using_declaration` rule id.
	parse.grammar.RuleId languageBlock = parse.grammar.invalidRule; /// `language_block` rule id.
	parse.grammar.RuleId matchingBraces = parse.grammar.invalidRule; /// `matching_braces` rule id.
	parse.grammar.RuleId unittestDeclaration = parse.grammar.invalidRule; /// `unittest_declaration` rule id.
	parse.grammar.RuleId standaloneTypeDefinition = parse.grammar.invalidRule; /// `standalone_type_definition` rule id.
	parse.grammar.RuleId comptimeTopItem = parse.grammar.invalidRule; /// `comptime_top_item` rule id.
	parse.grammar.RuleId comptimeIfTop = parse.grammar.invalidRule; /// `comptime_if_top` rule id.
	parse.grammar.RuleId comptimeLoopTop = parse.grammar.invalidRule; /// `comptime_loop_top` rule id.
	parse.grammar.RuleId comptimeTopBlock = parse.grammar.invalidRule; /// `comptime_top_block` rule id.
	parse.grammar.RuleId comptimeStatement = parse.grammar.invalidRule; /// `comptime_statement` rule id.
	parse.grammar.RuleId comptimeMemberItem = parse.grammar.invalidRule; /// `comptime_member_item` rule id.
	parse.grammar.RuleId comptimeMemberBlock = parse.grammar.invalidRule; /// `comptime_member_block` rule id.
	parse.grammar.RuleId typeExpression = parse.grammar.invalidRule; /// `type_expression` rule id.
	parse.grammar.RuleId attributeSpecifier = parse.grammar.invalidRule; /// `attribute_specifier` rule id.
	parse.grammar.RuleId attributeSpecifierSeq = parse.grammar.invalidRule; /// `attribute_specifier_seq` rule id.
	parse.grammar.RuleId declPostfixSpec = parse.grammar.invalidRule; /// `decl_postfix_spec` rule id.
	parse.grammar.RuleId typeQualifierList = parse.grammar.invalidRule; /// `type_qualifier_list` rule id.
	parse.grammar.RuleId concreteDeclSpecifiers = parse.grammar.invalidRule; /// `concrete_declaration_specifiers` rule id.
	parse.grammar.RuleId typedefDeclSpecifiers = parse.grammar.invalidRule; /// `typedef_declaration_specifiers` rule id.
	parse.grammar.RuleId inferredDeclSpecifiers = parse.grammar.invalidRule; /// `inferred_declaration_specifiers` rule id.
	parse.grammar.RuleId nonTypeDeclSpecifier = parse.grammar.invalidRule; /// `non_type_declaration_specifier` rule id.
	parse.grammar.RuleId nonTypeQualSpecifier = parse.grammar.invalidRule; /// `non_type_qualifier_specifier` rule id.
	parse.grammar.RuleId gnuAttributeSpecifier = parse.grammar.invalidRule; /// `gnu_attribute_specifier` rule id.
	parse.grammar.RuleId attribute = parse.grammar.invalidRule; /// `attribute` rule id.
	parse.grammar.RuleId attributeToken = parse.grammar.invalidRule; /// `attribute_token` rule id.
	parse.grammar.RuleId attributeArgumentClause = parse.grammar.invalidRule; /// `attribute_argument_clause` rule id.
	parse.grammar.RuleId qualifiedIdentifier = parse.grammar.invalidRule; /// `qualified_identifier` rule id.
	parse.grammar.RuleId identifier = parse.grammar.invalidRule; /// `Identifier` rule id.
	parse.grammar.RuleId rawIdentifier = parse.grammar.invalidRule; /// `RawIdentifier` token rule id.
	parse.grammar.RuleId constant = parse.grammar.invalidRule; /// `constant` rule id.
	parse.grammar.RuleId integerConstant = parse.grammar.invalidRule; /// `integer_constant` rule id.
	parse.grammar.RuleId floatingConstant = parse.grammar.invalidRule; /// `floating_constant` rule id.
	parse.grammar.RuleId characterConstant = parse.grammar.invalidRule; /// `character_constant` rule id.
	parse.grammar.RuleId predefinedConstant = parse.grammar.invalidRule; /// `predefined_constant` rule id.
	parse.grammar.RuleId stringLiteral = parse.grammar.invalidRule; /// `string_literal` rule id.
	parse.grammar.RuleId headerAngleLiteral = parse.grammar.invalidRule; /// `header_angle_literal` rule id.
	parse.grammar.RuleId opMul = parse.grammar.invalidRule; /// Pratt `*` arm rule id.
	parse.grammar.RuleId opDiv = parse.grammar.invalidRule; /// Pratt `/` arm rule id.
	parse.grammar.RuleId opRem = parse.grammar.invalidRule; /// Pratt `%` arm rule id.
	parse.grammar.RuleId opAdd = parse.grammar.invalidRule; /// Pratt `+` arm rule id.
	parse.grammar.RuleId opSub = parse.grammar.invalidRule; /// Pratt `-` arm rule id.
	parse.grammar.RuleId opShl = parse.grammar.invalidRule; /// Pratt `<<` arm rule id.
	parse.grammar.RuleId opShr = parse.grammar.invalidRule; /// Pratt `>>` arm rule id.
	parse.grammar.RuleId opLe = parse.grammar.invalidRule; /// Pratt `<=` arm rule id.
	parse.grammar.RuleId opGe = parse.grammar.invalidRule; /// Pratt `>=` arm rule id.
	parse.grammar.RuleId opLt = parse.grammar.invalidRule; /// Pratt `<` arm rule id.
	parse.grammar.RuleId opGt = parse.grammar.invalidRule; /// Pratt `>` arm rule id.
	parse.grammar.RuleId opEq = parse.grammar.invalidRule; /// Pratt `==` arm rule id.
	parse.grammar.RuleId opNe = parse.grammar.invalidRule; /// Pratt `!=` arm rule id.
	parse.grammar.RuleId opBitAnd = parse.grammar.invalidRule; /// Pratt `&` arm rule id.
	parse.grammar.RuleId opBitXor = parse.grammar.invalidRule; /// Pratt `^` arm rule id.
	parse.grammar.RuleId opBitOr = parse.grammar.invalidRule; /// Pratt `|` arm rule id.
	parse.grammar.RuleId opLogAnd = parse.grammar.invalidRule; /// Pratt `&&` arm rule id.
	parse.grammar.RuleId opLogOr = parse.grammar.invalidRule; /// Pratt `||` arm rule id.
}

/// Compiled `libparse` grammar and cached rule table for one Creek dialect.
/// Release with `scope(exit) free(grammar)`.
struct CreekGrammar {
	parse.grammar.CompiledGrammar compiled; /// Compiled `libparse` bytecode grammar; owned.
	RuleIds rules; /// Cached `RuleId` handles into `compiled`.
	creek.driver.Dialect dialect = creek.driver.Dialect.strictC23; /// Active language dialect.
	bool ready = false; /// True when `compiled` and `rules` are populated and valid.
}


// --- lifecycle ---------------------------------------------------------------

/// Loads and compiles `creek.peg` for `dialect` into `grammar`.
/// Returns false on allocation refusal or grammar load error, leaving `grammar` cleared.
///
/// Params:
///   grammar = Target grammar handle to populate.
///   dialect = Language dialect (`strictC23` or `creek`).
///
/// Returns: True on success, or false on failure or allocation refusal.
///
/// Examples:
/// ---
/// static import creek.driver;
/// CreekGrammar grammar;
/// scope(exit) free(grammar);
/// assert(loadGrammar(grammar, creek.driver.Dialect.creek));
/// assert(validateInvariants(grammar));
/// ---
bool loadGrammar(ref CreekGrammar grammar, creek.driver.Dialect dialect) @trusted {
	free(grammar);

	parse.grammar.Grammar builder;
	scope(exit) parse.grammar.free(builder);
	auto baseLoad = parse.peg.parsePegInto(builder, creekPegSource);
	scope(exit) parse.peg.free(baseLoad);
	if (!baseLoad.ok) return false;

	if (dialect == creek.driver.Dialect.strictC23) {
		auto overlayLoad = parse.peg.parsePegInto(builder, strictC23Overlay);
		scope(exit) parse.peg.free(overlayLoad);
		if (!overlayLoad.ok) return false;
	}

	grammar.compiled = parse.grammar.compileGrammar(builder);
	if (!grammar.compiled.ok) {
		free(grammar);
		return false;
	}

	grammar.dialect = dialect;
	cacheAllRuleIds(grammar.compiled, grammar.rules);
	grammar.ready = grammar.rules.translationUnit != parse.grammar.invalidRule
		&& grammar.rules.binaryExpression != parse.grammar.invalidRule
		&& grammar.rules.opAdd != parse.grammar.invalidRule;
	if (!grammar.ready) {
		free(grammar);
		return false;
	}

	assert(validateInvariants(grammar), "loaded grammar satisfies invariants");
	return true;
}

/// Releases all owned bytecode and tables in `grammar`, leaving it empty.
///
/// Params:
///   grammar = Grammar handle to release.
///
/// Examples:
/// ---
/// CreekGrammar grammar;
/// free(grammar);
/// assert(!grammar.ready);
/// ---
void free(ref CreekGrammar grammar) {
	parse.grammar.free(grammar.compiled);
	grammar = CreekGrammar.init;

	assert(!grammar.ready, "freed grammar is marked not ready");
}


// --- parsing -----------------------------------------------------------------

/// Parses `source` directly into `store` starting at `entry` using `grammar`.
/// Diagnostics and CST entities are written directly into `store` with zero intermediate AST copies.
///
/// Params:
///   grammar = Loaded and compiled Creek grammar.
///   store = Shared ECRS context receiving the CST entities.
///   source = Preprocessed UTF-8 source buffer.
///   entry = Start rule to execute.
///   options = Optional `libparse` VM bounds and repair settings.
///
/// Returns: `parse.vm.ParseIntoResult` containing the CST root entity and status.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import ecrs.context;
/// CreekGrammar grammar;
/// scope(exit) free(grammar);
/// assert(loadGrammar(grammar, creek.driver.Dialect.strictC23));
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto parsed = parseInto(grammar, store, "int main(void) { return 0; }");
/// assert(parsed.ok);
/// ---
parse.vm.ParseIntoResult parseInto(ref const CreekGrammar grammar, ref ecrs.context.Context store, const(char)[] source, GrammarEntry entry = GrammarEntry.translationUnit, parse.vm.ParseOptions options = parse.vm.ParseOptions.init) @trusted {
	assert(validateInvariants(grammar), "grammar must be loaded before parseInto");

	immutable startRule = startRuleFor(grammar.rules, entry);
	return parse.vm.parseInto(grammar.compiled, store, source, startRule, options);
}

/// Parses `source` into a self-contained `parse.vm.ParseResult` starting at `entry`.
/// Caller releases the returned result with `parse.vm.free`.
///
/// Params:
///   grammar = Loaded and compiled Creek grammar.
///   source = UTF-8 source buffer to parse.
///   entry = Start rule to execute.
///   options = Optional `libparse` VM bounds and repair settings.
///
/// Returns: Self-contained `parse.vm.ParseResult` holding the ECRS CST and diagnostics.
///
/// Examples:
/// ---
/// static import creek.driver;
/// static import parse.vm;
/// CreekGrammar grammar;
/// scope(exit) free(grammar);
/// assert(loadGrammar(grammar, creek.driver.Dialect.creek));
/// auto parsed = parseDocument(grammar, "int add(int a, int b) { a + b }");
/// scope(exit) parse.vm.free(parsed);
/// assert(parsed.ok);
/// ---
parse.vm.ParseResult parseDocument(ref const CreekGrammar grammar, const(char)[] source, GrammarEntry entry = GrammarEntry.translationUnit, parse.vm.ParseOptions options = parse.vm.ParseOptions.init) @trusted {
	assert(validateInvariants(grammar), "grammar must be loaded before parseDocument");

	parse.vm.ParseResult output;
	output.tree.store = ecrs.context.create();
	immutable intoResult = parseInto(grammar, output.tree.store, source, entry, options);
	output.tree.root = intoResult.root;
	output.stepsExecuted = intoResult.stepsExecuted;
	output.errorCount = intoResult.errorCount;
	output.ok = intoResult.ok;
	output.allocationFailed = intoResult.allocationFailed;
	return output;
}

/// Verifies structural invariants of `grammar`.
///
/// Params:
///   grammar = Grammar handle to inspect.
///
/// Returns: True when `grammar` is either empty or compiled with valid cached start rule ids.
///
/// Examples:
/// ---
/// CreekGrammar empty;
/// assert(validateInvariants(empty));
/// ---
bool validateInvariants(ref const CreekGrammar grammar) {
	if (!grammar.ready) return !grammar.compiled.ok;
	if (!grammar.compiled.ok) return false;
	immutable count = fp.dynarray.size(grammar.compiled.rules);
	return grammar.rules.translationUnit < count
		&& grammar.rules.standaloneExpression < count
		&& grammar.rules.standaloneTypeName < count
		&& grammar.rules.preprocessingFile < count;
}


// --- helpers -----------------------------------------------------------------

private parse.grammar.RuleId startRuleFor(ref const RuleIds rules, GrammarEntry entry) {
	final switch (entry) {
		case GrammarEntry.translationUnit:
			return rules.translationUnit;
		case GrammarEntry.standaloneExpression:
			return rules.standaloneExpression;
		case GrammarEntry.standaloneTypeName:
			return rules.standaloneTypeName;
		case GrammarEntry.preprocessingFile:
			return rules.preprocessingFile;
	}
}

private void cacheAllRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	cacheDeclarationRuleIds(compiled, rules);
	cacheStatementAndExprRuleIds(compiled, rules);
	cacheOperatorRuleIds(compiled, rules);
}

private void cacheDeclarationRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.translationUnit = parse.grammar.findCompiledRule(compiled, "translation_unit");
	rules.standaloneExpression = parse.grammar.findCompiledRule(compiled, "standalone_expression");
	rules.standaloneTypeName = parse.grammar.findCompiledRule(compiled, "standalone_type_name");
	rules.preprocessingFile = parse.grammar.findCompiledRule(compiled, "preprocessing_file");
	rules.externalDeclaration = parse.grammar.findCompiledRule(compiled, "external_declaration");
	rules.functionDefinition = parse.grammar.findCompiledRule(compiled, "function_definition");
	rules.declaration = parse.grammar.findCompiledRule(compiled, "declaration");
	rules.staticAssertDeclaration = parse.grammar.findCompiledRule(compiled, "static_assert_declaration");
	rules.declarationSpecifiers = parse.grammar.findCompiledRule(compiled, "declaration_specifiers");
	rules.storageClassSpecifier = parse.grammar.findCompiledRule(compiled, "storage_class_specifier");
	rules.functionSpecifier = parse.grammar.findCompiledRule(compiled, "function_specifier");
	rules.alignmentSpecifier = parse.grammar.findCompiledRule(compiled, "alignment_specifier");
	rules.concreteTypeSpecifier = parse.grammar.findCompiledRule(compiled, "concrete_type_specifier");
	rules.bitintSpecifier = parse.grammar.findCompiledRule(compiled, "bitint_specifier");
	rules.atomicTypeSpecifier = parse.grammar.findCompiledRule(compiled, "atomic_type_specifier");
	rules.typeofSpecifier = parse.grammar.findCompiledRule(compiled, "typeof_specifier");
	rules.typedefOrTypeCall = parse.grammar.findCompiledRule(compiled, "typedef_or_type_call");
	rules.structOrUnionSpecifier = parse.grammar.findCompiledRule(compiled, "struct_or_union_specifier");
	rules.structOrUnionDefinition = parse.grammar.findCompiledRule(compiled, "struct_or_union_definition");
	rules.structOrUnion = parse.grammar.findCompiledRule(compiled, "struct_or_union");
	rules.memberDeclaration = parse.grammar.findCompiledRule(compiled, "member_declaration");
	rules.memberDeclarator = parse.grammar.findCompiledRule(compiled, "member_declarator");
	rules.specifierQualifierList = parse.grammar.findCompiledRule(compiled, "specifier_qualifier_list");
	rules.enumSpecifier = parse.grammar.findCompiledRule(compiled, "enum_specifier");
	rules.enumDefinition = parse.grammar.findCompiledRule(compiled, "enum_definition");
	rules.enumTypeSpecifier = parse.grammar.findCompiledRule(compiled, "enum_type_specifier");
	rules.enumerator = parse.grammar.findCompiledRule(compiled, "enumerator");
	rules.typeQualifier = parse.grammar.findCompiledRule(compiled, "type_qualifier");
	rules.declarator = parse.grammar.findCompiledRule(compiled, "declarator");
	rules.directDeclarator = parse.grammar.findCompiledRule(compiled, "direct_declarator");
	rules.pointer = parse.grammar.findCompiledRule(compiled, "pointer");
	rules.declaratorSuffix = parse.grammar.findCompiledRule(compiled, "declarator_suffix");
	rules.arrayDeclaratorSuffix = parse.grammar.findCompiledRule(compiled, "array_declarator_suffix");
	rules.functionDeclaratorSuffix = parse.grammar.findCompiledRule(compiled, "function_declarator_suffix");
	rules.parameterTypeList = parse.grammar.findCompiledRule(compiled, "parameter_type_list");
	rules.parameterDeclaration = parse.grammar.findCompiledRule(compiled, "parameter_declaration");
	rules.abstractDeclarator = parse.grammar.findCompiledRule(compiled, "abstract_declarator");
	rules.directAbstractDeclarator = parse.grammar.findCompiledRule(compiled, "direct_abstract_declarator");
	rules.typeName = parse.grammar.findCompiledRule(compiled, "type_name");
	rules.initDeclarator = parse.grammar.findCompiledRule(compiled, "init_declarator");
	rules.gnuAsmLabel = parse.grammar.findCompiledRule(compiled, "gnu_asm_label");
	rules.initializer = parse.grammar.findCompiledRule(compiled, "initializer");
	rules.bracedInitializer = parse.grammar.findCompiledRule(compiled, "braced_initializer");
	rules.initializerList = parse.grammar.findCompiledRule(compiled, "initializer_list");
	rules.designation = parse.grammar.findCompiledRule(compiled, "designation");
	rules.designator = parse.grammar.findCompiledRule(compiled, "designator");
}

private void cacheStatementAndExprRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.blockExpression = parse.grammar.findCompiledRule(compiled, "block_expression");
	rules.blockItem = parse.grammar.findCompiledRule(compiled, "block_item");
	rules.labeledItem = parse.grammar.findCompiledRule(compiled, "labeled_item");
	rules.label = parse.grammar.findCompiledRule(compiled, "label");
	rules.statement = parse.grammar.findCompiledRule(compiled, "statement");
	rules.unlabeledStatement = parse.grammar.findCompiledRule(compiled, "unlabeled_statement");
	rules.expressionStatement = parse.grammar.findCompiledRule(compiled, "expression_statement");
	rules.selectionStatement = parse.grammar.findCompiledRule(compiled, "selection_statement");
	rules.iterationStatement = parse.grammar.findCompiledRule(compiled, "iteration_statement");
	rules.forHeader = parse.grammar.findCompiledRule(compiled, "for_header");
	rules.forInit = parse.grammar.findCompiledRule(compiled, "for_init");
	rules.jumpStatement = parse.grammar.findCompiledRule(compiled, "jump_statement");
	rules.tailExpression = parse.grammar.findCompiledRule(compiled, "tail_expression");
	rules.expression = parse.grammar.findCompiledRule(compiled, "expression");
	rules.assignmentExpression = parse.grammar.findCompiledRule(compiled, "assignment_expression");
	rules.assignmentOperator = parse.grammar.findCompiledRule(compiled, "assignment_operator");
	rules.conditionalExpression = parse.grammar.findCompiledRule(compiled, "conditional_expression");
	rules.constantExpression = parse.grammar.findCompiledRule(compiled, "constant_expression");
	rules.binaryExpression = parse.grammar.findCompiledRule(compiled, "binary_expression");
	rules.castExpression = parse.grammar.findCompiledRule(compiled, "cast_expression");
	rules.unaryExpression = parse.grammar.findCompiledRule(compiled, "unary_expression");
	rules.unaryOperator = parse.grammar.findCompiledRule(compiled, "unary_operator");
	rules.postfixExpression = parse.grammar.findCompiledRule(compiled, "postfix_expression");
	rules.compoundLiteral = parse.grammar.findCompiledRule(compiled, "compound_literal");
	rules.postfixSuffix = parse.grammar.findCompiledRule(compiled, "postfix_suffix");
	rules.argumentExpression = parse.grammar.findCompiledRule(compiled, "argument_expression");
	rules.typeArgument = parse.grammar.findCompiledRule(compiled, "type_argument");
	rules.concreteTypeName = parse.grammar.findCompiledRule(compiled, "concrete_type_name");
	rules.typeCallArgument = parse.grammar.findCompiledRule(compiled, "type_call_argument");
	rules.primaryExpression = parse.grammar.findCompiledRule(compiled, "primary_expression");
	rules.genericSelection = parse.grammar.findCompiledRule(compiled, "generic_selection");
	rules.genericAssociation = parse.grammar.findCompiledRule(compiled, "generic_association");
	rules.ifExpression = parse.grammar.findCompiledRule(compiled, "if_expression");
	rules.branchExpression = parse.grammar.findCompiledRule(compiled, "branch_expression");
	rules.loopExpression = parse.grammar.findCompiledRule(compiled, "loop_expression");
	rules.labeledExpression = parse.grammar.findCompiledRule(compiled, "labeled_expression");
	rules.deferStatement = parse.grammar.findCompiledRule(compiled, "defer_statement");
	rules.importDeclaration = parse.grammar.findCompiledRule(compiled, "import_declaration");
	rules.namespaceDeclaration = parse.grammar.findCompiledRule(compiled, "namespace_declaration");
	rules.usingDeclaration = parse.grammar.findCompiledRule(compiled, "using_declaration");
	rules.languageBlock = parse.grammar.findCompiledRule(compiled, "language_block");
	rules.matchingBraces = parse.grammar.findCompiledRule(compiled, "matching_braces");
	rules.unittestDeclaration = parse.grammar.findCompiledRule(compiled, "unittest_declaration");
	rules.standaloneTypeDefinition = parse.grammar.findCompiledRule(compiled, "standalone_type_definition");
	rules.comptimeTopItem = parse.grammar.findCompiledRule(compiled, "comptime_top_item");
	rules.comptimeIfTop = parse.grammar.findCompiledRule(compiled, "comptime_if_top");
	rules.comptimeLoopTop = parse.grammar.findCompiledRule(compiled, "comptime_loop_top");
	rules.comptimeTopBlock = parse.grammar.findCompiledRule(compiled, "comptime_top_block");
	rules.comptimeStatement = parse.grammar.findCompiledRule(compiled, "comptime_statement");
	rules.comptimeMemberItem = parse.grammar.findCompiledRule(compiled, "comptime_member_item");
	rules.comptimeMemberBlock = parse.grammar.findCompiledRule(compiled, "comptime_member_block");
	rules.typeExpression = parse.grammar.findCompiledRule(compiled, "type_expression");
	cacheAttributeRuleIds(compiled, rules);
	rules.qualifiedIdentifier = parse.grammar.findCompiledRule(compiled, "qualified_identifier");
	rules.identifier = parse.grammar.findCompiledRule(compiled, "Identifier");
	rules.rawIdentifier = parse.grammar.findCompiledRule(compiled, "RawIdentifier");
	rules.constant = parse.grammar.findCompiledRule(compiled, "constant");
	rules.integerConstant = parse.grammar.findCompiledRule(compiled, "integer_constant");
	rules.floatingConstant = parse.grammar.findCompiledRule(compiled, "floating_constant");
	rules.characterConstant = parse.grammar.findCompiledRule(compiled, "character_constant");
	rules.predefinedConstant = parse.grammar.findCompiledRule(compiled, "predefined_constant");
	rules.stringLiteral = parse.grammar.findCompiledRule(compiled, "string_literal");
	rules.headerAngleLiteral = parse.grammar.findCompiledRule(compiled, "header_angle_literal");
}

private void cacheAttributeRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.attributeSpecifier = parse.grammar.findCompiledRule(compiled, "attribute_specifier");
	rules.attributeSpecifierSeq = parse.grammar.findCompiledRule(compiled, "attribute_specifier_seq");
	rules.declPostfixSpec = parse.grammar.findCompiledRule(compiled, "decl_postfix_spec");
	rules.typeQualifierList = parse.grammar.findCompiledRule(compiled, "type_qualifier_list");
	rules.concreteDeclSpecifiers = parse.grammar.findCompiledRule(compiled, "concrete_declaration_specifiers");
	rules.typedefDeclSpecifiers = parse.grammar.findCompiledRule(compiled, "typedef_declaration_specifiers");
	rules.inferredDeclSpecifiers = parse.grammar.findCompiledRule(compiled, "inferred_declaration_specifiers");
	rules.nonTypeDeclSpecifier = parse.grammar.findCompiledRule(compiled, "non_type_declaration_specifier");
	rules.nonTypeQualSpecifier = parse.grammar.findCompiledRule(compiled, "non_type_qualifier_specifier");
	rules.gnuAttributeSpecifier = parse.grammar.findCompiledRule(compiled, "gnu_attribute_specifier");
	rules.attribute = parse.grammar.findCompiledRule(compiled, "attribute");
	rules.attributeToken = parse.grammar.findCompiledRule(compiled, "attribute_token");
	rules.attributeArgumentClause = parse.grammar.findCompiledRule(compiled, "attribute_argument_clause");
}

private void cacheOperatorRuleIds(ref const parse.grammar.CompiledGrammar compiled, ref RuleIds rules) {
	rules.opMul = parse.grammar.findCompiledRule(compiled, "op_mul");
	rules.opDiv = parse.grammar.findCompiledRule(compiled, "op_div");
	rules.opRem = parse.grammar.findCompiledRule(compiled, "op_rem");
	rules.opAdd = parse.grammar.findCompiledRule(compiled, "op_add");
	rules.opSub = parse.grammar.findCompiledRule(compiled, "op_sub");
	rules.opShl = parse.grammar.findCompiledRule(compiled, "op_shl");
	rules.opShr = parse.grammar.findCompiledRule(compiled, "op_shr");
	rules.opLe = parse.grammar.findCompiledRule(compiled, "op_le");
	rules.opGe = parse.grammar.findCompiledRule(compiled, "op_ge");
	rules.opLt = parse.grammar.findCompiledRule(compiled, "op_lt");
	rules.opGt = parse.grammar.findCompiledRule(compiled, "op_gt");
	rules.opEq = parse.grammar.findCompiledRule(compiled, "op_eq");
	rules.opNe = parse.grammar.findCompiledRule(compiled, "op_ne");
	rules.opBitAnd = parse.grammar.findCompiledRule(compiled, "op_bit_and");
	rules.opBitXor = parse.grammar.findCompiledRule(compiled, "op_bit_xor");
	rules.opBitOr = parse.grammar.findCompiledRule(compiled, "op_bit_or");
	rules.opLogAnd = parse.grammar.findCompiledRule(compiled, "op_log_and");
	rules.opLogOr = parse.grammar.findCompiledRule(compiled, "op_log_or");
}

version(unittest) {
	// bounded: `parse.cst.maxCstDepth`, bounded CST recursion depth
	private size_t countCstRule(ref const ecrs.context.Context store, ecrs.registry.EntityId node, parse.grammar.RuleId targetRule, size_t depth = 0) @trusted {
		assert(depth < parse.cst.maxCstDepth, "CST traversal depth within bound");
		size_t total = parse.cst.syntaxNodeOf(store, node).ruleId == targetRule ? 1 : 0;
		foreach (child; parse.cst.childrenOf(store, node))
			total += countCstRule(store, child, targetRule, depth + 1);
		return total;
	}
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Full C23 and Creek grammar corpus parses cleanly and round-trips losslessly through `libparse`.
	CreekGrammar grammar;
	scope(exit) free(grammar);
	assert(loadGrammar(grammar, creek.driver.Dialect.creek), "creek grammar loads");

	static immutable string[12] acceptCases = [
		// c23_literals_and_types
		"constexpr int mask = 0b1010'0101u;\n" ~
		"constexpr long long big = 1'000'000'000LL;\n" ~
		"constexpr _BitInt(24) packed = 0x12'34'56wb;\n" ~
		"constexpr double ratio = 0x1.8p+1;\n" ~
		"constexpr _Decimal64 dec = 3.14dd;\n" ~
		"constexpr char ch = u8'A';\n" ~
		"void *empty_ptr = nullptr;\n" ~
		"bool flag = true && !false;\n" ~
		"static_assert(sizeof(int) >= 2);\n" ~
		"static_assert(alignof(double) >= 1, \"aligned\");\n",
		// c23_enums_attributes_typeof_auto
		"enum Color : unsigned char { RED = 0, GREEN [[deprecated(\"use emerald\")]] = 1, BLUE = 2, };\n" ~
		"struct [[gnu::packed]] Header { alignas(8) unsigned int magic; unsigned short flags : 4; unsigned short version : 12; };\n" ~
		"[[nodiscard]] int compute(int, double) {\n" ~
		"	auto value = 42;\n" ~
		"	typeof(value) copy = {};\n" ~
		"	typeof_unqual(const int) plain = (static const int){ 7 };\n" ~
		"	int arr[3] = { [0] = 1, [2] = 3 };\n" ~
		"	int sel = _Generic(value, int: 1, default: 0);\n" ~
		"	return copy + plain + arr[0] + sel;\n" ~
		"}\n" ~
		"int variadic_c23(...) { done: }\n",
		// c23_compound_literals_and_vla_params
		"struct Pair { int first; int second; };\n" ~
		"void fill(int count, double data[static restrict const count]) {\n" ~
		"	struct Pair item = (struct Pair){ .first = 1, .second = 2 };\n" ~
		"	data[0] = (double)(item.first + item.second);\n" ~
		"}\n",
		// creek_expression_blocks_and_if
		"struct Box { int value; };\n" ~
		"int combine(int a, int b) { a + b }\n" ~
		"int choose(int flag, int left, int right, int *out_ptr) {\n" ~
		"	int direct = if (flag) left else right;\n" ~
		"	int blocked = if (flag > 1) { int doubled = left * 2; doubled + 1 } else { right - 1 };\n" ~
		"	int local = { int step = direct + blocked; step * 3 };\n" ~
		"	int added = { int a = 1; a } + { int b = 2; b };\n" ~
		"	int scalar_block_add = { 1 } + 2;\n" ~
		"	int arg_blocks = combine({ int x = 1; x + 2 }, { int y = 3; y * 4 });\n" ~
		"	int field_from_block = { struct Box b = { .value = 9 }; b }.value;\n" ~
		"	{ int temp = local; (void)temp; }\n" ~
		"	*out_ptr = added + scalar_block_add;\n" ~
		"	{ int nested = arg_blocks + field_from_block; nested + 1 }\n" ~
		"}\n",
		// creek_implicit_tail_returns
		"void close_fd(int fd); int read_value(int fd);\n" ~
		"int add(int a, int b) { a + b }\n" ~
		"int abs_val(int x) { if (x < 0) { -x } else { x } }\n" ~
		"int read_and_close(int fd) { defer close_fd(fd); read_value(fd) }\n" ~
		"comptime type Slice(comptime type Element) { struct { Element *data; unsigned long length; } }\n",
		// creek_expression_loops_collection_and_break
		"int loop_forms(int count, const int *items, int target) {\n" ~
		"	int squares[4] = for (int i = 0; i < 4; i++) { if (i == 0) continue 100; i * i };\n" ~
		"	int *dynamic_values = for (int i = 0; i < count; i++) { items[i] + 1 };\n" ~
		"	int found = while (count > 0) { count--; if (items[count] == target) break count; } else -1;\n" ~
		"	int retry = do { if (found >= 0) break found; } while (false) else 0;\n" ~
		"	int early = blk: { if (count < 0) break blk: -1; count + 1 };\n" ~
		"	int grid = outer: for (int r = 0; r < 3; ++r) { for (int c = 0; c < 3; ++c) { if (r == 1 && c == 2) break outer: r * 10 + c; if (c == 0) continue outer:; } } else -1;\n" ~
		"	return squares[2] + dynamic_values[0] + retry + early + grid;\n" ~
		"}\n",
		// creek_defer_statements
		"void close_fd(int fd); void unlock_all(void);\n" ~
		"int read_resource(int fd) { defer close_fd(fd); defer { unlock_all(); } if (fd < 0) return -1; return 0; }\n",
		// creek_comptime_and_generics
		"comptime int fib(int n) { return if (n <= 1) n else fib(n - 1) + fib(n - 2); }\n" ~
		"comptime int table_size = fib(8);\n" ~
		"int buffer[comptime fib(6)];\n" ~
		"comptime type Vec(comptime type Element) { return struct { Element *data; unsigned long length; }; }\n" ~
		"comptime type IntPtr = type(int *);\n" ~
		"T pick_max(comptime type T, T left, T right) { comptime if (sizeof(T) >= 4) { return if (left > right) left else right; } else { return left; } }\n" ~
		"comptime if (sizeof(void *) == 8) { typedef long word_t; } else { typedef int word_t; }\n" ~
		"void use_generics(void) { Vec(int) numbers = {}; int best = pick_max(int, 10, 20); comptime for (int i = 0; i < 3; i++) { best += i; } int computed = comptime { int acc = 1; acc + 2 }; (void)numbers; (void)best; (void)computed; }\n",
		// creek_namespaces_using_import_language_and_unittest
		"import \"std/math.doir\" as doir_math;\n" ~
		"import <stdio.h> as stdio;\n" ~
		"namespace engine::math { struct [[creek::cxx_class]] Vec2 { float x; float y; } [[creek::method(Vec2)]] float dot(const Vec2 *self, const Vec2 *other) { self->x * other->x + self->y * other->y } }\n" ~
		"namespace em = engine::math;\n" ~
		"using engine::math::Vec2;\n" ~
		"using Scalar = float;\n" ~
		"language \"doir\" { export answer : std.i32 = 42 }\n" ~
		"unittest \"dot product\" { Vec2 u = { .x = 1.0f, .y = 2.0f }; (void)u; }\n" ~
		"float run_math(void) { using namespace em; Vec2 u = { .x = 1.0f, .y = 2.0f }; Vec2 v = { .x = 3.0f, .y = 4.0f }; Scalar direct = em::dot(&u, &v); Scalar ufcs = u.dot(&v); return direct + ufcs + doir_math::sin(0.0f); }\n",
		// strict_c23_underscore_aliases
		"_Namespace util { _Comptime int limit = 4; }\n" ~
		"_Using util::limit;\n" ~
		"_Language \"doir\" { noop : () -> void = {} }\n" ~
		"_Unittest \"strict\" { (void)limit; }\n" ~
		"void cleanup(void);\n" ~
		"int strict_example(int as) { _Defer cleanup(); return as + limit; }\n",
		// c23_complex_declarators_bitfields_switch_and_atomics
		"void (*signal_fn(int sig, void (*handler)(int)))(int);\n" ~
		"_Atomic(int *) atomic_ptr;\n" ~
		"unsigned long long int wide = 18'446'744'073'709'551'615ull;\n" ~
		"_Complex double z = 1.0 + 2.0;\n" ~
		"struct FlexPacket { int tag : 4; int : 0; comptime if (sizeof(void *) == 8) { long payload; } else { int payload; } unsigned char data[]; };\n" ~
		"int classify(int code) { switch (code) { case 0: [[fallthrough]]; case 1: return 10; default: return 0; } }\n",
		// creek_chained_if_expr_forever_loop_and_language_strings
		"language \"doir\" { // braces inside comments } { and strings \"}\" stay balanced\n msg : std.c_string = \"literal } { braces\" }\n" ~
		"enum Flag : int { OFF = 0, ON = 1 }\n" ~
		"T pick_deduced(auto type T, T a, T b) { if (a > b) a else b }\n" ~
		"int sign_and_find(int x) { int sign = if (x > 0) 1 else if (x < 0) -1 else 0; int hit = for (;;) { break sign; }; int deep = (((((((((1 + 2) * 3) - 4) / 5) << 1) & 0xff) | 1) ^ 2)); return hit + deep; }\n",
	];

	foreach (source; acceptCases) {
		auto parsed = parseDocument(grammar, source);
		scope(exit) parse.vm.free(parsed);
		assert(parsed.ok, "accept corpus case parses cleanly");
		auto printed = parse.cst.printLossless(parsed.tree.store, parsed.tree.root);
		assert(!printed.isNull, "lossless CST prints");
		scope(exit) fp.string.free(printed.get);
		assert(fp.string.equal(printed.get, source), "CST round-trips verbatim");
	}
}

@system unittest {
	// Malformed inputs fail cleanly and AST rule shapes match Creek semantics.
	CreekGrammar grammar;
	scope(exit) free(grammar);
	assert(loadGrammar(grammar, creek.driver.Dialect.creek), "creek grammar loads");

	static immutable string[6] rejectCases = [
		"int f(void) { return 1;",
		"int x = 1 int y = 2;",
		"[[deprecated(]] int x;",
		"namespace a:::b { int x; }",
		"language \"doir\" { x : std.i32 = 1",
		"int x = 1; @@@",
	];
	foreach (source; rejectCases) {
		auto parsed = parseDocument(grammar, source);
		scope(exit) parse.vm.free(parsed);
		assert(!parsed.ok, "malformed input is rejected");
	}

	auto sumParsed = parseDocument(grammar, "int f(void) { { int a = 1; a } + { int b = 2; b } }");
	scope(exit) parse.vm.free(sumParsed);
	assert(sumParsed.ok, "block expression sum tail parses");
	assert(countCstRule(sumParsed.tree.store, sumParsed.tree.root, grammar.rules.blockExpression) == 3, "three nested block expressions");
	assert(countCstRule(sumParsed.tree.store, sumParsed.tree.root, grammar.rules.tailExpression) == 3, "three tail expressions");

	auto c23Block = parseDocument(grammar, "void f(int *p) { { int s = 1; (void)s; } *p = 42; }");
	scope(exit) parse.vm.free(c23Block);
	assert(c23Block.ok, "C23 block followed by pointer deref parses");
	assert(countCstRule(c23Block.tree.store, c23Block.tree.root, grammar.rules.blockItem) >= 4, "block and deref remain separate items");

	static immutable string ppSample =
		"#include <stdint.h>\n#include_next <limits.h>\n#embed \"blob.bin\" limit(64)\n" ~
		"#define ADD(a, b) ((a) + (b))\n#define LOG(fmt, ...) printf(fmt, __VA_ARGS__)\n" ~
		"#ifdef __STDC_VERSION__\n#elifdef CREEK_VERSION\n#elifndef NO_EXT\n#else\n#warning \"fallback\"\n#endif\n" ~
		"#pragma once\nint main(void) { return ADD(1, 2); }\n";
	auto ppParsed = parseDocument(grammar, ppSample, GrammarEntry.preprocessingFile);
	scope(exit) parse.vm.free(ppParsed);
	assert(ppParsed.ok, "C23 preprocessing grammar parses cleanly");
}

@system unittest {
	// Strict C23 mode keeps Creek words (`type`, `import`, `namespace`, `defer`, `using`) as ordinary identifiers and accepts GNU glibc header syntax.
	CreekGrammar strictGrammar;
	scope(exit) free(strictGrammar);
	assert(loadGrammar(strictGrammar, creek.driver.Dialect.strictC23), "strict C23 grammar loads");

	static immutable string strictAndGnu =
		"typedef __builtin_va_list __gnuc_va_list;\n" ~
		"__extension__ typedef struct { long long int quot; long long int rem; } lldiv_t;\n" ~
		"extern int fscanf(void *__restrict __stream, const char *__restrict __format, ...) __asm__(\"\" \"__isoc23_fscanf\") __attribute__((__nonnull__(1)));\n" ~
		"extern char *tmpnam(char[20]) __attribute__((__nothrow__, __leaf__));\n" ~
		"int use_creek_words(int type, int import, int defer, int namespace, int using, int comptime, int language, int unittest, int doir) {\n" ~
		"	return type + import + defer + namespace + using + comptime + language + unittest + doir;\n" ~
		"}\n";
	auto parsed = parseDocument(strictGrammar, strictAndGnu);
	scope(exit) parse.vm.free(parsed);
	assert(parsed.ok, "strict C23 and glibc GNU syntax parse cleanly");

	auto exprParsed = parseDocument(strictGrammar, "1 + 2 * 3 - 4", GrammarEntry.standaloneExpression);
	scope(exit) parse.vm.free(exprParsed);
	assert(exprParsed.ok, "standalone expression parses");
	assert(countCstRule(exprParsed.tree.store, exprParsed.tree.root, strictGrammar.rules.opMul) == 1, "Pratt parses * operator");
	assert(countCstRule(exprParsed.tree.store, exprParsed.tree.root, strictGrammar.rules.opAdd) == 1, "Pratt parses + operator");
	assert(countCstRule(exprParsed.tree.store, exprParsed.tree.root, strictGrammar.rules.opSub) == 1, "Pratt parses - operator");
}
